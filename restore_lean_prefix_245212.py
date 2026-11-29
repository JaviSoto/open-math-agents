"""Restore missing or outdated local Lean imports in the existing task cache.

Run from the pinned Formal Conjectures checkout:
  lake env python3 /path/to/restore_lean_prefix_245212.py --cache CACHE --jobs 4 --memory 8192 MODULE ...
Sources come from the cache first, then from this script's directory. Supply
--sources DIR for each older extracted proof bundle that supplies missing
sources. A failed build exits without publishing its partial object; rerunning
schedules only stale modules. Shared prerequisites are prioritized, then the
requested outputs in their argument order.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from heapq import heapify, heappop, heappush
import os
from pathlib import Path
import subprocess
import sys
from tempfile import mkstemp

from lean_source_bundle_245212 import PIN, imports


def restore(cache, roots, jobs, memory, keep_going, libraries=()):
    source_dir = Path(__file__).resolve().parent
    if subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != PIN:
        raise ValueError("Run from the pinned Formal Conjectures checkout")
    sources = {}
    dependencies = {}
    root_order = {}

    def visit(module, root_index):
        if module in sources:
            return
        name = module + ".lean"
        src = next((d / name for d in (cache, source_dir, *libraries) if (d / name).is_file()), None)
        if src is None:
            raise FileNotFoundError(f"No local source for {module}")
        sources[module] = src
        dependencies[module] = imports(src.read_bytes())
        root_order[module] = root_index
        for dependency in dependencies[module]:
            visit(dependency, root_index)

    for root_index, root in enumerate(roots):
        visit(root, root_index)
    consumers = {module: [] for module in sources}
    waiting = {module: len(deps) for module, deps in dependencies.items()}
    for module, deps in dependencies.items():
        for dependency in deps:
            consumers[dependency].append(module)

    def priority(module):
        return (-len(consumers[module]), root_order[module], module)

    ready = [priority(module) for module, outstanding in waiting.items() if not outstanding]
    heapify(ready)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        (str(cache), str(Path.cwd() / ".lake/build/lib/lean"), os.environ["LEAN_PATH"])
    ))

    def build(module):
        src = sources[module]
        out = cache / (module + ".olean")
        previous = out.stat().st_mtime_ns if out.exists() else 0
        latest = max([src.stat().st_mtime_ns] + [
            (cache / (dep + ".olean")).stat().st_mtime_ns for dep in dependencies[module]
        ])
        if previous >= latest:
            return False
        # Batches can share transitive imports. Give each compiler its own
        # output path and publish only when Lean has finished writing it.
        fd, name = mkstemp(prefix=module + ".restore.", suffix=".olean", dir=cache)
        os.close(fd)
        tmp = Path(name)
        try:
            check = subprocess.run(
                ["lean", f"--memory={memory}", "--root=" + str(src.parent), "-o", tmp, src],
                env=env, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if check.returncode:
                raise RuntimeError(f"{module}: Lean exited {check.returncode}\n{check.stdout}")
            tmp.replace(out)
        finally:
            tmp.unlink(missing_ok=True)
        return True

    done = set()
    failed = set()
    active = {}
    rebuilt = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or active:
            while ready and len(active) < jobs:
                _, _, module = heappop(ready)
                active[pool.submit(build, module)] = module
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                module = active.pop(future)
                try:
                    changed = future.result()
                except RuntimeError as error:
                    if not keep_going:
                        raise
                    blocked = [module]
                    while blocked:
                        dependent = blocked.pop()
                        if dependent not in failed:
                            failed.add(dependent)
                            blocked.extend(consumers[dependent])
                    print("\n".join(str(error).splitlines()[:10]), file=sys.stderr, flush=True)
                    continue
                if changed:
                    rebuilt += 1
                    print(f"Restored {module} ({rebuilt} rebuilt)", flush=True)
                done.add(module)
                for dependent in consumers[module]:
                    waiting[dependent] -= 1
                    if waiting[dependent] == 0 and dependent not in failed:
                        heappush(ready, priority(dependent))
    remaining = set(sources) - done - failed
    if remaining:
        raise ValueError(f"Unresolved local import cycle: {sorted(remaining)}")
    print(f"{len(sources)} local modules: {rebuilt} rebuilt, {len(done)-rebuilt} reused, "
          f"{len(failed)} failed or dependent on a failure")
    if failed:
        raise SystemExit("Unverified modules: " + ", ".join(sorted(failed)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--sources", type=Path, action="append", default=[],
                        help="fallback source directory from an extracted proof bundle; may repeat")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--memory", type=int, default=0, metavar="MIB",
                        help="Lean memory limit per process (0 lets Lean choose)")
    parser.add_argument("--keep-going", action="store_true",
                        help="continue independent modules after a failure and exit nonzero at the end")
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    if not args.cache.is_dir() or not 1 <= args.jobs <= 32 or args.memory < 0:
        parser.error("Pass an existing cache, 1–32 workers and a nonnegative memory limit")
    if any(not source.is_dir() for source in args.sources):
        parser.error("Each source library must be an existing directory")
    try:
        restore(args.cache.resolve(), args.modules, args.jobs, args.memory, args.keep_going,
                tuple(source.resolve() for source in args.sources))
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from None
