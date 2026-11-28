"""Recheck only unfinished prime windows, retaining earlier certified intervals.

In the pinned lake environment: pass least, order, exponent, original span,
the existing object directory, and a task-owned build directory. The original
interval's exact Lean proposition is re-established by joining smaller chunks.
"""
import argparse
import os
from pathlib import Path
import re
from five_fast_batch_245212 import verify
from fixed_least_batch_245212 import pole_windows
from rank_three_middle_blocks_245212 import joins


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for field in ("least","order","exponent","span"):
        parser.add_argument(field,type=int)
    parser.add_argument("prior",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--width",type=int,default=15)
    parser.add_argument("--jobs",type=int,default=4)
    args=parser.parse_args()
    if min(args.width,args.jobs)<1:
        parser.error("positive chunk width and job count required")
    prior,out=args.prior.resolve(),args.output.resolve()
    os.environ["LEAN_PATH"]=str(prior)+os.pathsep+os.environ["LEAN_PATH"]
    base=pole_windows(args.least,args.order,args.exponent,args.span,10**8,prior,True)
    graph={}
    pattern=r"theorem (block(\d+)) : every (\d+) (\d+) (.+)=true := by decide \+kernel"
    for module,(deps,source) in base.items():
        match=re.search(pattern,source)
        if not match:
            if module.endswith("Pole"):
                raise ValueError(f"unexpected certificate format: {module}")
            graph[module]=(deps,source)
            continue
        label,_,lo,hi,predicate=match.groups()
        imports,claims=[],[]
        for start in range(int(lo),int(hi)+1,args.width):
            stop=min(start+args.width-1,int(hi))
            part=module+"Split"+str(start)
            claim=label+"Part"+str(start)
            body=f"theorem {claim} : every {start} {stop} {predicate}=true := by decide +kernel"
            graph[part]=([],source[:match.start()]+body+source[match.end():])
            imports.append(part)
            claims.append(claim)
        body=f"theorem {label} : every {lo} {hi} {predicate}=true := {joins(claims)}"
        graph[module]=(imports,"".join("import "+name+"\n" for name in imports)+
                       source[:match.start()]+body+source[match.end():])
    pending={}
    for name,(deps,source) in graph.items():
        lean,obj=out/(name+".lean"),out/(name+".olean")
        if lean.exists() and lean.read_text()==source and obj.exists() and obj.stat().st_mtime_ns>=lean.stat().st_mtime_ns:
            continue
        lean.write_text(source)
        pending[name]=(deps,source)
    pending={n:([d for d in deps if d in pending],s) for n,(deps,s) in pending.items()}
    return not verify(pending,out,args.jobs,420)


if __name__=="__main__":
    raise SystemExit(main())
