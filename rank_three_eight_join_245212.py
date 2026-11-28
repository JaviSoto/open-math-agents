"""Check an order-eight or order-nine certificate as a graph of Lean modules.

The common proof code is compiled once. The integer cells are ordinary
Lean declarations evaluated by the kernel; their joins refer to the checked
declarations, never to external truth values. Re-run after interruption
with the identical command. An olean is reused only if all of its direct
dependencies and its precise source are older.
"""
import argparse
import re
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from rank_three_power_fixed_245212 import materialize,replay
from rank_three_power_support_245212 import cover


def units(source,k=8):
    tag=cover(k).tag
    parts=source.split("\n\nsection\n\n")
    common=[parts[0]]
    grouped={}
    master=None
    for part in parts[1:]:
        found=re.search(r"^namespace OMA\.(\w+)\s*$",part,re.M)
        ns=found[1] if found else ""
        if ns.startswith((tag+"Family",tag+"Moving")) or ns in ("TensorHard8","TensorMirror8"):
            grouped[ns]=part
        elif ns=="RankThree"+tag+"Large245212":
            master=part
        else:
            common.append(part)
    if master is None:
        raise ValueError("missing final theorem")
    prefix=f"Order{k}Checked"
    core=prefix+"Core"
    nodes={core:((), "\n\nsection\n\n".join(common))}
    def add(name,deps,body):
        nodes[name]=(tuple(deps),"".join(f"import {dep}\n" for dep in deps)+"\nsection\n\n"+body)
    for ns,part in grouped.items():
        end="end OMA."+ns+"\n\nend\n"
        name=prefix+ns
        if ns.startswith(tag+"Family"):
            pos=part.index("theorem span")
            head=part[:pos]
            chunks=re.split(r"(?=^theorem (?:span\d+|original) )",part[pos:],flags=re.M)[1:]
            roots=[]
            for a in range(0,len(chunks)-1,3):
                item=name+"From"+str(a)
                add(item,[core],head+"".join(chunks[a:min(a+3,len(chunks)-1)])+end)
                roots.append(item)
            add(name,[core,*roots],head+chunks[-1])
        elif ns.startswith("Tensor"):
            pos=part.index("private theorem j")
            head=part[:pos]
            chunks=re.split(r"(?=^(?:private theorem j\d+|theorem table) )",part[pos:],flags=re.M)[1:]
            roots=[]
            for a,chunk in enumerate(chunks[:-1]):
                item=name+"At"+str(a)
                add(item,[core],head+chunk.replace("private theorem","theorem",1)+end)
                roots.append(item)
            add(name,[core,*roots],head+chunks[-1])
        else:
            pos=part.index("private theorem e")
            head=part[:pos]
            chunks=re.split(r"(?=^(?:private theorem (?:e\d+_\d+_\d+|row\d+_\d+|skip\d+)|theorem exclude)\b)",part[pos:],flags=re.M)[1:]
            roots=[];join=[];nums=[]
            def flush():
                if not nums:
                    return
                item=name+"At"+str(len(roots))
                add(item,[core],head+"".join(nums)+end)
                roots.append(item)
                nums.clear()
            for chunk in chunks:
                if not re.match(r"private theorem e\d+",chunk):
                    join.append(chunk)
                    continue
                cost=re.search(r"\((?:B|E):=(\d+)\)",chunk)
                heavy=cost and int(cost[1])>350
                if heavy:
                    flush()
                nums.append(chunk.replace("private theorem","theorem",1))
                if heavy or len(nums)>=12:
                    flush()
            flush()
            parents=[core,*roots]
            if k==8 and ns.endswith("11P43"):
                parents.extend(prefix+n for n in ("TensorMirror8","TensorHard8"))
            add(name,parents,head+"".join(join))
    add(prefix+"Result",[core,*(prefix+n for n in grouped if n.startswith(tag))],master)
    return nodes


def run(source,out,jobs,cap,only,isolated=False,k=8):
    nodes=units(source,k)
    if isolated:
        # The standalone bundle intentionally includes its own optimized
        # helper definitions. Give them private-to-this-certificate names
        # so downstream proofs can import canonical order-six/seven modules.
        word={8:"Eight",9:"Nine"}[k]
        def local(name):
            return name.replace(f"Order{k}Checked",word+"Shared")
        nodes={local(n):(tuple(local(d) for d in deps),local(s).replace("OMA.","OMA."+word+"Native245212."))
               for n,(deps,s) in nodes.items()}
        alias="""import EightSharedResult

/-! Reusable original-input theorem for the dyadic order-eight sector. -/
namespace OMA.RankThreeCompatibleEight245212
open scoped ArithmeticFunction.sigma
theorem original {n : ℕ} (pos : 0<n) (v2 : n.factorization 2=8)
    (rank : (n.primeFactors.erase 2).card=3) (least : ∀p∈n.primeFactors.erase 2,11≤p) :
    OeisA245212.a n≠(σ 1 n:ℤ) :=
  OMA.EightNative245212.RankThreeTwoFiftySixLarge245212.original pos v2 rank least
#print axioms original
end OMA.RankThreeCompatibleEight245212
"""
        if k!=8:
            alias=alias.replace("Eight",word).replace("order-eight","order-nine").replace(
                "2=8","2="+str(k)).replace("11≤p","13≤p").replace("TwoFiftySix",cover(k).tag)
        nodes["RankThreeCompatible"+word+"245212"]=((word+"SharedResult",),alias)
    check_nodes(nodes,out,jobs,cap,only)


def check_nodes(nodes,out,jobs,cap,only="",external=()):
    """Replay a finite proof graph, rechecking edits and changed dependencies."""
    external=set(external)
    for name in external:
        if not (out/(name+".olean")).is_file():
            raise ValueError("missing external proof module: "+name)
    if only:
        selected={n for n in nodes if only in n}
        if not selected:
            raise ValueError("no module matches "+only)
        queue=list(selected)
        while queue:
            for dependency in nodes[queue.pop()][0]:
                if dependency not in selected and dependency not in external:
                    selected.add(dependency)
                    queue.append(dependency)
        nodes={n:v for n,v in nodes.items() if n in selected}
    paths={n:materialize(out,(n,s)) for n,(_,s) in nodes.items()}
    if jobs==0:
        print(f"{len(nodes)} modules materialized",flush=True)
        return
    done=external.copy()
    pending=set(nodes)
    active={}
    with ThreadPoolExecutor(jobs) as pool:
        while pending or active:
            ready=sorted(n for n in pending if set(nodes[n][0])<=done)
            while ready and len(active)<jobs:
                n=ready.pop(0)
                p=paths[n]
                o=p.with_suffix(".olean")
                times=[p.stat().st_mtime_ns,*[(out/(d+".olean")).stat().st_mtime_ns for d in nodes[n][0]]]
                if o.is_file() and o.stat().st_mtime_ns>=max(times):
                    done.add(n)
                else:
                    active[pool.submit(replay,p,cap)]=n
                pending.remove(n)
            if active:
                finished,_=wait(active,return_when=FIRST_COMPLETED)
                for job in finished:
                    n=active.pop(job)
                    print(job.result(),flush=True)
                    done.add(n)
            elif pending and not any(set(nodes[n][0])<=done for n in pending):
                raise RuntimeError("incomplete dependency graph: "+str(sorted(pending)))
    print(f"{len(done-external)} ordinary Lean modules verified",flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("--k",type=int,choices=(8,9),default=8)
    cli.add_argument("--out",type=Path,default=Path("/private/tmp"))
    cli.add_argument("--jobs",type=int,default=0)
    cli.add_argument("--cap",type=int,default=3700)
    cli.add_argument("--only",default="")
    cli.add_argument("--isolated",action="store_true",help="use distinct helpers so the result can be imported beside every earlier order")
    args=cli.parse_args()
    if not args.out.is_dir() or args.jobs<0:
        cli.error("need an existing output directory and a nonnegative worker count")
    run(args.source.read_text(),args.out,args.jobs,args.cap,args.only,args.isolated,args.k)
