"""Exclude short divisor counts before setting the first-prime search limit.

For h=64*7^a, enumerate all positive exponent pairs at each divisor count.
A prime-power moment identity is tested modulo small powers of 2,3,5,7.
Only an empty list of admissible unit-residue pairs excludes an exponent pair.
"""
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import re
from fixed_least_batch_245212 import coefficients
from rank_three_middle_blocks_245212 import joins

MODULI=(2,3,4,5,7,8,9,16,25,27,32,49,64,81)

@cache
def moments_mod(modulus,e):
    states=set()
    for x in range(modulus):
        if gcd(x,modulus)!=1:
            continue
        power=1
        sigma=weight=1
        for j in range(1,e+1):
            power=power*x%modulus
            sigma=(sigma+power)%modulus
            weight=(weight+(j+1)*power)%modulus
        states.add((weight,sigma,(e+1)*power%modulus))
    return states

def obstruction(a,b,c):
    A,S,T=coefficients(7,6,a)
    for m in MODULI:
        w,s,h=A%m,S%m,2*T%m
        if not any((w*x*y+s*i*j-h*u*v)%m==0
                   for x,i,u in moments_mod(m,b) for y,j,v in moments_mod(m,c)):
            return m
    return None

def screen(a):
    A,S,T=coefficients(7,6,a)
    gap=2*T-A
    start=max(4,S//gap+1)
    n=start
    rejected={}
    while True:
        for d in range(2,isqrt(n)+1):
            if n%d==0:
                b,c=d-1,n//d-1
                witness=obstruction(a,b,c)
                if witness is None:
                    cap=lambda k:4*T*k//(gap*k-S)
                    return start,n,cap(start),cap(n),rejected
                rejected[b,c]=witness
        n+=1

def lean_module(a, short=False, suffix=''):
    lo,hi,_,after,rejected=screen(a)
    entries=[f'({b},{c},{m})' for (b,c),m in sorted(rejected.items())]
    if len(entries)<=8:
        checks=(f'private def rows:List Row:=[{",".join(entries)}]\n'
                f'private theorem tested:∀r∈rows,proved {a} r:=by decide +kernel')
    else:
        blocks=[]
        definitions=[]
        for start in range(0,len(entries),8):
            block=f'rows{start}'
            blocks.append(block)
            definitions.extend([
                f'private def {block}:List Row:=[{",".join(entries[start:start+8])}]',
                f'private theorem checked{block}:∀r∈{block},proved {a} r:=by decide +kernel',
            ])
        rows=blocks[-1]
        proof=f'checked{rows}'
        for block in reversed(blocks[:-1]):
            rows=f'{block} ++ ({rows})'
            proof=f'join_tested checked{block} ({proof})'
        checks='\n'.join(definitions)+f'''
private theorem join_tested {{left right:List Row}}
    (l:∀r∈left,proved {a} r) (r:∀s∈right,proved {a} s) : ∀x∈left++right,proved {a} x := by
  intro x h
  exact (List.mem_append.mp h).elim (l x) (r x)
private def rows:List Row:={rows}
private theorem tested:∀r∈rows,proved {a} r:={proof}'''
    source='CountResidueCover245212' if short else 'CountResidueBound245212'
    cover='OMA.CountResidueCover245212.covers_of_short (by decide +kernel)' if short else 'by decide +kernel'
    return f'''import {source}

/-! Kernel-checked divisor-count constraints at exact exponent {a} of seven. -/
namespace OMA.CountResidueA{a}{suffix}
open OMA.CountResidueBound245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 200000
set_option maxHeartbeats 0
{checks}
private theorem cover:covers rows {lo} {hi}:={cover}
theorem bound {{b c p q:ℕ}} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c)
    (hit:OeisA245212.a (2^6*7^{a}*p^b*q^c)=(σ 1 (2^6*7^{a}*p^b*q^c):ℤ)) :
    {hi}≤(b+1)*(c+1) ∧ p≤{after} := by
  have h:=improved tested cover (by decide +kernel) (by decide +kernel) pp qp gt pq bp cp hit
  exact ⟨h.1,h.2.trans (by decide +kernel)⟩
#print axioms bound
end OMA.CountResidueA{a}{suffix}
'''

def aggregate(first,last):
    exponents=range(first,last+1)
    names=[f'CountResidueA{a}'+('Fast' if a==127 else '') for a in exponents]
    imports='\n'.join('import '+name for name in names)
    rows=','.join(f'({n},{p})' for a in exponents for _,n,_,p,_ in [screen(a)])
    cases='\n'.join(f'  · exact OMA.{name}.bound pp qp gt pq bp cp hit' for name in names)
    return f'''{imports}
namespace OMA.CountResidueTable245212
open scoped ArithmeticFunction.sigma
def limits (a:ℕ) : ℕ×ℕ := (([{rows}] : List (ℕ×ℕ))[a-{first}]?).getD (0,0)
theorem original {{a b c p q:ℕ}} (lo:{first}≤a) (hi:a≤{last})
    (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c)
    (hit:OeisA245212.a (2^6*7^a*p^b*q^c)=(σ 1 (2^6*7^a*p^b*q^c):ℤ)) :
    (limits a).1≤(b+1)*(c+1) ∧ p≤(limits a).2 := by
  interval_cases a
{cases}
#print axioms original
end OMA.CountResidueTable245212
'''

def scan_slices(A,T,lower,upper,near_span=16):
    lo=lower
    while lo<=upper:
        span=near_span if abs(lo-A//(2*T-A))<200 else 125
        hi=min(upper,lo+span-1)
        yield lo,hi
        lo=hi+1

def write_generated(path,source):
    """Keep unchanged source timestamps so incremental replay can reuse them."""
    if not path.is_file() or path.read_text()!=source:
        path.write_text(source)

def prime_windows(a,folder,through=None,*,build_prefix=False,middle_pole=None,partition=False):
    """Use the improved bound to check only primes that can still occur."""
    _,_,_,upper,_=screen(a)
    A,S,T=coefficients(7,6,a)
    lower=A//(2*(2*T-A))+1
    prefix=f'CountWindowA{a}'
    imports=[]
    poles=sorted(middle_pole or ())
    points=[p for p,_ in poles]
    end=through if through is not None else upper
    if poles and (through is None or len(set(points))!=len(points) or
                  any(not lower<=p<=end for p in points)):
        raise ValueError('Each replacement prime must occur once inside the prefix')
    endpoints=[lower-1,*points,end+1]
    sections=[(left+1,right-1,[]) for left,right in zip(endpoints,endpoints[1:])]
    for lo,hi in scan_slices(A,T,lower,upper,near_span=4 if partition else 16):
        if lo>end:
            break
        for left,right,group in sections:
            start,stop=max(lo,left),min(hi,right)
            if start>stop:
                continue
            mod=prefix+f'S{start}'
            expr=f'OMA.FixedLeastPoleWindows245212.either {64*7**a} {A} {S} {T} {max(7,a+1)}'
            data=f'''import CountResidueWindow245212
namespace OMA.{mod}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem block : OMA.CofactorEulerPair245212.every {start} {stop} ({expr})=true := by decide +kernel
end OMA.{mod}
'''
            if through is None or build_prefix:
                write_generated(folder/(mod+'.lean'),data)
            imports.append('import '+mod)
            group.append(f'OMA.{mod}.block')
    if through is None:
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)≠(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) := by\n  intro hit'
        upper_proof=f'have upper:=(OMA.CountResidueA{a}.bound pp qp gt pq bp cp hit).2'
    else:
        if through<lower or through>=upper:
            raise ValueError('The prefix must be a nonempty proper subset of the full scan')
        prefix+=f'Through{through}'
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)=(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) → {through+1}≤p := by\n  intro hit\n  by_contra! small'
        upper=through
        upper_proof=f'have upper:p≤{through}:=by omega'
    certify='OMA.CountResidueWindow245212.certify'
    modulus=max(7,a+1)
    common=f'(l:=7) (k:=6) (a:={a}) (M:={modulus}) (by decide) (by decide) pp qp gt pq bp cp'
    lo=f'((by decide +kernel : {lower}≤_).trans lower)'
    if poles:
        imports.extend('import '+module for _,module in poles)
        proof=[f'have first : {lower}≤p := {lo}']
        for special,module in poles:
            proof.extend([f'by_cases pole_{special} : p={special}', '· subst p',
                          f'  exact OMA.{module}.original qp pq bp cp hit'])
        for left,right,group in sections:
            if left<=right:
                proof.extend([f'by_cases before_{right} : p≤{right}',
                              f'· exact {certify} (L:={left}) (U:={right}) {common}',
                              f'    (by omega) before_{right} factorLimit {joins(group)} hit'])
        finish='\n  '.join(proof+['omega'])
    else:
        finish=f'''exact {certify} (L:={lower}) (U:={upper}) {common}
    {lo} upper factorLimit {joins(sections[0][2])} hit'''
    root='\n'.join(imports)+f'''
import CountResidueA{a}

/-! Join the verified prime intervals using one shared factorization check. -/
namespace OMA.{prefix}
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem factorLimit :
    (2*OMA.FixedLeastPair245212.ta 7 6 {a}).primeFactorsList.all (fun v=>decide (v≤{modulus}))=true :=
  by decide +kernel

theorem original {{p q b c:ℕ}} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c) :
    {statement}
  have lower:=OMA.FixedLeastStart245212.fixed (k:=6) (a:={a}) (by decide : Nat.Prime 7) (by decide) pp qp gt pq bp hit
  {upper_proof}
  {finish}
#print axioms original
end OMA.{prefix}
'''
    write_generated(folder/(prefix+'.lean'),root)

def direct_windows(a,first,folder,span,*,tight=False,partition=False,squeeze_blocks=(),
                   squeeze_all=False,count_tail=False,group_kernel=False):
    """Generate compact low-side rows using direct recovery of the last prime."""
    _,length,_,last,_=screen(a)
    A,S,T=coefficients(7,6,a)
    if not max(7,a+1,2*T//(2*T-A))<first<=last:
        raise ValueError('The direct checker only covers primes beyond the low-side pole')
    mode='Split' if partition else ('Tight' if tight else 'Direct')
    checker='CountWindowTight245212' if tight or partition else 'CountWindowDirect245212'
    scan='scanSplit' if partition else 'scan'
    sound='soundSplit' if partition else 'sound'
    optimized='CountWindowTail245212' if count_tail else 'CountWindowPoleSqueeze245212'
    optimized_scan='combined' if count_tail else 'auto'
    optimized_sound='combined_sound' if count_tail else 'auto_sound'
    prefix=f'Count{mode}A{a}From{first}'
    args=f'{64*7**a} {A} {S} {T} {length} p'
    args=f'{a} {args}' if tight or partition else f'{args} {str(a%2==1).lower()}'
    imports=[]
    groups=[]
    repair=set(squeeze_blocks)
    lo=first
    while lo<=last:
        # Kernel reduction near the pole retains much more intermediate
        # data. Bound the size of those certificates without narrowing
        # the interval covered by the aggregate.
        width=min(span,16) if partition and lo<first+256 else span
        hi=min(last,lo+width-1)
        if squeeze_all or count_tail or lo in repair:
            repair.discard(lo)
            gap=lo*(2*T-A)-4*T
            # When only a few divisor counts remain, the kernel uses much
            # less arithmetic per prime, so a leaf can cover more integers.
            leaf_width=96 if count_tail and gap>0 and lo*S//gap<=length+3 else 24
            slices = [(start, min(hi, start+leaf_width-1)) for start in range(lo,hi+1,leaf_width)]
            names = [f'{prefix}Squeeze{start}' for start, _ in slices]
            condition = f'(OMA.{optimized}.{optimized_scan} {a} {length})'
            leaves=[]
            if group_kernel and len(slices)>1 and not any((folder/f'{name}.olean').exists() for name in names):
                module=f'{prefix}Grouped{lo}'
                imports.append('import '+module)
                leaves=[f'OMA.{module}.ok']
                parts = [f'part{start}' for start, _ in slices]
                checks = '\n'.join(
                    f'private theorem part{start} : every {start} {stop} {condition}=true := by decide +kernel'
                    for start, stop in slices
                )
                write_generated(folder/f'{module}.lean',f'''import {optimized}
import RankThreeMiddle245212

/-! Check small arithmetic blocks in one Lean file to reuse the imports. -/
namespace OMA.{module}
open OMA.CofactorEulerPair245212 (every)
open OMA.RankThreeMiddle245212 (joinEvery)
set_option maxHeartbeats 0
set_option maxRecDepth 200000
{checks}
theorem ok : every {lo} {hi} {condition}=true :=
  {joins(parts)}
end OMA.{module}
''')
            else:
                for module, (start, stop) in zip(names, slices, strict=True):
                    imports.append('import '+module)
                    leaves.append(f'OMA.{module}.ok')
                    write_generated(folder/f'{module}.lean',f'''import {optimized}

/-! Use a smaller exponent bound for the primes in [{start},{stop}]. -/
namespace OMA.{module}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem ok : OMA.CofactorEulerPair245212.every {start} {stop}
    {condition}=true := by decide +kernel
end OMA.{module}
''')
            if groups and groups[-1][2]:
                first_group,_,_,pieces=groups[-1]
                groups[-1]=(first_group,hi,True,pieces+leaves)
            else:
                groups.append((lo,hi,True,leaves))
            lo=hi+1
            continue
        module=f'{prefix}S{lo}'
        imports.append(f'import {module}')
        leaf=f'OMA.{module}.ok'
        if groups and not groups[-1][2]:
            start,_,_,leaves=groups[-1]
            leaves.append(leaf)
            groups[-1]=(start,hi,False,leaves)
        else:
            groups.append((lo,hi,False,[leaf]))
        write_generated(folder/f'{module}.lean',f'''import {checker}

/-! Bounded exponent pairs for primes in [{lo},{hi}]. -/
namespace OMA.{module}
open OMA.{checker} OMA.CofactorEulerPair245212
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem ok : every {lo} {hi} (fun p => {scan} {args})=true := by
  decide +kernel
end OMA.{module}
''')
        lo=hi+1
    if repair:
        raise ValueError(f'Not a leaf start in exponent {a}: {sorted(repair)}')
    larger=f'(by omega : {a}+1<q)'
    proof=[]
    for start,stop,is_squeeze,leaves in groups:
        if len(groups)>1:
            proof.extend([f'by_cases at{stop} : p≤{stop}',f'· have window := OMA.CofactorEulerPair245212.checked',
                          f'    {joins(leaves)} (show {start}≤p by omega) at{stop}'])
            indent='  '
        else:
            proof.append(f'have window := OMA.CofactorEulerPair245212.checked {joins(leaves)} lo upper')
            indent=''
        if is_squeeze:
            proof.append(f'{indent}exact OMA.{optimized}.{optimized_sound} pp qp gt pq {larger} bp cp window count hit')
        else:
            proof.extend([f'{indent}exact OMA.{checker}.{sound} pp qp gt pq bp cp (mass_not_dvd qp (gt.trans pq) {larger})',
                          f'{indent}  window hit count'])
    if len(groups)>1:
        proof.append('omega')
    finish='\n  '.join(proof)
    module=f'CountResidueA{a}'+('Fast' if a==127 else '')
    write_generated(folder/f'{prefix}.lean','\n'.join(imports)+f'''
import {module}

/-! Exclude the remaining low-side primes at a fixed exponent of seven. -/
namespace OMA.{prefix}
open OMA.CountWindowDirect245212
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
open private OMA.CofactorEulerPair245212.checked from CofactorEulerDecision245212
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem original {{p q b c:ℕ}} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c)
    (lo:{first}≤p) (hit:OeisA245212.a (2^6*7^{a}*p^b*q^c)=(σ 1 (2^6*7^{a}*p^b*q^c):ℤ)) : False := by
  obtain ⟨count,upper⟩:=OMA.{module}.bound pp qp gt pq bp cp hit
  {finish}
#print axioms original
end OMA.{prefix}
''')
    return prefix

def hybrid_windows(a,folder,span,middle_pole=None,*,tight=False,partition=False,squeeze_blocks=(),
                   squeeze_all=False,count_tail=False,group_kernel=False):
    """Keep the original checker near the pole, and use direct recovery past it."""
    _,_,_,upper,_=screen(a)
    A,_,T=coefficients(7,6,a)
    gap=2*T-A
    lower=A//(2*gap)+1
    start=next((lo for lo,_ in scan_slices(A,T,lower,upper) if lo>=2*T//gap+100),None)
    if start is None:
        raise ValueError(f'No post-pole interval for exponent {a}')
    prime_windows(a,folder,start-1,build_prefix=True,middle_pole=middle_pole,partition=partition)
    low=direct_windows(a,start,folder,span,tight=tight,partition=partition,squeeze_blocks=squeeze_blocks,
        squeeze_all=squeeze_all,count_tail=count_tail,group_kernel=group_kernel)
    prefix=f'CountWindowA{a}Through{start-1}'
    root=f'CountHybridA{a}'
    write_generated(folder/f'{root}.lean',f'''import {prefix}
import {low}

/-! Combine both certified intervals for this fixed exponent of seven. -/
namespace OMA.{root}
open scoped ArithmeticFunction.sigma
theorem original {{p q b c:ℕ}} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c) :
    OeisA245212.a (2^6*7^{a}*p^b*q^c)≠(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) := by
  intro eqn
  exact OMA.{low}.original pp qp gt pq bp cp (OMA.{prefix}.original pp qp gt pq bp cp eqn) eqn
#print axioms original
end OMA.{root}
''')
    print(f'Hybrid: {root} links {prefix} and {low}',flush=True)

def line_modules(root, moments, middle, least_last, upper, folder, span, *, arithmetic_span=None):
    """Build line certificates, optionally sharing imports across small kernel checks."""
    if arithmetic_span is None:
        arithmetic_span = span
    if not 0 < arithmetic_span <= span or upper < 1:
        raise ValueError('Use positive bounds with arithmetic span no wider than a module')
    A, S, T = moments
    condition = f'(OMA.RankThreeEightMoving245212.line {A} {S} {T} {middle} {least_last})'
    imports=[]
    leaves=[]
    for lo in range(1,upper+1,span):
        stop=min(lo+span-1,upper)
        name=f'{root}At{lo}'
        if arithmetic_span < span and stop-lo >= arithmetic_span:
            slices = range(lo, stop+1, arithmetic_span)
            parts = [f'part{start}' for start in slices]
            checks = '\n'.join(
                f'private theorem part{start} : OMA.CofactorEulerPair245212.every {start} '
                f'{min(stop,start+arithmetic_span-1)} {condition}=true := by decide +kernel'
                for start in slices
            ) + '\n'
            local_import = 'open OMA.RankThreeMiddle245212 (joinEvery)\n'
            proof = f'\n  {joins(parts)}'
        else:
            checks = local_import = ''
            proof = ' by decide +kernel'
        write_generated(folder/f'{name}.lean',f'''import HighPoleShort245212
namespace OMA.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
{local_import}{checks}theorem block : OMA.CofactorEulerPair245212.every {lo} {stop} {condition}=true :={proof}
end OMA.{name}
''')
        imports.append(f'import {name}\n')
        leaves.append(f'OMA.{name}.block')
    write_generated(folder/f'{root}.lean',''.join(imports)+f'''
namespace OMA.{root}
open OMA.RankThreeMiddle245212 (joinEvery)
theorem checked : OMA.CofactorEulerPair245212.every 1 {upper} {condition}=true :=
  {joins(leaves)}
end OMA.{root}
''')
    return root


def pole_lines(a,prime,upper,folder,span):
    """Generate parallel exponent certificates for a separate middle-pole proof."""
    return line_modules(f'HighPoleLinesA{a}P{prime}', coefficients(7,6,a),
                        prime, prime+1, upper, folder, span)

def high_line_poles(a, folder, minimum):
    """Give the largest pre-pole exponent loops their own replayable proof."""
    A,_,T=coefficients(7,6,a)
    gap=2*T-A
    lower=A//(2*gap)+1
    for p in range(lower,(2*T-1)//gap+1):
        difference=A*p-2*T*(p-1)
        cap=(A*p-1)//((p-1)*difference)-1
        if cap < minimum or any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        lines=pole_lines(a,p,cap,folder,8 if cap>=1500 else 16)
        module=f'CountHighPoleA{a}P{p}'
        write_generated(folder/f'{module}.lean',f'''import SevenHighLineCertificate245212
import {lines}

namespace OMA.{module}
open Nat ArithmeticFunction OMA.FixedLeastPair245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem high : 2*ta 7 6 {a}*({p}-1)<wt 7 6 {a}*{p} := by decide +kernel
private theorem cap : OMA.RankThreePowerCut245212.cutoff (wt 7 6 {a}) (2*ta 7 6 {a}) {p}≤{cap} :=
  by decide +kernel

theorem original {{q b c : ℕ}} (qp : q.Prime) (pq : {p}<q) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (2^6*7^{a}*{p}^b*q^c)=(σ 1 (2^6*7^{a}*{p}^b*q^c):ℤ)) : False :=
  OMA.SevenHighLineCertificate245212.eliminate (a:={a}) (p:={p}) (B:={cap})
    (by norm_num) (by decide) high cap OMA.{lines}.checked qp pq bp cp hit

#print axioms original
end OMA.{module}
''')
        yield p,module

def squeeze_pole(a, p, folder):
    """Use the power squeeze for a post-pole prime inside the early window."""
    _,length,_,_,_=screen(a)
    residue=f'CountResidueA{a}'+('Fast' if a==127 else '')
    module=f'CountSqueezedPoleA{a}P{p}'
    write_generated(folder/f'{module}.lean',f'''import CountWindowPoleSqueeze245212
import {residue}

namespace OMA.{module}
open Nat
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem certificate : OMA.CountWindowPoleSqueeze245212.auto {a} {length} {p}=true := by decide +kernel

theorem original {{q b c : ℕ}} (qp : q.Prime) (pq : {p}<q) (bp : 0<b) (cp : 0<c)
    (hit : OeisA245212.a (2^6*7^{a}*{p}^b*q^c)=(σ 1 (2^6*7^{a}*{p}^b*q^c):ℤ)) : False := by
  have pp : Nat.Prime {p} := by norm_num
  have count := (OMA.{residue}.bound pp qp (by decide) pq bp cp hit).1
  exact OMA.CountWindowPoleSqueeze245212.auto_sound pp qp (by decide) pq (by omega) bp cp certificate count hit

#print axioms original
end OMA.{module}
''')
    return p,module

def location(first,last,out):
    """Link checked consecutive rows to the theorem on the original input."""
    old=f'RankThreeSevenRange{first-1}_245212'
    new=f'RankThreeSevenRange{last}_245212'
    imports='\n'.join(f'import CountHybridA{a}' for a in range(first,last+1))
    cases='\n'.join(f'  · exact OMA.CountHybridA{a}.original pp qp gt pq bp cp eqn' for a in range(first,last+1))
    out.write_text(f'''import {old}
{imports}

/-! Exclude the new consecutive interval at the actual factorization of the input. -/
namespace OMA.{new}
open Nat
open scoped ArithmeticFunction.sigma
theorem original {{n:ℕ}} (pos:0<n) (rank:(n.primeFactors.erase 2).card=3)
    (hit:OeisA245212.a n=(σ 1 n:ℤ)) (seven:7∣n) :
    n.factorization 2=6 ∧ {last+1}≤n.factorization 7 ∧ n.factorization 7≤127 := by
  obtain ⟨dy,lo,hi⟩:=OMA.{old}.original pos rank hit seven
  refine ⟨dy,?_,hi⟩
  by_contra! small
  obtain ⟨p,q,b,c,pp,qp,gt,pq,bp,cp,rep⟩:=OMA.RankThreeSevenWitness245212.witness pos rank hit seven
  have eqn:=(congrArg (fun v:ℕ=>OeisA245212.a v=(σ 1 v:ℤ)) rep).mp hit
  generalize n.factorization 7 = a at eqn lo small
  interval_cases a
{cases}
#print axioms original
end OMA.{new}
''')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first',type=int);parser.add_argument('last',type=int)
    parser.add_argument('--lean-dir',type=Path,help='write one replayable Lean module per exponent')
    parser.add_argument('--short-residue',action='store_true',
                        help='bound the residue certificate by the divisor-count interval')
    parser.add_argument('--window-dir',type=Path,help='write the shorter direct prime scan using the checked bounds')
    parser.add_argument('--prefix-through',type=int,help='use already checked windows through this inclusive endpoint to prove a lower bound')
    parser.add_argument('--direct-from',type=int,help='with --window-dir, use direct last-prime recovery after this inclusive start')
    parser.add_argument('--span',type=int,default=25,help='size of each direct window')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--tight',action='store_true',help='bound both exponent loops and test exact dyadic order')
    mode.add_argument('--split',action='store_true',
                      help='also shorten the final exponent loop when near final primes are impossible')
    parser.add_argument('--hybrid',action='store_true',help='generate both windows, using direct recovery on the far side of the pole')
    parser.add_argument('--squeeze-all',action='store_true',
                        help='check every post-pole block with the smaller bound from its own prime')
    parser.add_argument('--count-tail',action='store_true',
                        help='use the divisor-count tail when it is cheaper than the squeeze')
    parser.add_argument('--group-kernel',action='store_true',
                        help='reuse one Lean import per group of uncompiled window leaves')
    parser.add_argument('--middle-pole',action='append',nargs=2,metavar=('PRIME','MODULE'),
                        help='use MODULE.original for the given prime in one hybrid row; may repeat')
    parser.add_argument('--auto-high-lines',type=int,metavar='MIN_EXPONENT',
                        help='split pre-pole exponent loops whose exact upper bound reaches this value')
    parser.add_argument('--squeeze-block',type=int,action='append',default=[],metavar='BLOCK_START',
                        help='replace a heavy post-pole block without rebuilding neighboring proofs')
    parser.add_argument('--location',type=Path,help='link already checked consecutive rows to an original-input theorem')
    parser.add_argument('--table-dir',type=Path,help='write the combined theorem and the optimized final coverage check')
    args=parser.parse_args()
    if not 85<=args.first<=args.last<=127:
        parser.error('The checked seven-exponent range is 85 through 127')
    if args.prefix_through is not None and not args.window_dir:
        parser.error('--prefix-through needs --window-dir')
    if args.short_residue and not args.lean_dir:
        parser.error('--short-residue requires --lean-dir')
    if args.direct_from is not None and (not args.window_dir or args.prefix_through is not None or args.span<1):
        parser.error('--direct-from needs --window-dir, a positive span and no --prefix-through')
    if args.hybrid and (not args.window_dir or args.direct_from is not None or args.prefix_through is not None or args.span<1):
        parser.error('--hybrid needs --window-dir and positive span; do not set other window modes')
    if (args.tight or args.split) and not (args.hybrid or args.direct_from is not None):
        parser.error('--tight and --split require hybrid or direct windows')
    if args.auto_high_lines is not None and (not args.hybrid or args.auto_high_lines<1):
        parser.error('--auto-high-lines requires a hybrid row and a positive exponent threshold')
    if args.squeeze_block and (not args.split or args.first!=args.last):
        parser.error('--squeeze-block requires one split row')
    if args.squeeze_all and not args.split:
        parser.error('--squeeze-all requires --split')
    if args.count_tail and not args.split:
        parser.error('--count-tail requires --split')
    if args.group_kernel and not (args.count_tail or args.squeeze_all):
        parser.error('--group-kernel requires --count-tail or --squeeze-all')
    middle_pole=[]
    for prime,module in (args.middle_pole or ()):
        if not args.hybrid or args.first!=args.last or not prime.isdecimal() or not re.fullmatch(r'[A-Z][A-Za-z0-9_]*',module):
            parser.error('--middle-pole requires one hybrid row, a decimal prime and a local Lean module')
        middle_pole.append((int(prime),module))
    for a in range(args.first,args.last+1):
        start,n,before,after,proof=screen(a)
        print(a,start,n,before,after,len(proof),flush=True)
        if args.lean_dir:
            write_generated(args.lean_dir/f'CountResidueA{a}.lean',lean_module(a,short=args.short_residue))
        if args.window_dir:
            if args.hybrid:
                poles=dict(high_line_poles(a,args.window_dir,args.auto_high_lines)) if args.auto_high_lines else {}
                poles.update(middle_pole)
                hybrid_windows(a,args.window_dir,args.span,poles.items(),tight=args.tight,partition=args.split,
                               squeeze_blocks=args.squeeze_block,squeeze_all=args.squeeze_all,count_tail=args.count_tail,
                               group_kernel=args.group_kernel)
            elif args.direct_from is None:
                prime_windows(a,args.window_dir,args.prefix_through)
            else:
                direct_windows(a,args.direct_from,args.window_dir,args.span,tight=args.tight,partition=args.split,
                               squeeze_blocks=args.squeeze_block,squeeze_all=args.squeeze_all,count_tail=args.count_tail,
                               group_kernel=args.group_kernel)
    if args.table_dir:
        if args.first<=127<=args.last:
            write_generated(args.table_dir/'CountResidueA127Fast.lean',lean_module(127,short=True,suffix='Fast'))
        write_generated(args.table_dir/'CountResidueTable245212.lean',aggregate(args.first,args.last))
    if args.location:
        location(args.first,args.last,args.location)
