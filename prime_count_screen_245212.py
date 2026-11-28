"""Exclude short divisor counts before setting the first-prime search limit.

For h=64*7^a, enumerate all positive exponent pairs at each divisor count.
A prime-power moment identity is tested modulo small powers of 2,3,5,7.
Only an empty list of admissible unit-residue pairs excludes an exponent pair.
"""
from functools import cache
from math import gcd, isqrt
from pathlib import Path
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

def lean_module(a, short=False):
    lo,hi,_,after,rejected=screen(a)
    entries=','.join(f'({b},{c},{m})' for (b,c),m in sorted(rejected.items()))
    source='CountResidueCover245212' if short else 'CountResidueBound245212'
    cover='OMA.CountResidueCover245212.covers_of_short (by decide +kernel)' if short else 'by decide +kernel'
    suffix='Fast' if short else ''
    return f'''import {source}

/-! Kernel-checked divisor-count constraints at exact exponent {a} of seven. -/
namespace OMA.CountResidueA{a}{suffix}
open OMA.CountResidueBound245212
open scoped ArithmeticFunction.sigma
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def rows:List Row:=[{entries}]
private theorem tested:∀r∈rows,proved {a} r:=by decide +kernel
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

def prime_windows(a,folder,through=None):
    """Use the improved bound to check only primes that can still occur."""
    _,_,_,upper,_=screen(a)
    A,S,T=coefficients(7,6,a)
    lower=A//(2*(2*T-A))+1
    prefix=f'CountWindowA{a}'
    imports=[]
    leaves=[]
    lo=lower
    while lo<=upper:
        span=16 if abs(lo-A//(2*T-A))<200 else 125
        hi=min(upper,lo+span-1)
        if through is not None and hi>through:
            if lo!=through+1:
                raise ValueError(f'{through} is not the end of a generated interval')
            break
        mod=prefix+f'S{lo}'
        expr=f'OMA.FixedLeastPoleWindows245212.either {64*7**a} {A} {S} {T} {max(7,a+1)}'
        leaf=f'OMA.{mod}.block'
        data=f'''import CountResidueWindow245212
namespace OMA.{mod}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem block : OMA.CofactorEulerPair245212.every {lo} {hi} ({expr})=true := by decide +kernel
end OMA.{mod}
'''
        if through is None:
            (folder/(mod+'.lean')).write_text(data)
        imports.append('import '+mod)
        leaves.append(leaf)
        lo=hi+1
    if through is None:
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)≠(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) := by\n  intro hit'
        upper_proof=f'have upper:=(OMA.CountResidueA{a}.bound pp qp gt pq bp cp hit).2'
    else:
        if not leaves or through>=upper:
            raise ValueError('The prefix must be a nonempty proper subset of the full scan')
        prefix+=f'Through{through}'
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)=(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) → {through+1}≤p := by\n  intro hit\n  by_contra! small'
        upper=through
        upper_proof=f'have upper:p≤{through}:=by omega'
    root='\n'.join(imports)+f'''
import CountResidueA{a}
namespace OMA.{prefix}
open OMA.RankThreeMiddle245212 (joinEvery)
open scoped ArithmeticFunction.sigma
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem original {{p q b c:ℕ}} (pp:p.Prime) (qp:q.Prime) (gt:7<p) (pq:p<q) (bp:0<b) (cp:0<c) :
    {statement}
  have lower:=OMA.FixedLeastStart245212.fixed (k:=6) (a:={a}) (by decide : Nat.Prime 7) (by decide) pp qp gt pq bp hit
  {upper_proof}
  exact OMA.CountResidueWindow245212.certify (L:={lower}) (U:={upper}) (M:={max(7,a+1)}) (by decide) (by decide) pp qp gt pq bp cp
    ((by decide +kernel : {lower}≤_).trans lower) upper (by decide +kernel) {joins(leaves)} hit
#print axioms original
end OMA.{prefix}
'''
    (folder/(prefix+'.lean')).write_text(root)

def direct_windows(a,first,folder,span):
    """Generate compact low-side rows using direct recovery of the last prime."""
    _,length,_,last,_=screen(a)
    A,S,T=coefficients(7,6,a)
    if not max(7,a+1,2*T//(2*T-A))<first<=last:
        raise ValueError('The direct checker only covers primes beyond the low-side pole')
    prefix=f'CountDirectA{a}From{first}'
    imports=[]
    leaves=[]
    for lo in range(first,last+1,span):
        hi=min(last,lo+span-1)
        module=f'{prefix}S{lo}'
        imports.append(f'import {module}')
        leaves.append(f'OMA.{module}.ok')
        (folder/f'{module}.lean').write_text(f'''import CountWindowDirect245212

/-! Bounded exponent pairs for primes in [{lo},{hi}]. -/
namespace OMA.{module}
open OMA.CountWindowDirect245212 OMA.CofactorEulerPair245212
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem ok : every {lo} {hi} (fun p => scan {64*7**a} {A} {S} {T} {length} p {str(a%2==1).lower()})=true := by
  decide +kernel
end OMA.{module}
''')
    module=f'CountResidueA{a}'+('Fast' if a==127 else '')
    (folder/f'{prefix}.lean').write_text('\n'.join(imports)+f'''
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
  have window := OMA.CofactorEulerPair245212.checked {joins(leaves)} lo upper
  exact sound pp qp gt pq bp cp (mass_not_dvd qp (gt.trans pq) (by omega : {a}+1<q))
    window hit count
#print axioms original
end OMA.{prefix}
''')

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first',type=int);parser.add_argument('last',type=int)
    parser.add_argument('--lean-dir',type=Path,help='write one replayable Lean module per exponent')
    parser.add_argument('--window-dir',type=Path,help='write the shorter direct prime scan using the checked bounds')
    parser.add_argument('--prefix-through',type=int,help='use already checked windows through this inclusive endpoint to prove a lower bound')
    parser.add_argument('--direct-from',type=int,help='with --window-dir, use direct last-prime recovery after this inclusive start')
    parser.add_argument('--span',type=int,default=25,help='size of each direct window')
    parser.add_argument('--table-dir',type=Path,help='write the combined theorem and the optimized final coverage check')
    args=parser.parse_args()
    if args.prefix_through is not None and not args.window_dir:
        parser.error('--prefix-through needs --window-dir')
    if args.direct_from is not None and (not args.window_dir or args.prefix_through is not None or args.span<1):
        parser.error('--direct-from needs --window-dir, a positive span and no --prefix-through')
    for a in range(args.first,args.last+1):
        start,n,before,after,proof=screen(a)
        print(a,start,n,before,after,len(proof),flush=True)
        if args.lean_dir:
            (args.lean_dir/f'CountResidueA{a}.lean').write_text(lean_module(a))
        if args.window_dir:
            if args.direct_from is None:
                prime_windows(a,args.window_dir,args.prefix_through)
            else:
                direct_windows(a,args.direct_from,args.window_dir,args.span)
    if args.table_dir:
        if args.first<=127<=args.last:
            (args.table_dir/'CountResidueA127Fast.lean').write_text(lean_module(127,short=True))
        (args.table_dir/'CountResidueTable245212.lean').write_text(aggregate(args.first,args.last))
