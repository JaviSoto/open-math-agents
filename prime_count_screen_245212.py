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

def scan_slices(A,T,lower,upper):
    lo=lower
    while lo<=upper:
        span=16 if abs(lo-A//(2*T-A))<200 else 125
        hi=min(upper,lo+span-1)
        yield lo,hi
        lo=hi+1

def prime_windows(a,folder,through=None,*,build_prefix=False,middle_pole=None):
    """Use the improved bound to check only primes that can still occur."""
    _,_,_,upper,_=screen(a)
    A,S,T=coefficients(7,6,a)
    lower=A//(2*(2*T-A))+1
    prefix=f'CountWindowA{a}'
    imports=[]
    left,right=[],[]
    special,module=middle_pole or (None,None)
    if middle_pole and not (through is not None and lower<special<through):
        raise ValueError('The separate middle-prime proof must be inside the prefix')
    for lo,hi in scan_slices(A,T,lower,upper):
        if through is not None and hi>through:
            if lo!=through+1:
                raise ValueError(f'{through} is not the end of a generated interval')
            break
        group=right if middle_pole and lo>special else left
        chunks=[(lo,hi,group)]
        if middle_pole and lo<=special<=hi:
            chunks=[(lo,special-1,left),(special+1,hi,right)]
        for start,stop,group in chunks:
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
                (folder/(mod+'.lean')).write_text(data)
            imports.append('import '+mod)
            group.append(f'OMA.{mod}.block')
    if through is None:
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)≠(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) := by\n  intro hit'
        upper_proof=f'have upper:=(OMA.CountResidueA{a}.bound pp qp gt pq bp cp hit).2'
    else:
        if not left or through>=upper:
            raise ValueError('The prefix must be a nonempty proper subset of the full scan')
        prefix+=f'Through{through}'
        statement=f'OeisA245212.a (2^6*7^{a}*p^b*q^c)=(σ 1 (2^6*7^{a}*p^b*q^c):ℤ) → {through+1}≤p := by\n  intro hit\n  by_contra! small'
        upper=through
        upper_proof=f'have upper:p≤{through}:=by omega'
    certify='OMA.CountResidueWindow245212.certify'
    common=f'(M:={max(7,a+1)}) (by decide) (by decide) pp qp gt pq bp cp'
    lo=f'((by decide +kernel : {lower}≤_).trans lower)'
    if middle_pole:
        imports.append('import '+module)
        finish=f'''by_cases pole : p = {special}
  · subst p
    exact OMA.{module}.original qp pq bp cp hit
  rcases lt_or_gt_of_ne pole with before | after
  · exact {certify} (L:={lower}) (U:={special-1}) {common}
      {lo} (by omega) (by decide +kernel) {joins(left)} hit
  · exact {certify} (L:={special+1}) (U:={upper}) {common}
      after upper (by decide +kernel) {joins(right)} hit'''
    else:
        finish=f'''exact {certify} (L:={lower}) (U:={upper}) {common}
    {lo} upper (by decide +kernel) {joins(left)} hit'''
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
  {finish}
#print axioms original
end OMA.{prefix}
'''
    (folder/(prefix+'.lean')).write_text(root)

def direct_windows(a,first,folder,span,*,tight=False):
    """Generate compact low-side rows using direct recovery of the last prime."""
    _,length,_,last,_=screen(a)
    A,S,T=coefficients(7,6,a)
    if not max(7,a+1,2*T//(2*T-A))<first<=last:
        raise ValueError('The direct checker only covers primes beyond the low-side pole')
    mode='Tight' if tight else 'Direct'
    checker=f'CountWindow{mode}245212'
    prefix=f'Count{mode}A{a}From{first}'
    args=f'{64*7**a} {A} {S} {T} {length} p'
    args=f'{a} {args}' if tight else f'{args} {str(a%2==1).lower()}'
    imports=[]
    leaves=[]
    for lo in range(first,last+1,span):
        hi=min(last,lo+span-1)
        module=f'{prefix}S{lo}'
        imports.append(f'import {module}')
        leaves.append(f'OMA.{module}.ok')
        (folder/f'{module}.lean').write_text(f'''import {checker}

/-! Bounded exponent pairs for primes in [{lo},{hi}]. -/
namespace OMA.{module}
open OMA.{checker} OMA.CofactorEulerPair245212
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem ok : every {lo} {hi} (fun p => scan {args})=true := by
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
  exact OMA.{checker}.sound pp qp gt pq bp cp (mass_not_dvd qp (gt.trans pq) (by omega : {a}+1<q))
    window hit count
#print axioms original
end OMA.{prefix}
''')
    return prefix

def hybrid_windows(a,folder,span,middle_pole=None,*,tight=False):
    """Keep the original checker near the pole, and use direct recovery past it."""
    _,_,_,upper,_=screen(a)
    A,_,T=coefficients(7,6,a)
    gap=2*T-A
    lower=A//(2*gap)+1
    start=next((lo for lo,_ in scan_slices(A,T,lower,upper) if lo>=2*T//gap+100),None)
    if start is None:
        raise ValueError(f'No post-pole interval for exponent {a}')
    prime_windows(a,folder,start-1,build_prefix=True,middle_pole=middle_pole)
    low=direct_windows(a,start,folder,span,tight=tight)
    prefix=f'CountWindowA{a}Through{start-1}'
    root=f'CountHybridA{a}'
    (folder/f'{root}.lean').write_text(f'''import {prefix}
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

def pole_lines(a,prime,upper,folder,span):
    """Generate parallel exponent certificates for a separate middle-pole proof."""
    if min(upper,span)<1:
        raise ValueError('Both the exponent bound and block width must be positive')
    A,S,T=coefficients(7,6,a)
    root=f'HighPoleLinesA{a}P{prime}'
    condition=f'(OMA.RankThreeEightMoving245212.line {A} {S} {T} {prime} {prime+1})'
    imports=[]
    leaves=[]
    for lo in range(1,upper+1,span):
        stop=min(lo+span-1,upper)
        name=f'{root}At{lo}'
        (folder/f'{name}.lean').write_text(f'''import HighPoleShort245212
namespace OMA.{name}
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem block : OMA.CofactorEulerPair245212.every {lo} {stop} {condition}=true := by decide +kernel
end OMA.{name}
''')
        imports.append(f'import {name}\n')
        leaves.append(f'OMA.{name}.block')
    (folder/f'{root}.lean').write_text(''.join(imports)+f'''
namespace OMA.{root}
open OMA.RankThreeMiddle245212 (joinEvery)
theorem checked : OMA.CofactorEulerPair245212.every 1 {upper} {condition}=true :=
  {joins(leaves)}
end OMA.{root}
''')
    return root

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
    parser.add_argument('--window-dir',type=Path,help='write the shorter direct prime scan using the checked bounds')
    parser.add_argument('--prefix-through',type=int,help='use already checked windows through this inclusive endpoint to prove a lower bound')
    parser.add_argument('--direct-from',type=int,help='with --window-dir, use direct last-prime recovery after this inclusive start')
    parser.add_argument('--span',type=int,default=25,help='size of each direct window')
    parser.add_argument('--tight',action='store_true',help='bound both exponent loops and test exact dyadic order')
    parser.add_argument('--hybrid',action='store_true',help='generate both windows, using direct recovery on the far side of the pole')
    parser.add_argument('--middle-pole',nargs=2,metavar=('PRIME','MODULE'),
                        help='in one hybrid row, use MODULE.original to certify this one middle prime')
    parser.add_argument('--location',type=Path,help='link already checked consecutive rows to an original-input theorem')
    parser.add_argument('--table-dir',type=Path,help='write the combined theorem and the optimized final coverage check')
    args=parser.parse_args()
    if not 85<=args.first<=args.last<=127:
        parser.error('The checked seven-exponent range is 85 through 127')
    if args.prefix_through is not None and not args.window_dir:
        parser.error('--prefix-through needs --window-dir')
    if args.direct_from is not None and (not args.window_dir or args.prefix_through is not None or args.span<1):
        parser.error('--direct-from needs --window-dir, a positive span and no --prefix-through')
    if args.hybrid and (not args.window_dir or args.direct_from is not None or args.prefix_through is not None or args.span<1):
        parser.error('--hybrid needs --window-dir and positive span; do not set other window modes')
    if args.tight and not (args.hybrid or args.direct_from is not None):
        parser.error('--tight requires hybrid or direct windows')
    middle_pole=None
    if args.middle_pole:
        prime,module=args.middle_pole
        if not args.hybrid or args.first!=args.last or not prime.isdecimal() or not re.fullmatch(r'[A-Z][A-Za-z0-9_]*',module):
            parser.error('--middle-pole requires one hybrid row, a decimal prime and a local Lean module')
        middle_pole=(int(prime),module)
    for a in range(args.first,args.last+1):
        start,n,before,after,proof=screen(a)
        print(a,start,n,before,after,len(proof),flush=True)
        if args.lean_dir:
            (args.lean_dir/f'CountResidueA{a}.lean').write_text(lean_module(a))
        if args.window_dir:
            if args.hybrid:
                hybrid_windows(a,args.window_dir,args.span,middle_pole,tight=args.tight)
            elif args.direct_from is None:
                prime_windows(a,args.window_dir,args.prefix_through)
            else:
                direct_windows(a,args.direct_from,args.window_dir,args.span,tight=args.tight)
    if args.table_dir:
        if args.first<=127<=args.last:
            (args.table_dir/'CountResidueA127Fast.lean').write_text(lean_module(127,short=True))
        (args.table_dir/'CountResidueTable245212.lean').write_text(aggregate(args.first,args.last))
    if args.location:
        location(args.first,args.last,args.location)
