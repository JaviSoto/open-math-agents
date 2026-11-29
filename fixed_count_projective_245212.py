"""Bounded exact fixed-count sieve using necessary projections modulo coprime moduli.

certify_projected(order,least,exponent,count) returns the same proved/unproved
records as least53_first_order_245212.certify_first_order. It only tests
orientations the earlier methods left unresolved. No probable-prime tests.
CLI: python3 fixed_count_projective_245212.py ORDER LEAST EXPONENT FIRST_COUNT LAST_COUNT.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from math import gcd, isqrt
from least53_fixed_overflow_245212 import coefficients, moments, terminal_rejected
from least53_first_order_245212 import certify_first_order


def projected(A,S,H,b,c,modulus,residues=None):
    """All supplied middle residues compatible with some unit last residue."""
    units=[i for i in range(1,modulus) if gcd(i,modulus)==1]
    right={moments(x,c,modulus) for x in units}
    A,S,H=A%modulus,S%modulus,H%modulus
    allowed=set()
    for p in units if residues is None else set(units).intersection(residues):
        w,s,t=moments(p,b,modulus)
        a,v,h=A*w%modulus,S*s%modulus,H*t%modulus
        if any((a*W+v*V-h*T)%modulus==0 for W,V,T in right):
            allowed.add(p)
    return allowed


DEFAULT_WIDTH = 2_000_000_000


def interval_sieve(A,S,H,b,c,first,last,*,max_width=DEFAULT_WIDTH,exact_limit=256):
    """Intersect exact periodic residue masks in bounded-memory segments."""
    if last<first:
        return {'status':'proved','reason':'empty interval'}
    if max_width is not None and last-first+1>max_width:
        return {'status':'unproved','reason':'interval work budget'}
    g=gcd(gcd(A,S),H)
    parameters=(A//g,S//g,H//g,b,c)
    moduli=[m for p,m in ((2,64),(3,81),(5,125),(7,49)) if p<first]
    primes=[p for p in range(11,min(258,first)) if all(p%d for d in range(2,isqrt(p)+1))]
    moduli.extend(p for p in primes if p<=127)
    chunk=min(1<<18,last-first+1)
    masks=[]
    for m in moduli:
        allowed=projected(*parameters,m)
        if not allowed:
            return {'status':'proved','reason':f'no unit pair modulo {m}'}
        # Bit i is 1 exactly when i%m is an allowed middle residue. Keep
        # a full extra period to support shifting to each segment's origin.
        bits=sum(1<<i for i in allowed)
        period=m
        while period<chunk+m:
            bits|=bits<<period
            period*=2
        masks.append((m,bits & ((1<<(chunk+m))-1)))
    remaining=[]
    for start in range(first,last+1,chunk):
        live=(1<<min(chunk,last-start+1))-1
        for m,mask in masks:
            live&=mask>>(start%m)
            if not live:
                break
        if len(remaining)+live.bit_count()>100_000:
            return {'status':'unproved','reason':'candidate work budget'}
        while live:
            bit=live & -live
            remaining.append(start+bit.bit_length()-1)
            live-=bit
    first_pool=len(remaining)
    for m in primes:
        if m<=127:
            continue
        if len(remaining)<=exact_limit:
            break
        allowed=projected(*parameters,m,{p%m for p in remaining})
        remaining=[p for p in remaining if p%m in allowed]
        moduli.append(m)
    info={'first':first,'last':last,'first_pool':first_pool,'moduli':moduli,
          'last_candidates':len(remaining)}
    if len(remaining)>exact_limit:
        return dict(info,status='unproved',reason='terminal work budget')
    for p in remaining:
        if not terminal_rejected(A,S,H,p,b,c):
            return dict(info,status='unproved',reason=f'uncertified base {p}')
    return dict(info,status='proved',reason='residue projections and exact terminal test')


def certify_projected(order,least,exponent,count,*,exact_limit=256,max_width=DEFAULT_WIDTH):
    result=certify_first_order(order,least,exponent,count)
    if result['status']=='proved':
        return result
    A,S,H=coefficients(order,least,exponent)
    for row in result['rows']:
        if row['reason']!='unproved':
            continue
        certificate=interval_sieve(A,S,H,row['b'],row['c'],
            row['refined_lower'],row['refined_upper'],
            exact_limit=exact_limit,max_width=max_width)
        row['projection']=certificate
        if certificate['status']=='proved':
            row['reason']=certificate['reason']
    if all(r['reason']!='unproved' for r in result['rows']):
        result['status']='proved'
    return result


def replay(order,least,exponent,first,last):
    """Check every integer count in the inclusive range, exiting nonzero on a survivor."""
    if not 4<=first<=last:
        raise ValueError('need a nonempty inclusive count interval starting at 4 or later')
    trace=sha256()
    orientations=projected_rows=candidates=0
    for count in range(first,last+1):
        result=certify_projected(order,least,exponent,count)
        if result['status']!='proved':
            print(json.dumps(result,sort_keys=True))
            return 1
        trace.update((json.dumps(result,sort_keys=True,separators=(',',':'))+'\n').encode())
        orientations+=len(result['rows'])
        for row in result['rows']:
            if 'projection' in row:
                projected_rows+=1
                candidates+=row['projection'].get('last_candidates',0)
    print(f'proved order={order} least={least} exponent={exponent} counts={first}..{last} '
          f'products={last-first+1} orientations={orientations} '
          f'projected={projected_rows} projected_terminal_candidates={candidates}')
    print('ordered_result_sha256='+trace.hexdigest())
    return 0


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    for key in ('order','least','exponent','first_count','last_count'):
        cli.add_argument(key,type=int)
    args=cli.parse_args()
    raise SystemExit(replay(args.order,args.least,args.exponent,args.first_count,args.last_count))
