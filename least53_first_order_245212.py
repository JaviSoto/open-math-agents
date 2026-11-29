"""Optional two-variable refinement of least53_fixed_overflow_245212.certify_count.

Use certify_first_order(order,least,exponent,count,max_bases=30000).
The return convention is the same; the work limit leaves an explicit
unproved orientation, never an exclusion. The original packet is unchanged.
"""
from least53_fixed_overflow_245212 import certify_count, coefficients, terminal_rejected


def lower_root(n, exponent):
    """Floor of the positive integer root, using exact comparisons."""
    if n < 2 or exponent == 1:
        return n
    low,high = 0,1 << ((n.bit_length()+exponent-1)//exponent)
    while high-low>1:
        mid=(low+high)//2
        if mid**exponent <= n:
            low=mid
        else:
            high=mid
    return low


def prime_interval(A,S,H,C,row,original_upper):
    b,c=row['b'],row['c']
    T=A*C+S
    D=H*C-T
    X=A*b*(c+1)+S
    Y=A*(b+1)*c+S
    u=max(row['lower'],X//D+1)
    # q^c >= p^(b-1)/(2*(A*(c+1)+S)). Work only with a bounded integer;
    # fallback q > p >= u also gives a valid (usually weaker) lower bound.
    z=u+1
    if (b-1)*u.bit_length() <= 300_000:
        z=max(z,lower_root(u**(b-1)//(2*(A*(c+1)+S)),c))
    d=D*z-Y
    v=original_upper
    if d>0:
        # The tail of total degree >=2 is <=5*T/p^2 for p>=5.
        v=min(v,(X*z*u+5*T*z)//(d*u))
    return u,v,z


def certify_first_order(order,least,exponent,count,*,max_bases=30000):
    if max_bases<0:
        raise ValueError('max_bases must be nonnegative')
    result=certify_count(order,least,exponent,count,survey=True)
    if result['status']=='proved':
        return result
    A,S,H=coefficients(order,least,exponent)
    for row in result['rows']:
        if row['reason']!='unproved':
            continue
        u,v,z=prime_interval(A,S,H,count,row,result['upper'])
        row['refined_lower'],row['refined_upper'],row['last_prime_lower']=u,v,z
        if v-u+1<=max_bases and all(terminal_rejected(A,S,H,p,row['b'],row['c'])
                                    for p in range(u,v+1)):
            row['reason']='two-variable interval and exact terminal test'
    if all(r['reason']!='unproved' for r in result['rows']):
        result['status']='proved'
    return result
