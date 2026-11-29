"""Reconstruct the cyclic octic field and its relative class number directly.

Only exact integer arithmetic and the single rational prime 3664249 are
used. The independent half-character check does not use orbit labels.
"""
from flint import fmpz, fmpz_mat, fmpz_poly


def reconstruct(p=3_664_249, g=11):
    if not fmpz(p).is_prime() or any(pow(g,(p-1)//int(q),p)==1 for q,_ in fmpz(p-1).factor()):
        raise ValueError("prime or primitive root check failed")
    if (p-1)%16 != 8:
        raise ValueError("this field must have odd octic characters")
    f=(p-1)//8
    # eta_j = sum of zeta_p^a over the j-th power-residue coset.
    labels=bytearray(p)
    sums=[0]*8
    a=1
    for i in range(p-1):
        j=i%8
        sums[j]+=a
        labels[a]=j
        a=a*g%p
    if a!=1 or sum(sums)!=p*(p-1)//2:
        raise ValueError("orbit verification")
    diffs=[sums[j]-sums[j+4] for j in range(4)]
    if any(d%p for d in diffs): raise ValueError("nonintegral coefficients")
    beta=fmpz_poly([d//p for d in diffs])
    cyclo=fmpz_poly([1,0,0,0,1])
    norm=int(cyclo.resultant(beta))
    if norm%8: raise ValueError("nonintegral relative class number")
    h=norm//8

    # Direct, independent classification of a<=p/2 via a^((p-1)/8).
    root=pow(g,f,p)
    residues={pow(root,j,p):j for j in range(8)}
    half=[0]*8
    for a in range(1,(p+1)//2):
        half[residues[pow(a,f,p)]]+=1
    U=fmpz_poly([half[j]-half[j+4] for j in range(4)])
    j=residues[pow(2,f,p)]
    X=fmpz_poly([0,1])
    if ((X**((-j)%8)-2)*beta-U)%cyclo:
        raise ValueError("weighted moment and independent half-sum disagree")

    # Cyclotomic numbers give the multiplication matrix of eta_0.
    # A solution a+b=c in classes (0,j,k) has a/c and 1-a/c in
    # classes -k and j-k. The zero sum occurs only in column j=4.
    pairs=[[0]*8 for _ in range(8)]
    for s in range(2,p):
        pairs[labels[s]][labels[1-s+p]]+=1
    matrix=fmpz_mat([[pairs[(-k)%8][(j-k)%8]-(f if j==4 else 0)
                       for j in range(8)] for k in range(8)])
    polynomial=matrix.charpoly()
    derivative=polynomial.derivative()
    discr=int(polynomial.resultant(derivative))  # (-1)^(8*7/2)=1
    idx2,rem=divmod(discr,p**7)
    if rem or not fmpz(idx2).is_square():
        raise ValueError("conductor-discriminant check failed")
    zeros=[j for j in (1,3,5,7) if int(beta(pow(root,j,p)))%p==0]
    print("B_1 character coefficients:",[int(x) for x in beta.coeffs()])
    print("norm",norm,"relative class number",h,"factorization",fmpz(h).factor())
    print("p-adic embedding exponents annihilating the numerator:",zeros)
    print("minimal polynomial (constant first):",[int(x) for x in polynomial.coeffs()])
    print("power-basis index in the octic field:",fmpz(idx2).sqrt())
    return h,polynomial


if __name__=="__main__":
    result,_=reconstruct()
    if result!=3_664_249*59_417: raise ValueError("unexpected class number")
