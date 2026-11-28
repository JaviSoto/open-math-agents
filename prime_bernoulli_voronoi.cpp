// Evaluate B_k mod p at a specified prime p<2^32 and even 2<=k<p-1.
// A primitive root indexes all nonzero residues. No irregular-prime data
// or Bernoulli factorization is used. C++17, e.g. with -O3.
#include <algorithm>
#include <cstdint>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;

U modpow(U x, U e, U p) {
    U y=1;
    while (e) {
        if (e&1) y=y*x%p;
        e/=2;
        x=x*x%p;
    }
    return y;
}

std::vector<U> factors(U n) {
    std::vector<U> out;
    for (U d=2;d*d<=n;++d) if (n%d==0) {
        out.push_back(d);
        do {n/=d;} while (n%d==0);
    }
    if (n>1) out.push_back(n);
    return out;
}

U residue(U p, U k, unsigned workers) {
    if (p<5 || p>UINT32_MAX || factors(p)!=std::vector<U>{p} ||
        k<2 || k>=p-1 || k%2 || workers==0 || workers>64)
        throw std::invalid_argument("expected prime p<2^32, even 2<=k<p-1, 1..64 workers");
    const auto primeFactors=factors(p-1);
    U g=2;
    while (std::any_of(primeFactors.begin(),primeFactors.end(),
                       [&](U q){return modpow(g,(p-1)/q,p)==1;})) ++g;
    U multiplier=modpow(g,k-1,p);
    auto block=[&](U lo,U hi) {
        U a=modpow(g,lo,p), power=modpow(multiplier,lo+1,p), sum=0;
        for (U j=lo;j<hi;++j) {
            U raw=g*a;
            U carry=raw/p;
            sum=(sum+carry*power)%p;
            a=raw%p;
            power=power*multiplier%p;
        }
        return sum;
    };
    std::vector<std::future<U>> parts;
    for (unsigned i=0;i<workers;++i)
        parts.push_back(std::async(std::launch::async,block,(p-1)*i/workers,(p-1)*(i+1)/workers));
    U sum=0;
    for (auto& part : parts) sum=(sum+part.get())%p;
    return (sum*k%p)*modpow((modpow(g,k,p)+p-1)%p,p-2,p)%p;
}

int main(int argc, char** argv) {
    if (argc!=4) throw std::invalid_argument("usage: prime_bernoulli_voronoi p k workers");
    U p=std::stoull(argv[1]),k=std::stoull(argv[2]);
    std::cout<<residue(p,k,std::stoul(argv[3]))<<'\n';
}
