// First divided-Bernoulli difference for an irregular pair (p,k).
// Uses the second-order Voronoi expansion described in smooth-quartic-support.md.
// Compile: c++ -std=c++17 -O3 bernoulli_branch_delta.cpp -o branch_delta
#include <algorithm>
#include <cstdint>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;

U power(U a, U b, U m) {
    U z=1;
    while (b) {
        if (b&1) z=W(z)*a%m;
        b/=2;
        a=W(a)*a%m;
    }
    return z;
}

std::vector<U> divisors(U n) {
    std::vector<U> out;
    for (U i=2;i*i<=n;++i) if (n%i==0) {
        out.push_back(i);
        do { n/=i; } while (n%i==0);
    }
    if (n>1) out.push_back(n);
    return out;
}

U delta(U p, U k, unsigned jobs) {
    if (p>=1ULL<<31 || p<7 || divisors(p)!=std::vector<U>{p} ||
        k<4 || k>=p-1 || k%2 || jobs==0 || jobs>32)
        throw std::invalid_argument("expected prime 7<=p<2^31, even 4<=k<p-1, 1..32 workers");
    auto factors=divisors(p-1);
    U g=2;
    while (std::any_of(factors.begin(),factors.end(),
            [&](U q){return power(g,(p-1)/q,p)==1;})) ++g;
    const U s=p*p, qg=(power(g,p-1,s)-1)/p;
    const U inverse=power(g,p-2,p), step=power(g,k-1,p);
    auto block=[&](U lo,U hi) {
        U x=power(g,lo,p), qi=(power(x,p-1,s)-1)/p;
        U inv=power(inverse,lo+1,p), w=power(step,lo+1,p);
        U first=0,second=0,irregular=0;
        for (U t=lo;t<hi;++t) {
            U raw=g*x, carry=raw/p;
            x=raw%p;
            qi=(qi+qg+carry*inv)%p;
            U weighted=carry*w%p;
            irregular+=weighted;
            first+=(weighted*qi)%p;
            second+=((carry*weighted%p)*inv)%p;
            inv=inv*inverse%p;
            w=w*step%p;
        }
        return std::pair<U,U>{(2*(first%p)+p-second%p)%p,irregular%p};
    };
    std::vector<std::future<std::pair<U,U>>> parts;
    for (unsigned j=0;j<jobs;++j)
        parts.push_back(std::async(std::launch::async,block,(p-1)*j/jobs,(p-1)*(j+1)/jobs));
    U total=0,reg=0;
    for (auto& part:parts) { auto [v,b]=part.get(); total+=v; reg+=b; }
    if (reg%p) throw std::invalid_argument("first-order Voronoi sum is nonzero: regular index");
    U scale=2*((power(g,k,p)+p-1)%p)%p;
    return total%p*power(scale,p-2,p)%p;
}

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("usage: branch_delta p k workers");
    U p=std::stoull(argv[1]),k=std::stoull(argv[2]);
    std::cout<<delta(p,k,std::stoul(argv[3]))<<"\n";
}
