// Compute B_e/e modulo p² in one pass through a primitive-root orbit for
// 7 <= p < 2³¹, even e >= 4, p ∤ e, and e != 0,2 modulo p-1.
// Compile: c++ -std=c++17 -O3 bernoulli_local_digit.cpp -o local_digit
#include <algorithm>
#include <cstdint>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;

U power(U a,U b,U m) {
    U v=1;
    while (b) {
        if (b&1) v=W(v)*a%m;
        b/=2;
        a=W(a)*a%m;
    }
    return v;
}

std::vector<U> factors(U n) {
    std::vector<U> f;
    for (U i=2;i*i<=n;++i) if (n%i==0) {
        f.push_back(i);
        do {n/=i;} while (n%i==0);
    }
    if (n>1) f.push_back(n);
    return f;
}

std::pair<U,U> digits(U p,U e,unsigned jobs) {
    if (p>=1ULL<<31 || p<7 || factors(p)!=std::vector<U>{p} || e<4 || e%2 ||
        !((e-2)%(p-1)) || !(e%(p-1)) || !(e%p) || jobs==0 || jobs>32)
        throw std::invalid_argument("invalid prime, exponent, branch, or worker count");
    const U m=p*p, a=(e-1)%p;
    auto fac=factors(p-1);
    U g=2;
    while (std::any_of(fac.begin(),fac.end(),[&](U q){return power(g,(p-1)/q,p)==1;})) ++g;
    const U mult=power(g,e-1,m), small=power(g,e-2,p);
    auto work=[&](U lo,U hi) {
        U x=power(g,lo,p);
        U w=power(x,e-1,m), v=power(small,lo+1,p), second=0;
        W first=0;
        for (U t=lo;t<hi;++t) {
            U raw=g*x, c=raw/p; x=raw%p;
            U d=c*v%p;
            // (gx-pc)^(e-1) modulo p²; v is x_new^(e-2) modulo p.
            U term=W(mult)*w%m, sub=p*((a*d)%p);
            w=(term>=sub) ? term-sub : (term+m)-sub;
            first+=W(c)*w;
            second+=c*d%p;
            v=v*small%p;
        }
        return std::pair<U,U>{first%m,second%p};
    };
    std::vector<std::future<std::pair<U,U>>> chunks;
    for (unsigned j=0;j<jobs;++j)
        chunks.push_back(std::async(std::launch::async,work,(p-1)*j/jobs,(p-1)*(j+1)/jobs));
    W first=0;
    U second=0;
    for (auto& chunk:chunks) {auto [f,s]=chunk.get();first+=f;second+=s;}
    U quadratic=(a*((p+1)/2)%p)*(second%p)%p;
    U denominator=(power(g,e,m)+m-1)%m;
    U inverse=power(denominator,p*(p-1)-1,m);
    if (W(denominator)*inverse%m!=1) throw std::logic_error("noninvertible denominator");
    U result=((first+W(p)*quadratic)%m)*inverse%m;
    return {result%p,result/p};
}

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("usage: local_digit prime even-exponent workers");
    auto [a,b]=digits(std::stoull(argv[1]),std::stoull(argv[2]),std::stoul(argv[3]));
    std::cout<<a<<" "<<b<<"\n";
}
