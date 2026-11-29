// Independent direct evaluation of sum a*omega(a)^(k-1) modulo p^3;
// only the division by p at the end is used. C++17, -O3 -pthread.
#include <algorithm>
#include <cstdint>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;

struct Mod {
    W m, one;
    U lower, upper, inv;
    explicit Mod(W modulus) : m(modulus), lower(U(modulus)), upper(U(modulus>>64)) {
        // R=2^128. Here m<2^108, so the additions below do not overflow W.
        one = ((W(1)<<127)%m*2)%m;
        U z=1;
        for (int i=0; i<6; ++i) z*=2-lower*z;
        inv=0-z;
    }
    inline W mul(W a,W b) const {
        // 4-limb product, followed by two word-by-word Montgomery reductions.
        // a,b<m<2^108: each high limb is below 2^44.
        U a0=U(a), a1=U(a>>64), b0=U(b), b1=U(b>>64);
        W u=W(a0)*b0;
        W v=W(a0)*b1+W(a1)*b0+(u>>64);
        W w=W(a1)*b1+(v>>64);
        U t0=U(u), t1=U(v), t2=U(w), t3=U(w>>64);
        U m0=t0*inv;
        W c0=(W(m0)*lower+t0)>>64;
        W c1=W(m0)*upper+t1+c0;
        U m1=U(c1)*inv;
        W d0=(W(m1)*lower+U(c1))>>64;
        W d1=W(m1)*upper+t2+(c1>>64)+d0;
        W result=(W(t3+U(d1>>64))<<64)+U(d1);
        return result>=m ? result-m : result;
    }
    W enter(U n) const {
        W a=one,z=0;
        for (;n;n>>=1) {
            if (n&1) { z+=a; if (z>=m) z-=m; }
            a+=a; if (a>=m) a-=m;
        }
        return z;
    }
    W pow(W x,W e) const {
        W z=one;
        for (;e;e>>=1) { if (e&1) z=mul(z,x); x=mul(x,x); }
        return z;
    }
};

std::vector<U> factors(U n) {
    std::vector<U> f;
    for (U d=2;d*d<=n;++d) if (n%d==0) {
        f.push_back(d); do { n/=d; } while (n%d==0);
    }
    if (n>1) f.push_back(n);
    return f;
}

int main(int argc,char** argv) {
    if (argc!=4) throw std::invalid_argument("usage: bacher_direct_moment p k workers");
    U p=std::stoull(argv[1]), k=std::stoull(argv[2]), workers=std::stoull(argv[3]);
    if (p<5 || p>=(U(1)<<36) || k<2 || k>=p-1 || k%2 || !workers || workers>32 ||
        factors(p)!=std::vector<U>{p}) throw std::invalid_argument("invalid prime, index or worker count");
    const W m=W(p)*p*p;
    Mod mod(m);
    auto f=factors(p-1);
    // Use the second small primitive root so this is also a different ordering
    // from the carry-sum implementation.
    U g=1,found=0;
    while (found<2) {
        ++g;
        if (g>=p) throw std::logic_error("second primitive root not found");
        auto rep=mod.enter(g);
        if (std::all_of(f.begin(),f.end(),[&](U q){return mod.mul(mod.pow(rep,(p-1)/q),1)%p!=1;}))
            ++found;
    }
    if (g>UINT64_MAX/p) throw std::overflow_error("primitive-root step exceeds a word");
    W eta=mod.pow(mod.enter(g),W(k-1)*p*p), inverse=mod.pow(eta,p-2);
    U half=(p-1)/2;
    auto block=[&](U lo,U hi) -> W {
        if (lo==hi) return 0;
        U a=mod.mul(mod.pow(mod.enter(g),lo),1)%p;
        W acc=0;
        for (U j=lo;j<hi;++j) {
            acc=mod.mul(acc,inverse); // acc stays in ordinary representation
            acc+=2*a;
            if (acc<p) acc+=m;
            acc-=p;
            if (acc>=m) acc-=m;
            a=(a*g)%p;
        }
        return mod.mul(acc,mod.pow(eta,hi-1));
    };
    std::vector<std::future<W>> tasks;
    for (U j=0;j<workers;++j)
        tasks.push_back(std::async(std::launch::async,block,half*j/workers,half*(j+1)/workers));
    W s=0;
    for (auto& f : tasks) { s+=f.get(); if (s>=m) s-=m; }
    if (s%p) throw std::logic_error("nonintegral character moment");
    s/=p;
    std::cout << U(s%p) << ' ' << U(s/p) << '\n';
}
