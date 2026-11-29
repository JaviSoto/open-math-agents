// B_(1,omega^(k-1)) modulo p^2 from a half-length discrete character sum.
// Build: c++ -O3 -std=c++17 -pthread bacher_height_digit.cpp -o bacher_height_digit
// Run: bacher_height_digit <odd prime p below 2^40> <even k> <threads> [primitive root]
#include <algorithm>
#include <cstdint>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
struct Digits { U lo, hi; };  // lo + p*hi, both in [0,p)

// Fixed-factor multiplication modulo p, with its exact quotient as well.
// The approximate quotient misses by at most one for 0 <= x < p < 2^40.
struct Factor {
    U value, reciprocal;
    Factor(U value, U p) : value(value), reciprocal((W(value) << 64) / p) {}
    inline U split(U x, U p, U& quotient) const {
        quotient = (W(x) * reciprocal) >> 64;
        U remainder = x * value - quotient * p; // low word of an integer in [0,2p)
        if (remainder >= p) { remainder -= p; ++quotient; }
        return remainder;
    }
    inline U mod(U x, U p) const { U q; return split(x, p, q); }
};

struct Product {
    Factor low, high;
    Product(Digits n, U p) : low(n.lo,p), high(n.hi,p) {}
    inline Digits mul(Digits x, U p) const {
        U carry;
        U y = low.split(x.lo, p, carry);
        U z = carry + low.mod(x.hi,p) + high.mod(x.lo,p);
        if (z >= p) z -= p;
        if (z >= p) z -= p;
        return {y,z};
    }
};

Digits plus(Digits a, Digits b, U p) {
    a.lo += b.lo; a.hi += b.hi;
    if (a.lo >= p) { a.lo -= p; ++a.hi; }
    if (a.hi >= p) a.hi -= p;
    return a;
}

Digits power(Digits x, W exponent, U p) {
    Digits result{1,0};
    while (exponent) {
        Product times(x,p);
        if (exponent & 1) result = times.mul(result,p);
        x = times.mul(x,p);
        exponent >>= 1;
    }
    return result;
}

std::vector<U> factors(U x) {
    std::vector<U> out;
    for (U d=2; d*d<=x; ++d) if (x%d==0) {
        out.push_back(d);
        do { x /= d; } while (x%d==0);
    }
    if (x>1) out.push_back(x);
    return out;
}

// S = sum (2 floor(g*a_j/p) - (g-1))*eta^(j+1) over the first half orbit,
// a_j = g^j mod p. Each worker advances its own Horner recurrence.
Digits digit(U p, U k, unsigned jobs, U g) {
    if (p<5 || p>=(U(1)<<40) || factors(p)!=std::vector<U>{p} ||
        k<2 || k>=p-1 || k%2 || !jobs || jobs>32)
        throw std::invalid_argument("expected prime 5<=p<2^40, even 2<=k<p-1, 1..32 workers");
    auto pf = factors(p-1);
    auto primitive = [&](U n) {
        return n<p && std::all_of(pf.begin(),pf.end(),
                [&](U f){return power({n,0},(p-1)/f,p).lo!=1;});
    };
    if (!g) { g=2; while (!primitive(g)) ++g; }
    if (!primitive(g)) throw std::invalid_argument("supplied g is not a primitive root");
    const W phi = W(p)*(p-1);
    Digits eta = power({g,0},W(k-1)*p,p);
    Product inverse(power(eta,phi-1,p),p);
    Factor step(g,p);
    auto block = [&](U lo,U hi) {
        Digits acc{0,0};
        U x=power({g,0},lo,p).lo;
        for (U j=lo; j<hi; ++j) {
            U carry;
            x=step.split(x,p,carry);
            acc=inverse.mul(acc,p);
            // Signed addition of 2*carry-(g-1); magnitude < p.
            U left=acc.lo+2*carry;
            if (left<g-1) {
                acc.lo=left+p-(g-1);
                acc.hi=acc.hi ? acc.hi-1 : p-1;
            } else {
                acc.lo=left-(g-1);
                if (acc.lo>=p) { acc.lo-=p; if (++acc.hi==p) acc.hi=0; }
            }
        }
        return Product(power(eta,hi,p),p).mul(acc,p);
    };
    const U half=(p-1)/2;
    std::vector<std::future<Digits>> tasks;
    for (unsigned j=0; j<jobs; ++j)
        tasks.push_back(std::async(std::launch::async,block,half*j/jobs,half*(j+1)/jobs));
    Digits sum{0,0};
    for (auto& future : tasks) sum=plus(sum,future.get(),p);
    Digits scale=plus(Product({g,0},p).mul(eta,p),{p-1,p-1},p); // g*eta-1
    if (!scale.lo) throw std::logic_error("unexpected zero denominator");
    return Product(power(scale,phi-1,p),p).mul(sum,p);
}

int main(int argc,char** argv) {
    if (argc!=4 && argc!=5) throw std::invalid_argument("usage: bacher_height_digit p k threads [g]");
    auto v=digit(std::stoull(argv[1]),std::stoull(argv[2]),std::stoul(argv[3]),
                 argc==5 ? std::stoull(argv[4]) : 0);
    std::cout << v.lo << ' ' << v.hi << '\n';
}
