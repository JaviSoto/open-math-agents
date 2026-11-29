// Independent direct reference calculation for any row of the gap supplement.
// c++ -O3 -std=c++17 direct_irregular_digits.cpp -o /tmp/direct_irregular_digits
// /tmp/direct_irregular_digits p k
#include <cstdint>
#include <iostream>
#include <stdexcept>

using U = std::uint64_t;
using Wide = __uint128_t;

// A residue a is represented by a*2^64 mod m. In the stated input range,
// a*b + q*m < 2^128 throughout this Montgomery reduction.
struct Montgomery {
    U m, negative_inverse, one;
    explicit Montgomery(U modulus) : m(modulus) {
        U inverse = 1;
        for (int j = 0; j < 6; ++j) inverse *= 2 - m*inverse;
        negative_inverse = -inverse;
        one = (Wide(1)<<64) % m;
    }
    U mul(U a, U b) const {
        Wide product = Wide(a)*b;
        U correction = U(product)*negative_inverse;
        U result = (product + Wide(correction)*m) >> 64;
        return result >= m ? result - m : result;
    }
    U add(U a, U b) const { return a+b >= m ? a+b-m : a+b; }
};

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("expected prime p and even irregular index k");
    U p = std::stoull(argv[1]), k = std::stoull(argv[2]);
    if (p<5 || !(p&1) || p>=(1ULL<<28) || !k || (k&1) || k>=p-1)
        throw std::invalid_argument("invalid row");
    Montgomery mod(p*p);
    U first=0, second=0, base=0;
    for (U x=1; x<=p/2; ++x) {
        base = mod.add(base, mod.one);
        U a=mod.one, b=mod.one, term=base, e=k-1, f=k+p-2;
        while (f) {
            if (e&1) a=mod.mul(a,term);
            if (f&1) b=mod.mul(b,term);
            term=mod.mul(term,term);
            e >>= 1;
            f >>= 1;
        }
        first=mod.add(first,a);
        second=mod.add(second,b);
    }
    first=mod.mul(first,1);
    second=mod.mul(second,1);
    if (first%p || second%p) throw std::invalid_argument("nonintegral half-sum digits");
    std::cout << first/p << ' ' << second/p << '\n';
}
