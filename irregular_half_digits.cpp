// The two Buhler-Harvey half-sum digits, for a supplied irregular pair.
// c++ -std=c++17 -O3 irregular_half_digits.cpp -o /tmp/irregular_half_digits
// Pass p k for one row, or pipe rows "p k C13 C16" into the program.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Wide = __uint128_t;

U powmod(U a, U e, U modulus) {
    U value = 1;
    while (e) {
        if (e & 1) value = Wide(value) * a % modulus;
        a = Wide(a) * a % modulus;
        e >>= 1;
    }
    return value;
}

struct Mod {
    U p, inverse;
    explicit Mod(U p) : p(p), inverse((Wide(1) << 64)/p) {}

    // floor(a/p) and a%p, using a reciprocal rounded down by < 1/2^64.
    std::pair<U,U> split(U a) const {
        U q = Wide(a)*inverse >> 64;
        U r = a - q*p;
        return {q + (r >= p), r >= p ? r - p : r};
    }
    U reduce(U a) const { return split(a).second; }
    U signed_residue(I a) const { return (a % I(p) + I(p)) % I(p); }
};

std::vector<U> prime_factors(U x) {
    std::vector<U> primes;
    for (U q = 2; q*q <= x; q += (q == 2 ? 1 : 2)) {
        if (x % q) continue;
        primes.push_back(q);
        do { x /= q; } while (x % q == 0);
    }
    if (x != 1) primes.push_back(x);
    return primes;
}

struct State {
    U x, tx, y, ty, v;
    I ysum = 0, tysum = 0, corr = 0;
};

std::pair<U,U> digits(U p, U k) {
    if (p < 5 || p >= (1ULL << 28) || k < 2 || k > p-3 || k % 2 ||
            prime_factors(p) != std::vector<U>{p})
        throw std::invalid_argument("expected prime 5<=p<2^28 and even 2<=k<=p-3");
    auto factors = prime_factors(p-1);
    U g = 2;
    for (;; ++g) {
        bool primitive = true;
        for (U q : factors) if (powmod(g, (p-1)/q, p) == 1) primitive = false;
        if (primitive) break;
    }
    Mod mod(p);
    U p2 = p*p, gx = powmod(g, p, p2);
    U gy = powmod(gx, k-1, p2), gy0 = gy%p, gy1 = gy/p;
    U gx1 = gx/p, gv = powmod(g, k-2, p), half = p/2;
    auto initialize = [&](U j) {
        U X = powmod(gx, j, p2), Y = powmod(gy, j, p2);
        return State{X%p, X/p, Y%p, Y/p, powmod(gv, j, p)};
    };
    auto visit = [&](State& a) {
        I tv = I(mod.reduce(a.tx*a.v));
        if (a.x <= half) {
            a.ysum += I(a.y);
            a.tysum += I(a.ty);
            a.corr += tv;
        } else {
            a.ysum -= I(a.y);
            a.tysum -= I(a.ty);
            a.corr -= tv + I(a.v);
        }
        auto [cx, x] = mod.split(g*a.x);
        auto [cy, y] = mod.split(gy0*a.y);
        a.tx = mod.reduce(g*a.tx + gx1*a.x + cx);
        a.ty = mod.reduce(gy0*a.ty + gy1*a.y + cy);
        a.v = mod.reduce(gv*a.v);
        a.x = x;
        a.y = y;
    };
    constexpr U lanes = 8;
    U blocks = half/lanes;
    std::array<State,lanes> group;
    for (U i = 0; i < lanes; ++i) group[i] = initialize(i*blocks);
    for (U j = 0; j < blocks; ++j)
        for (auto& a : group) visit(a);
    State tail = initialize(lanes*blocks);
    for (U j = lanes*blocks; j < half; ++j) visit(tail);
    for (auto& a : group) {
        tail.ysum += a.ysum;
        tail.tysum += a.tysum;
        tail.corr += a.corr;
    }
    if (tail.ysum % I(p)) throw std::invalid_argument("first-order half-sum is nonzero");
    U base = mod.signed_residue(tail.ysum/I(p) + tail.tysum);
    U corr = mod.signed_residue(tail.corr);
    U s = mod.reduce(base + p - mod.reduce((k-1)*corr));
    return {s, mod.reduce(s+corr)};
}

int main(int argc, char** argv) {
    if (argc == 3) {
        auto [s,t] = digits(std::stoull(argv[1]), std::stoull(argv[2]));
        std::cout << s << ' ' << t << '\n';
    } else if (argc == 1) {
        U p,k,c13,c16;
        while (std::cin >> p >> k >> c13 >> c16) {
            auto [s,t] = digits(p,k);
            std::cout << p << ' ' << k << ' ' << c13 << ' ' << c16 << ' '
                      << s << ' ' << t << '\n' << std::flush;
        }
        if (!std::cin.eof()) throw std::invalid_argument("invalid input row");
    } else throw std::invalid_argument("expected p k, or tabulated stdin");
}
