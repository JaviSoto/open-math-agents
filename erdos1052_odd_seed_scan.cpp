// c++ -std=c++17 -O3 -Wall -Wextra erdos1052_odd_seed_scan.cpp -o seed-scan
// seed-scan LIMIT: find excluded divisors of the odd two-exponent in the 3^5 case.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Word = std::uint64_t;

template <typename Product>
static Word powmod(Word x, Word e, Word m) {
    Word y = 1;
    for (; e; e /= 2) {
        if (e % 2) y = (Product(y) * x) % m;
        x = (Product(x) * x) % m;
    }
    return y;
}

static std::vector<int> sieve(int max) {
    std::vector<int> factor(max + 1);
    for (int p = 2; p <= max; ++p) {
        if (factor[p]) continue;
        factor[p] = p;
        for (long long n = 1LL * p * p; n <= max; n += p) {
            if (!factor[n]) factor[n] = p;
        }
    }
    return factor;
}

// Half the order of 2, provided it is odd and 2^d=-1.
static int half_order(int p, const std::vector<int>& factor) {
    int d = p - 1;
    while (d % 2 == 0) d /= 2;
    // The modulus p is at most 10^8, so the residue products fit in a word.
    if (powmod<Word>(2, d, p) != Word(p - 1)) return 0;
    for (int rest = d; rest > 1;) {
        const int r = factor[rest];
        while (rest % r == 0) rest /= r;
        while (d % r == 0 && powmod<Word>(2, d / r, p) == Word(p - 1)) d /= r;
    }
    return d;
}

struct Failure {
    int prime = 0;
    int first_source = 0;
    int second_source = 0;
    int threes = 0;
};

// Source 0 is 2^a+1, source 3 is 3^5+1, and any other source p means p+1.
static Failure closure(int d, const std::vector<int>& seeds, const std::vector<int>& factor) {
    std::map<int, int> source{{61, 3}};
    std::vector<int> pending{61};
    int threes = 1;
    for (int rest = d; rest % 3 == 0; rest /= 3) ++threes;
    for (int p : seeds) {
        if (p == 3) continue;
        auto first = source.emplace(p, 0);
        if (!first.second) return {p, first.first->second, 0, threes};
        pending.push_back(p);
        const Word square = Word(p) * p;
        if (powmod<__uint128_t>(2, d, square) == square - 1) return {p, 0, 0, threes};
    }
    for (std::size_t next = 0; next < pending.size(); ++next) {
        const int p = pending[next];
        for (int rest = p + 1; rest > 1;) {
            const int r = factor[rest];
            rest /= r;
            if (r == 2) continue;
            if (r == 3) {
                ++threes;
                continue;
            }
            auto first = source.emplace(r, p);
            if (!first.second) return {r, first.first->second, p, threes};
            pending.push_back(r);
        }
    }
    return {0, 0, 0, threes};
}

static bool allowed(int order) {
    for (int d = 11; d <= 257; d += 2) {
        if (d != 11 && d != 13 && order % d == 0) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: seed-scan LIMIT\n";
        return 2;
    }
    char* tail = nullptr;
    const long input = std::strtol(argv[1], &tail, 10);
    if (*tail || input < 67 || input > 100'000'000) {
        std::cerr << "LIMIT must be an integer in [67, 100000000]\n";
        return 2;
    }
    const int limit = int(input);
    const auto factor = sieve(limit + 1);
    std::map<int, std::vector<int>> classes;
    int primes = 0, odd_orders = 0;
    for (int p = 3; p <= limit; p += 2) {
        if (factor[p] != p) continue;
        ++primes;
        if (p % 8 != 1 && p % 8 != 3) continue;
        const int d = half_order(p, factor);
        if (!d) continue;
        ++odd_orders;
        if (allowed(d)) classes[d].push_back(p);
    }
    std::set<int> excluded;
    int square = 0, valuation = 0;
    for (const auto& row : classes) {
        const int order = row.first;
        std::vector<int> seeds = row.second;
        bool redundant = false;
        const auto merge = [&](int d) {
            if (d == order) return;
            redundant = redundant || excluded.count(d);
            auto found = classes.find(d);
            if (found != classes.end()) {
                seeds.insert(seeds.end(), found->second.begin(), found->second.end());
            }
        };
        for (int d = 1; 1LL * d * d <= order && !redundant; ++d) {
            if (order % d != 0) continue;
            merge(d);
            if (d != order / d) merge(order / d);
        }
        if (redundant) continue;
        const auto bad = closure(order, seeds, factor);
        if (!bad.prime && bad.threes <= 5) continue;
        excluded.insert(order);
        if (bad.prime) ++square; else ++valuation;
        std::cout << order << '\t' << bad.prime << '\t' << bad.first_source
                  << '\t' << bad.second_source << '\t' << bad.threes << '\t';
        for (const int p : seeds) std::cout << p << ',';
        std::cout << '\n';
    }
    std::cerr << "odd primes " << primes << "; odd half-orders " << odd_orders
              << "; compatible classes " << classes.size() << "; excluded " << excluded.size()
              << " (" << square << " repeated prime, " << valuation << " three-adic)\n";
}
