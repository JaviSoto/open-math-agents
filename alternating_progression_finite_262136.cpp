// Finite replay of Sun's alternating progression conjecture (A262136(ii)).
// c++ -O3 -std=c++17 -pthread -isystem /opt/homebrew/include -L/opt/homebrew/lib \
//   alternating_progression_finite_262136.cpp -lgmpxx -lgmp -o alt-progression
// ./alt-progression 64 --workers 12 --moment-prune
// The unpruned search is the default, matching alternating_progression_finite_262136.py.
#include <algorithm>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <future>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>
#include <gmpxx.h>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word modulus = (Word(1) << 61) - 1;

Word reduce_once(Word x) { return x >= modulus ? x - modulus : x; }
Word multiply(Word a, Word b) {
    const Wide x = Wide(a) * b;
    return reduce_once((Word(x) & modulus) + Word(x >> 61));
}
Word inverse_power(Word base, unsigned power) {
    Word result = 1;
    for (Word e = modulus - 1 - power; e; e >>= 1) {
        if (e & 1) result = multiply(result, base);
        base = multiply(base, base);
    }
    return result;
}

// Precompute reciprocal powers of the actual positive denominators for a
// whole exponent row. Only primes need exponentiation.
std::vector<std::uint32_t> small_factors(Word bound) {
    std::vector<std::uint32_t> factors(bound + 1);
    for (Word p = 2; p*p <= bound; ++p)
        if (!factors[p])
            for (Word n = p*p; n <= bound; n += p)
                if (!factors[n]) factors[n] = static_cast<std::uint32_t>(p);
    return factors;
}
std::vector<Word> reciprocal_powers(Word bound, unsigned power,
                                    const std::vector<std::uint32_t>& factors) {
    std::vector<Word> values(bound + 1);
    values[1] = 1;
    for (Word n = 2; n <= bound; ++n) {
        const auto p = factors[n];
        values[n] = p ? multiply(values[p], values[n/p]) : inverse_power(n, power);
    }
    return values;
}

// The signed prefix difference at (positive,negative) is the magnitude.
struct Block {
    unsigned positive, negative;
    unsigned first() const { return std::min(positive, negative) + 1; }
    unsigned last() const { return std::max(positive, negative); }
    Word value(const std::vector<Word>& prefix) const {
        return reduce_once(prefix[positive] + modulus - prefix[negative]);
    }
};
using Plan = std::vector<Block>;

Plan make_plan(unsigned height, unsigned first, Word d, bool prune) {
    Plan plan;
    auto append = [&](unsigned j, unsigned k) {
        plan.push_back(j % 2 ? Block{j-1, k} : Block{k, j-1});
    };
    if (!prune) {
        for (unsigned j = first; j <= height; ++j)
            for (unsigned k = j; k <= height; ++k) append(j, k);
        return plan;
    }
    const unsigned largest_half = (height-first+1)/2;
    for (unsigned half = 1; half <= largest_half; ++half) {
        if (half <= d && half+d > largest_half) continue;
        for (unsigned j = first; j+2*half-1 <= height; ++j) append(j, j+2*half-1);
    }
    for (unsigned center = first; center <= height; ++center) {
        if (center-first < d && center+d > height) continue;
        const unsigned radius = std::min(center-first, height-center);
        for (unsigned half = 0; half <= radius; ++half) append(center-half, center+half);
    }
    return plan;
}

mpq_class exact_value(Word step, Word offset, unsigned power, Block block) {
    mpq_class total(0);
    for (unsigned i = block.first(); i <= block.last(); ++i) {
        mpz_class den(std::to_string(step*i-offset));
        mpz_pow_ui(den.get_mpz_t(), den.get_mpz_t(), power);
        total += mpq_class((i-block.first()) % 2 ? -1 : 1, den);
    }
    return total;
}

struct Hit { Word step, offset; unsigned power; Block first, second; };
void add(Word& total, Word extra) {
    if (extra > std::numeric_limits<Word>::max() - total)
        throw std::overflow_error("Search count exceeds 64 bits");
    total += extra;
}
struct Counts {
    Word parameters = 0, blocks = 0, collisions = 0;
    std::vector<Hit> hits;
    void merge(const Counts& other) {
        add(parameters, other.parameters);
        add(blocks, other.blocks);
        add(collisions, other.collisions);
        hits.insert(hits.end(), other.hits.begin(), other.hits.end());
    }
};

// Only one copy of each key is needed. On a duplicate, scan the earlier
// blocks of this offset for *all* occurrences, and use GMP for every pair.
class OffsetSearch {
    static constexpr Word empty = std::numeric_limits<Word>::max();
    std::vector<Word> prefix, keys;
public:
    explicit OffsetSearch(unsigned height) : prefix(height + 1) {}
    void check(Word step, Word offset, unsigned power, unsigned first, unsigned height,
               const Plan& plan, const std::vector<Word>& values, Counts& counts) {
        add(counts.parameters, 1);
        add(counts.blocks, plan.size());
        if (plan.empty()) return;
        prefix[first-1] = 0;
        for (unsigned i = first; i <= height; ++i) {
            const Word v = values[step*i-offset];
            prefix[i] = reduce_once(prefix[i-1] + (i % 2 ? modulus-v : v));
        }
        size_t capacity = 1;
        while (capacity/2 < plan.size()) capacity *= 2;
        keys.assign(capacity, empty);
        const size_t mask = capacity-1;
        for (size_t i = 0; i < plan.size(); ++i) {
            const Word v = plan[i].value(prefix);
            size_t slot = (v ^ (v >> 31)) & mask;
            while (keys[slot] != empty && keys[slot] != v) slot = (slot+1) & mask;
            if (keys[slot] == empty) {
                keys[slot] = v;
                continue;
            }
            const auto current = exact_value(step, offset, power, plan[i]);
            for (size_t j = 0; j < i; ++j) if (plan[j].value(prefix) == v) {
                add(counts.collisions, 1);
                if (exact_value(step, offset, power, plan[j]) == current)
                    counts.hits.push_back({step, offset, power, plan[j], plan[i]});
            }
        }
    }
};

void check_power(unsigned height, unsigned power, bool moments,
                 const std::vector<std::uint32_t>& factors, Counts& counts) {
    const unsigned first = power > 1 ? power+1 : 1;
    if (first >= height) return;
    const unsigned gap = height-first;
    const Word last_step = Word(power)*gap;
    const auto values = reciprocal_powers(last_step*height, power, factors);
    OffsetSearch search(height);
    for (Word step = 1; step <= last_step; ++step) {
        const Word d = step/std::gcd(step, Word(power));
        if ((step == 1 && power == 1) || d > gap) continue;
        const bool prune = moments && step > 1;
        const auto plan = make_plan(height, first, d, prune);
        const auto no_unit = first == 1 ? make_plan(height, 2, d, prune) : Plan{};
        for (Word offset = 0; offset < step; ++offset) {
            if (std::gcd(step, offset) != 1) continue;
            const bool unit = step*first-offset == 1;
            search.check(step, offset, power, first+unit, height, unit ? no_unit : plan,
                         values, counts);
        }
    }
}

void self_check() {
    const auto factors = small_factors(32);
    const auto values = reciprocal_powers(7, 1, factors);
    OffsetSearch search(7);
    Counts c;
    search.check(1, 0, 1, 2, 7, make_plan(7, 2, 1, false), values, c);
    bool found = false;
    for (const auto& hit : c.hits)
        if (hit.first.first()==2 && hit.first.last()==3 &&
            hit.second.first()==6 && hit.second.last()==6) found = true;
    if (!found) throw std::logic_error("Failed to recover 1/2 - 1/3 = 1/6");
    Counts repeated;
    search.check(1, 0, 1, 2, 7, {{3,1},{6,5},{3,1}}, values, repeated);
    if (repeated.collisions != 3 || repeated.hits.size() != 3)
        throw std::logic_error("A repeated key must account for every pair");
}

unsigned number(std::string_view s) {
    unsigned n = 0;
    const auto parsed = std::from_chars(s.data(), s.data()+s.size(), n);
    if (parsed.ec != std::errc{} || parsed.ptr != s.data()+s.size())
        throw std::invalid_argument("Expected an unsigned integer");
    return n;
}
std::string grouped(Word number) {
    auto s = std::to_string(number);
    for (size_t p = s.size(); p > 3; p -= 3) s.insert(p-3, ",");
    return s;
}
int main(int argc, char** argv) {
    try {
        if (argc < 2) throw std::invalid_argument("Expected HEIGHT [--workers W] [--moment-prune]");
        const auto height = number(argv[1]);
        unsigned workers = 1;
        bool moments = false;
        for (int i = 2; i < argc; ++i) {
            const std::string_view option(argv[i]);
            if (option == "--moment-prune") moments = true;
            else if (option == "--workers" && i+1 < argc) workers = number(argv[++i]);
            else throw std::invalid_argument("Unknown or incomplete option");
        }
        if (height < 2 || Wide(height)*height*height >= modulus || !workers)
            throw std::invalid_argument("Use height >= 2 with height^3 < 2^61-1 and workers >= 1");
        self_check();
        const Word bound = height * std::max<Word>(height-1, Word((height-1)/2)*(height/2));
        const auto factors = small_factors(bound);
        std::atomic<unsigned> next{1};
        std::vector<std::future<Counts>> jobs;
        for (unsigned w = 0; w < std::min(workers, height-1); ++w) {
            jobs.push_back(std::async(std::launch::async, [&] {
                Counts counts;
                for (unsigned power; (power=next.fetch_add(1)) < height;)
                    check_power(height, power, moments, factors, counts);
                return counts;
            }));
        }
        Counts counts;
        for (auto& job : jobs) counts.merge(job.get());
        // Parameter rows run in parallel; restore Python's reporting order.
        std::stable_sort(counts.hits.begin(), counts.hits.end(), [](const Hit& a, const Hit& b) {
            return std::tie(a.power,a.step,a.offset) < std::tie(b.power,b.step,b.offset);
        });
        std::cout << "N=" << height << " parameters=" << grouped(counts.parameters)
                  << " blocks=" << grouped(counts.blocks) << " equal residues="
                  << grouped(counts.collisions) << " equal sums=" << grouped(counts.hits.size()) << '\n';
        for (const auto& h : counts.hits)
            std::cout << '(' << h.step << ", " << h.offset << ", " << h.power << ", ("
                      << h.first.first() << ", " << h.first.last() << "), ("
                      << h.second.first() << ", " << h.second.last() << "))\n";
        return counts.hits.empty() ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
