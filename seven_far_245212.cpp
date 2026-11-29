// Exhaust the count-limited far side of a rank-three exponent-of-seven row.
// c++ -O3 -std=c++17 -isystem /opt/homebrew/include -L/opt/homebrew/lib \
//   seven_far_245212.cpp -lgmpxx -lgmp -o seven-far
// seven-far EXPONENT FIRST_PRIME_BOUND LAST_PRIME_BOUND [WORKERS]
// seven-far --high EXPONENT [WORKERS]
// seven-far --near EXPONENT [WORKERS], reading the verified bounds from stdin
// seven-far --thirteen-high FIRST_EXPONENT LAST_EXPONENT [WORKERS]
// seven-far --thirteen-high-squeezed FIRST_EXPONENT LAST_EXPONENT [WORKERS]
// seven-far --thirteen-near EXPONENT [WORKERS], as for --near
// seven-far --thirteen-near-corner EXPONENT [WORKERS], with two extra bounds per row
// seven-far --fixed-count ORDER LEAST ANCHOR_EXPONENT LENGTH_PRODUCT [WORKERS]
// seven-far --order-thirteen-high FIRST_EXPONENT LAST_EXPONENT [WORKERS]
// seven-far --order-thirteen-near EXPONENT [WORKERS], reading bounds including corners
// seven-far --least-thirteen-high ORDER FIRST_EXPONENT LAST_EXPONENT [WORKERS]
// seven-far --least-thirteen-near ORDER EXPONENT [WORKERS], reading bounds including corners
// seven-far --dyadic-high ORDER LEAST FIRST_EXPONENT LAST_EXPONENT [WORKERS]
// seven-far --dyadic-near ORDER LEAST EXPONENT COUNT_FLOOR [WORKERS], reading bounds including corners
// seven-far --dyadic-near-range ORDER LEAST EXPONENT COUNT_FLOOR FIRST_MIDDLE LAST_MIDDLE [WORKERS]
//   Reads the same verified rows, only for primes in that inclusive subinterval.
//   Products below COUNT_FLOOR remain separate --fixed-count jobs.
#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <utility>
#include <vector>
#include <gmpxx.h>

using Integer = mpz_class;

struct Moments {
    Integer weighted;
    Integer divisor_sum;
    Integer divisor_mass;
};

Moments power_moments(const Integer& prime, unsigned exponent) {
    Integer power;
    mpz_pow_ui(power.get_mpz_t(), prime.get_mpz_t(), exponent);
    const Integer divisor_sum = (prime * power - 1) / (prime - 1);
    const Integer divisor_mass = (exponent + 1) * power;
    return {(prime * divisor_mass - divisor_sum) / (prime - 1), divisor_sum, divisor_mass};
}

std::vector<unsigned> primes_between(unsigned first, unsigned last) {
    const std::size_t end = last;
    std::vector<bool> composite(end + 1);
    for (std::size_t prime = 2; prime <= end / prime; ++prime) {
        if (!composite[prime]) {
            for (std::size_t multiple = prime * prime; multiple <= end; multiple += prime)
                composite[multiple] = true;
        }
    }
    std::vector<unsigned> primes;
    for (std::size_t value = first; value <= end; ++value) {
        if (!composite[value]) primes.push_back(value);
    }
    return primes;
}

struct PrimeRange { unsigned first, last; };

// A narrow shard need not sieve the entire prefix below its first prime.
std::vector<unsigned> primes_in_shard(PrimeRange range) {
    unsigned root = 0;
    while (std::uint64_t(root + 1)*(root + 1) <= range.last) ++root;
    std::vector<bool> composite(std::size_t(range.last) - range.first + 1);
    for (std::uint64_t p : primes_between(2, root)) {
        const auto start = std::max(p*p, (range.first+p-1)/p*p);
        for (auto i = start; i <= range.last; i += p) composite[i-range.first] = true;
    }
    std::vector<unsigned> primes;
    for (std::size_t i = 0; i < composite.size(); ++i)
        if (!composite[i]) primes.push_back(range.first+i);
    return primes;
}

unsigned range_number(std::string_view word) {
    unsigned value;
    const auto end = word.data()+word.size();
    const auto parsed = std::from_chars(word.data(), end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end)
        throw std::invalid_argument("Expected unsigned decimal arguments for --dyadic-near-range");
    return value;
}

struct Result {
    std::uint64_t exponent_pairs = 0;
    std::uint64_t divisor_candidates = 0;
    std::uint64_t hits = 0;
};

bool exact_balance(const Integer& weighted, const Integer& divisor_sum, const Integer& full_mass,
                   const Integer& last, unsigned exponent) {
    const Moments last_power = power_moments(last, exponent);
    return weighted * last_power.weighted + divisor_sum * last_power.divisor_sum ==
           full_mass * last_power.divisor_mass;
}

struct ResidueMoments {
    unsigned base;
    unsigned weighted;
    unsigned divisor_sum;
    unsigned divisor_mass;
};

std::vector<ResidueMoments> unit_moments(unsigned exponent, unsigned modulus) {
    std::vector<ResidueMoments> rows;
    for (unsigned base = 1; base < modulus; ++base) {
        if (std::gcd(base, modulus) != 1) continue;
        unsigned power = 1;
        unsigned weight = 1;
        unsigned sigma = 1;
        for (unsigned j = 1; j <= exponent; ++j) {
            power = power * base % modulus;
            weight = (weight + ((j + 1) % modulus) * power) % modulus;
            sigma = (sigma + power) % modulus;
        }
        rows.push_back({base, weight, sigma, ((exponent + 1) % modulus) * power % modulus});
    }
    return rows;
}

struct ResidueFilter {
    unsigned modulus;
    std::bitset<81> allowed;
};

constexpr unsigned digit_modulus = 32;
constexpr unsigned digit_period = 2 * digit_modulus;

template<unsigned Mod, unsigned Period>
const auto& terminal_residues() {
    static const auto table = [] {
        std::array<std::array<ResidueMoments, Period>, Mod> result{};
        for (unsigned base = 1; base < Mod; ++base) {
            if (std::gcd(base, Mod) != 1) continue;
            unsigned power = 1, weight = 1, sigma = 1;
            for (unsigned e = 0; e < Period; ++e) {
                result[base][e] = {base, weight, sigma, (e + 1) * power % Mod};
                power = power * base % Mod;
                weight = (weight + (e + 2) * power) % Mod;
                sigma = (sigma + power) % Mod;
            }
            // The recurrence must see the same state and index after Period steps.
            if (power != 1 || weight != 1 || sigma != 1 || Period % Mod != 0)
                throw std::logic_error("The terminal residue period did not close");
        }
        return result;
    }();
    return table;
}

// Bit c is set when some unit last base can satisfy the balance equation
// modulo Mod. Tile these bits into 64-exponent words for direct intersection.
template<unsigned Mod, unsigned Period>
auto terminal_masks(const Integer& weight, const Integer& sigma, const Integer& mass) {
    using Mask = std::uint64_t;
    static_assert(Period <= 64);
    constexpr unsigned chunks = Period / std::gcd(Period, 64u);
    std::array<std::array<std::array<Mask, chunks>, Period>, Mod> masks{};
    const auto& rows = terminal_residues<Mod,Period>();
    const auto A = mpz_fdiv_ui(weight.get_mpz_t(), Mod);
    const auto S = mpz_fdiv_ui(sigma.get_mpz_t(), Mod);
    const auto H = mpz_fdiv_ui(mass.get_mpz_t(), Mod);
    for (unsigned p = 0; p < Mod; ++p) {
        for (unsigned b = 0; b < Period; ++b) {
            if (!rows[p][0].base) { masks[p][b].fill(~Mask(0)); continue; }
            const auto& r = rows[p][b];
            Mask allowed = 0;
            for (unsigned c = 0; c < Period; ++c) {
                for (const auto& q : rows) {
                    const auto& z = q[c];
                    if (z.base && (A*r.weighted*z.weighted + S*r.divisor_sum*z.divisor_sum) % Mod ==
                        H*r.divisor_mass*z.divisor_mass % Mod) {
                        allowed |= Mask(1) << c;
                        break;
                    }
                }
            }
            for (unsigned j = 0; j < chunks; ++j) {
                if constexpr (Period == 64) masks[p][b][j] = allowed;
                else for (unsigned i = 0; i < 64; ++i)
                    masks[p][b][j] |= ((allowed >> ((64*j+i)%Period)) & 1) << i;
            }
        }
    }
    return masks;
}

// Each word covers 64 consecutive c. Their periods in words are 1,3,5,21.
struct ExponentMask {
    std::uint64_t dyadic;
    const std::uint64_t *three, *five, *seven;
    std::uint64_t word(std::uint64_t i) const {
        return dyadic & three[i%3] & five[i%5] & seven[i%21];
    }
    bool permits(unsigned c) const { return (word(c/64) >> (c%64)) & 1; }
    std::uint64_t next(std::uint64_t start, std::uint64_t end) const {
        if (!dyadic || !three[0] || !five[0] || !seven[0]) return end+1;
        auto i = start/64;
        // The combined words repeat every lcm(3,5,21)=105; include the
        // last copy of the initial word in case the first one was partial.
        const auto last = std::min(end/64, i+105);
        auto bits = word(i) & (~std::uint64_t(0) << (start%64));
        while (!bits && i < last) bits = word(++i);
        return bits ? 64*i + __builtin_ctzll(bits) : end+1;
    }
};

bool residue_filters(const Moments& prefix, unsigned b, unsigned c,
                     std::vector<ResidueFilter>& forward, std::vector<ResidueFilter>& reverse) {
    // Prime divisors of every modulus are at most seven. The caller uses this
    // only when both moving primes exceed seven, so both residues are units.
    constexpr unsigned moduli[] = {2,3,4,5,7,8,9,16,25,27,32,49,64,81};
    for (const unsigned modulus : moduli) {
        const auto A = mpz_fdiv_ui(prefix.weighted.get_mpz_t(), modulus);
        const auto S = mpz_fdiv_ui(prefix.divisor_sum.get_mpz_t(), modulus);
        const auto H = 2 * mpz_fdiv_ui(prefix.divisor_mass.get_mpz_t(), modulus);
        const auto left = unit_moments(b, modulus);
        const auto right = unit_moments(c, modulus);
        ResidueFilter left_filter{modulus, {}}, right_filter{modulus, {}};
        for (const auto& p : left) {
            for (const auto& q : right) {
                if ((A*p.weighted*q.weighted + S*p.divisor_sum*q.divisor_sum) % modulus ==
                    H*p.divisor_mass*q.divisor_mass % modulus) {
                    left_filter.allowed.set(p.base);
                    right_filter.allowed.set(q.base);
                }
            }
        }
        if (left_filter.allowed.none()) return false;
        if (left_filter.allowed.count() < left.size()) forward.push_back(left_filter);
        if (right_filter.allowed.count() < right.size()) reverse.push_back(right_filter);
    }
    return true;
}

void check_exact_digit(const Moments& prefix, unsigned middle, unsigned b, unsigned c,
                       const Integer& numerator, const Integer& denominator,
                       Result& result, std::mutex& output) {
    ++result.exponent_pairs;
    if (denominator <= 0) return;
    Integer last;
    mpz_cdiv_q(last.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    if (last <= middle || !mpz_odd_p(last.get_mpz_t())) return;
    const Integer sum = prefix.weighted + prefix.divisor_sum;
    if (!mpz_divisible_p(sum.get_mpz_t(), last.get_mpz_t())) return;
    ++result.divisor_candidates;
    if (!exact_balance(prefix.weighted, prefix.divisor_sum, 2 * prefix.divisor_mass, last, c)) return;
    ++result.hits;
    std::lock_guard<std::mutex> lock(output);
    std::cout << "equality: " << middle << '^' << b << ' ' << last << '^' << c << '\n';
}

Result check_prime(const Moments& prefix, unsigned middle, unsigned minimum_count,
                   unsigned maximum_count, std::mutex& output) {
    Result result;
    for (unsigned first_length = 2; first_length <= maximum_count / 2; ++first_length) {
        const unsigned from = std::max(2u, minimum_count / first_length + (minimum_count % first_length != 0));
        const unsigned through = maximum_count / first_length;
        if (from > through) continue;

        const Moments middle_power = power_moments(middle, first_length - 1);
        const Moments cofactor{prefix.weighted * middle_power.weighted,
                              prefix.divisor_sum * middle_power.divisor_sum,
                              prefix.divisor_mass * middle_power.divisor_mass};
        const Integer gap = 2 * cofactor.divisor_mass - cofactor.weighted;
        Integer top = cofactor.weighted * (from - 1) + cofactor.divisor_sum;
        Integer bottom = gap * from - cofactor.divisor_sum;
        for (unsigned last_length = from; last_length <= through; ++last_length) {
            check_exact_digit(cofactor, middle, first_length - 1, last_length - 1, top, bottom,
                              result, output);
            top += cofactor.weighted;
            bottom += gap;
        }
    }
    return result;
}

// An upper bound for 1 + floor(log_base(target)); no large powers needed.
unsigned exponent_upper(const Integer& base, const Integer& target) {
    const auto bits = mpz_sizeinbase(target.get_mpz_t(), 2);
    const auto base_bits = mpz_sizeinbase(base.get_mpz_t(), 2);
    const auto upper = (bits - 1) / (base_bits - 1) + 1;
    if (upper >= std::numeric_limits<unsigned>::max())
        throw std::overflow_error("Integer logarithm out of range");
    return static_cast<unsigned>(upper);
}

struct HighResult {
    std::uint64_t first_exponents = 0;
    std::uint64_t exponent_tests = 0;
    std::uint64_t base_tests = 0;
    std::uint64_t divisor_candidates = 0;
    std::uint64_t hits = 0;
};

// The two moments after multiplying by p^b, scaled by (p-1)^2. Each is
// linear in p^b; its small leading part determines most digit comparisons.
struct ScaledMoments {
    const Integer& power;
    Integer weight_lead;
    Integer sigma_lead;
    Integer gap_lead;
    Integer weight_tail;
    Integer sigma_tail;
};

struct LeadingDigit {
    using Wide = __uint128_t;
    Wide weight = 0;
    Wide sigma = 0;
    Wide gap = 0;
    bool interval = false;

    unsigned candidate(unsigned exponent) const {
        const Wide length = Wide(exponent) + 1;
        if (gap == 0 || (!interval && exponent >= 4096) || gap * length <= sigma) return 0;
        const auto top = weight * exponent + sigma;
        const auto bottom = gap * length - sigma;
        const auto floor = top / bottom;
        // An integer on the leading boundary requires exact tail arithmetic.
        if (floor >= std::numeric_limits<unsigned>::max()) return 0;
        if (interval) {
            // Each scaled coefficient was rounded down by less than one.
            // Compare the outer rational endpoints, not the approximate digit.
            if (bottom <= 1 || floor * (bottom + length) >= top ||
                (floor + 1) * (bottom - 1) <= top + length)
                return 0;
        } else if (top - floor * bottom == 0) {
            return 0;
        }
        return static_cast<unsigned>(floor + 1);
    }
};

LeadingDigit interval_digit(const Integer& weight, const Integer& sigma, const Integer& gap) {
    static_assert(std::numeric_limits<unsigned long>::digits >= 60);
    const auto bits = std::max({mpz_sizeinbase(weight.get_mpz_t(), 2),
        mpz_sizeinbase(sigma.get_mpz_t(), 2), mpz_sizeinbase(gap.get_mpz_t(), 2)});
    const auto shift = bits > 60 ? bits - 60 : 0;
    Integer leading;
    const auto extract = [&](const Integer& n) {
        mpz_tdiv_q_2exp(leading.get_mpz_t(), n.get_mpz_t(), shift);
        return leading.get_ui();
    };
    return {extract(weight), extract(sigma), extract(gap), true};
}

LeadingDigit twice_scaled_digit(unsigned anchor_exp, unsigned p, unsigned b, const Integer& power) {
    if (anchor_exp < 64 || anchor_exp >= 1340 || p >= 65536 || b >= 4096 ||
        mpz_sizeinbase(power.get_mpz_t(), 2) < 128) return {};
    // Scale by 144*(p-1)^2. These are the coefficients of 13^a*p^b.
    // For b,c<4096 and a < 1340 they keep both digit operands below 2^92.
    // For q <= 2^32-1 all three tail coefficients in either comparison
    // are below 2^110; both powers are >= 2^127. Thus the tails cannot
    // change the sign of a nonzero integral leading coefficient.
    using Wide = LeadingDigit::Wide;
    const auto u = Wide(p - 1);
    const auto B = Wide(b + 1);
    const auto weight = Wide(1277965) * (12 * (anchor_exp + 1) - 1) * p * (B * u - 1);
    const auto sigma = Wide(1277796) * p * u;
    const auto mass = Wide(15335424) * (anchor_exp + 1) * B * u * u;
    return {weight, sigma, mass > weight ? mass - weight : 0};
}

int scaled_sign(const Integer& lead, const Integer& tail, const Integer& power) {
    const int direction = sgn(lead);
    if (direction == 0) return sgn(tail);
    if (direction == sgn(tail) || abs(tail) < power) return direction;
    return sgn(Integer(lead * power + tail));
}

Integer ceiling_digit(const Integer& weight, const Integer& sigma, const Integer& gap,
                      const ScaledMoments& scaled, bool use_lead, unsigned c) {
    Integer q;
    if (use_lead) {
        const Integer lead = scaled.gap_lead * (c + 1) - scaled.sigma_lead;
        if (lead > 0) {
            const Integer top = scaled.weight_lead * c + scaled.sigma_lead;
            const Integer bottom_tail = -scaled.weight_tail * (c + 1) - scaled.sigma_tail;
            const Integer top_tail = scaled.weight_tail * c + scaled.sigma_tail;
            mpz_cdiv_q(q.get_mpz_t(), top.get_mpz_t(), lead.get_mpz_t());
            const Integer down = q - 1;
            if (scaled_sign(top - down * lead, top_tail - down * bottom_tail, scaled.power) > 0 &&
                scaled_sign(q * lead - top, q * bottom_tail - top_tail, scaled.power) >= 0)
                return q;
        }
    }
    const Integer top = weight * c + sigma;
    const Integer bottom = gap * (c + 1) - sigma;
    mpz_cdiv_q(q.get_mpz_t(), top.get_mpz_t(), bottom.get_mpz_t());
    return q;
}

void check_terminal(const Moments& prefix, unsigned middle, unsigned b, unsigned min_c,
                    unsigned max_c, unsigned terminal_corner, const ExponentMask& length_mask,
                    const ScaledMoments& scaled,
                    const LeadingDigit& compact, HighResult& result,
                    std::mutex& output) {
    const Integer& weight = prefix.weighted;
    const Integer& sigma = prefix.divisor_sum;
    const Integer mass = 2 * prefix.divisor_mass;
    const Integer gap = mass - weight;
    if (gap <= 0) return;
    const Integer sum = weight + sigma;
    const Integer base_floor = std::max(Integer(middle + 1), Integer(weight / (2 * gap)));
    unsigned last_exp = std::min(max_c, exponent_upper(base_floor, sum));
    const Integer first_exp = std::max(Integer(min_c), Integer(sigma / gap));
    if (first_exp > last_exp) return;
    const auto digit = compact.gap != 0 ? compact : interval_digit(weight, sigma, gap);
    const auto& residues = terminal_residues<digit_modulus,digit_period>();
    const auto residue_a = weight.get_ui() % digit_modulus;
    const auto residue_s = sigma.get_ui() % digit_modulus;
    const auto residue_h = mass.get_ui() % digit_modulus;
    const auto residue_possible = [&](const Integer& q, unsigned c) {
        const auto base = q.get_ui() % digit_modulus;
        if (base % 2 == 0) return false;
        const auto& r = residues[base][c % digit_period];
        return (residue_a * r.weighted + residue_s * r.divisor_sum) % digit_modulus ==
            (residue_h * r.divisor_mass) % digit_modulus;
    };

    // Direct division won on the near-pole sample (powers up to 12,000
    // bits). Strip the large power only when the operands are bigger.
    const bool use_lead = mpz_sizeinbase(scaled.power.get_mpz_t(), 2) > 16384;
    const Integer sum_lead = scaled.weight_lead + scaled.sigma_lead;
    const Integer sum_tail = scaled.weight_tail + scaled.sigma_tail;
    const auto divides = [&](const Integer& q) {
        if (!mpz_odd_p(q.get_mpz_t())) return false;
        if (q.fits_ulong_p()) {
            const auto n = q.get_ui();
            if (n > 13 && (n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0))
                return false;
        }
        if (use_lead) {
            const Integer p(middle);
            Integer power;
            mpz_powm_ui(power.get_mpz_t(), p.get_mpz_t(), b, q.get_mpz_t());
            const Integer scaled_sum = (sum_lead % q) * power + sum_tail % q;
            if (!mpz_divisible_p(scaled_sum.get_mpz_t(), q.get_mpz_t())) return false;
        }
        return mpz_divisible_p(sum.get_mpz_t(), q.get_mpz_t()) != 0;
    };
    const auto terminal = [&](const Integer& q, unsigned c) {
        ++result.divisor_candidates;
        if (exact_balance(weight, sigma, mass, q, c)) {
            ++result.hits;
            std::lock_guard<std::mutex> lock(output);
            std::cout << "equality: " << middle << '^' << b << ' ' << q << '^' << c << '\n';
        }
    };
    const auto candidate = [&](unsigned c) -> Integer {
        if (const auto fast = digit.candidate(c)) {
#ifdef LTS_VERIFY_COMPRESSED_DIGITS
            if (ceiling_digit(weight, sigma, gap, scaled, false, c) != fast)
                throw std::logic_error("Compressed digit disagrees with exact division");
#endif
            return Integer(fast);
        }
        return ceiling_digit(weight, sigma, gap, scaled, use_lead, c);
    };
    if (terminal_corner && last_exp >= terminal_corner) {
        // The leading denominator vanishes at at most one length. That row
        // does not satisfy the finite last-prime bound and must be kept.
        if (scaled.gap_lead > 0 &&
            mpz_divisible_p(scaled.sigma_lead.get_mpz_t(), scaled.gap_lead.get_mpz_t())) {
            const Integer exponent = scaled.sigma_lead / scaled.gap_lead - 1;
            if (exponent >= first_exp && exponent >= terminal_corner && exponent <= last_exp) {
                const auto c = static_cast<unsigned>(exponent.get_ui());
                const Integer q = candidate(c);
                ++result.exponent_tests;
                if (q >= base_floor && residue_possible(q, c) && divides(q)) terminal(q, c);
            }
        }
        last_exp = terminal_corner - 1;
    }
    for (std::uint64_t block = 1; block <= last_exp; block *= 2) {
        const auto hi = static_cast<unsigned>(std::min(2 * block - 1, std::uint64_t(last_exp)));
        const auto earliest = length_mask.next(std::max(block, std::uint64_t(first_exp.get_ui())),hi);
        if (earliest > hi) continue;
        const auto lo = static_cast<unsigned>(earliest);
        const Integer a = candidate(lo);
        const Integer z = candidate(hi);
        const Integer least_q = std::max(base_floor, std::min(a, z));
        const Integer last_q = std::max(a, z);
        if (last_q < least_q) continue;
        if (last_q - least_q <= hi - lo) {
            // The leading digit candidate is a rounded linear fraction,
            // so the endpoints bound every candidate inside this block.
            for (Integer q = least_q; q <= last_q; ++q) {
                ++result.base_tests;
                if (!divides(q)) continue;
                const Integer numerator = q * ((q - 1) * sigma - weight);
                const Integer denominator = (q - 1) * (mass * (q - 1) - q * weight);
                // ReverseDigit245212.recover excludes a zero denominator.
                if (denominator == 0) continue;
                Integer length;
                mpz_fdiv_q(length.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
                if (length >= lo + 1 && length <= hi + 1) {
                    const auto c = static_cast<unsigned>(length.get_ui()) - 1;
                    if (length_mask.permits(c) && residue_possible(q, c)) terminal(q, c);
                }
            }
        } else {
            for (std::uint64_t index = lo; index <= hi; index = length_mask.next(index+1,hi)) {
                const auto c = static_cast<unsigned>(index);
                ++result.exponent_tests;
                const Integer q = candidate(c);
                if (q >= base_floor && residue_possible(q, c) && divides(q)) terminal(q, c);
            }
        }
    }
}

Moments fixed_prefix(unsigned order, unsigned least, unsigned exponent) {
    const Moments two = power_moments(2, order);
    const Moments first = power_moments(least, exponent);
    return {two.weighted * first.weighted, two.divisor_sum * first.divisor_sum,
            two.divisor_mass * first.divisor_mass};
}

struct Window {
    unsigned prime;
    unsigned max_b;
    unsigned max_c;
    std::uint64_t min_count;
    std::uint64_t max_count;
    unsigned corner_b = std::numeric_limits<unsigned>::max();
    unsigned corner_c = std::numeric_limits<unsigned>::max();
    unsigned discrete_first = 0;
    unsigned discrete_last = 0;
};

unsigned power_log(unsigned prime, const Integer& value) {
    const Integer base(prime);
    unsigned low = 0;
    unsigned high = exponent_upper(base, value);
    while (high - low > 1) {
        const unsigned mid = low + (high - low) / 2;
        Integer power;
        mpz_ui_pow_ui(power.get_mpz_t(), prime, mid);
        if (power <= value) low = mid;
        else high = mid;
    }
    return low;
}

void set_discrete_corner(const Moments& prefix, unsigned order, unsigned exponent, Window& window) {
    const unsigned p = window.prime;
    if (p <= std::max(order, exponent) || window.max_b < 32) return;
    const Integer& A = prefix.weighted;
    const Integer& S = prefix.divisor_sum;
    const Integer B = window.max_b;
    auto c_bound = window.max_c;
    if (c_bound == std::numeric_limits<unsigned>::max()) {
        const auto next = std::uint64_t(window.max_b) + power_log(p, 2 * (A*(B+1)+S)) + 2;
        if (next >= std::numeric_limits<unsigned>::max()) return;
        c_bound = static_cast<unsigned>(next);
    }
    if (c_bound < 32) return;
    const Integer C = c_bound;
    const Integer P = p;
    unsigned first_threshold = 0;
    if (window.max_b >= p || c_bound >= p) {
        // RankThreeLargeLastPrime245212.above: for b >= K,
        // W(p^b)/((b+1)p^b) >= 1 + K/((K+1)p). The strict inequality
        // from the last prime then gives q > L, larger than both lengths.
        const Integer L = std::max(B,C) + 1;
        const Integer H = 2 * prefix.divisor_mass;
        const Integer rhs_weight = (2*L+1)*A;
        const Integer deficit = (2*L*H-rhs_weight)*P;
        // Solve deficit*(K+1) <= rhs_weight*K for the least nonnegative K.
        Integer K = 0;
        if (deficit > 0) {
            if (rhs_weight <= deficit) return;
            const Integer slope = rhs_weight - deficit;
            mpz_cdiv_q(K.get_mpz_t(), deficit.get_mpz_t(), slope.get_mpz_t());
            if (K > B) return;
        }
        if (2*L*H*(K+1)*P > (2*L+1)*A*((K+1)*P+K)) return;
        first_threshold = static_cast<unsigned>(K.get_ui());
    }
    window.max_c = c_bound;
    // RankThreeDiscreteDefect245212.corner_above_lengths. The affine
    // exceptional row is still tested by both terminal scan paths.
    const Integer Q = 2*(P*P*C*A*(B+1)+(P+1)*(S*P+C*A))+2;
    const Integer R = 4*(A+S+1)*(B+C+2)*(Q+1)*(Q+1)*(Q+1);
    const auto corner = 1+std::max(power_log(p, 2*(S*P+(C+1)*A)), power_log(p, R));
    window.discrete_first = std::max(first_threshold, corner);
    window.discrete_last = corner;
    if (B+1 < P && C+1 < P && P > Integer(std::max(order,exponent))+1) {
        // Modulo p the affine pole is impossible when p divides neither
        // length nor the fixed mass. The last-log bound also clips b.
        const auto short_end = corner-1;
        const auto first_end = (std::uint64_t(power_log(p,Q))+1)*short_end
            + power_log(p, 2*(A*(short_end+1)+S))+2;
        window.max_b = static_cast<unsigned>(std::min<std::uint64_t>(window.max_b,first_end));
    }
}

// The corner bound leaves a short last-exponent row for a large b. Once
// p^b dominates both digit tails, work with the leading coefficients only.
bool scan_short_tail(const Moments& prefix, const Window& window, unsigned b, unsigned min_c,
                     unsigned max_c, const ExponentMask& mask, const Integer& p1,
                     const Integer& weight_factor, const Integer& negative_sigma_tail,
                     const Integer& mass_factor, HighResult& result, std::mutex& output) {
    const unsigned edge = window.discrete_last;
    if (edge == 0 || b < window.discrete_first) return false;
    const unsigned p = window.prime;
    const auto base_log = std::numeric_limits<unsigned>::digits - 1 - __builtin_clz(p);
    const auto power_bits = base_log*std::uint64_t(b);
    if (power_bits < 4096) return false;
    const unsigned ceiling = std::min(max_c, edge-1);
    const Integer weight_lead = weight_factor * ((b+1)*p1-1);
    const Integer sigma_lead = negative_sigma_tail * p;
    const Integer gap_lead = mass_factor * (b+1) - weight_lead;
    Integer first, remainder;
    if (gap_lead > 0) {
        mpz_fdiv_qr(first.get_mpz_t(), remainder.get_mpz_t(), sigma_lead.get_mpz_t(), gap_lead.get_mpz_t());
        // The possible exception outside the short row needs full division.
        if (remainder == 0 && first > min_c && first <= Integer(max_c)+1 &&
            negative_sigma_tail > first*prefix.weighted)
            return false;
    }
    if (ceiling < min_c) return true;
    const Integer numerator_cap = weight_lead*ceiling + sigma_lead + 2;
    const Integer tail_cap = prefix.weighted*(Integer(ceiling)+1) + negative_sigma_tail;
    const Integer correction_cap = (numerator_cap+1)*tail_cap;
    if (power_bits < mpz_sizeinbase(correction_cap.get_mpz_t(),2)) return false;
    if (gap_lead <= 0 || first > ceiling) return true;
    const auto& residues = terminal_residues<digit_modulus,digit_period>();
    const auto& middle = residues[p % digit_modulus][b % digit_period];
    const auto mod_a = (prefix.weighted.get_ui()%digit_modulus)*middle.weighted;
    const auto mod_s = (prefix.divisor_sum.get_ui()%digit_modulus)*middle.divisor_sum;
    const auto mod_h = 2*(prefix.divisor_mass.get_ui()%digit_modulus)*middle.divisor_mass;
    const Integer sum_lead = weight_lead + sigma_lead;
    const Integer sum_tail = prefix.weighted - negative_sigma_tail;
    const Integer p_base(p);
    for (auto index = mask.next(std::max<std::uint64_t>(min_c, first.get_ui()),ceiling);
         index <= ceiling; index = mask.next(index+1,ceiling)) {
        const auto c = static_cast<unsigned>(index);
        const Integer lead_bottom = gap_lead*(c+1)-sigma_lead;
        if (lead_bottom <= 0) continue;
        const Integer lead_top = weight_lead*c + sigma_lead;
        Integer q;
        mpz_fdiv_qr(q.get_mpz_t(),remainder.get_mpz_t(),lead_top.get_mpz_t(),lead_bottom.get_mpz_t());
        if (remainder != 0 || prefix.weighted*c-negative_sigma_tail >
            q*(negative_sigma_tail-prefix.weighted*(c+1))) ++q;
        ++result.exponent_tests;
        if (q <= p || !mpz_odd_p(q.get_mpz_t())) continue;
        // A necessary condition is W < 2(q+1)(H-W). Its tail is negative,
        // so a nonpositive leading part can be discarded without p^b.
        if (2*gap_lead*(q+1) <= weight_lead) continue;
        if (q.fits_ulong_p()) {
            const auto value = q.get_ui();
            if (value % 3 == 0 || value % 5 == 0 || value % 7 == 0 || value % 11 == 0 || value % 13 == 0)
                continue;
        }
        const auto& last = residues[q.get_ui()%digit_modulus][c%digit_period];
        if ((mod_a*last.weighted + mod_s*last.divisor_sum)%digit_modulus !=
            mod_h*last.divisor_mass%digit_modulus) continue;
        Integer mod_power;
        mpz_powm_ui(mod_power.get_mpz_t(),p_base.get_mpz_t(),b,q.get_mpz_t());
        const Integer residue = (sum_lead%q)*mod_power + sum_tail%q;
        if (!mpz_divisible_p(residue.get_mpz_t(),q.get_mpz_t())) continue;
        ++result.divisor_candidates;
        const auto m = power_moments(p_base,b);
        if (exact_balance(prefix.weighted*m.weighted,prefix.divisor_sum*m.divisor_sum,
                          2*prefix.divisor_mass*m.divisor_mass,q,c)) {
            ++result.hits;
            std::lock_guard<std::mutex> lock(output);
            std::cout << "equality: " << p << '^' << b << ' ' << q << '^' << c << '\n';
        }
    }
    return true;
}

// Numeric inputs to DyadicPrimeHighSqueeze245212.degrees. If the
// full integral residue check fails, retain the original high-side bounds.
Window squeeze_high(const Moments& prefix, const Integer& anchor, const Integer& scale,
                    const Integer& origin, Window window) {
    if (anchor < 2 * scale || window.max_b < 16) return window;
    const unsigned prime = window.prime;
    const Integer p(prime);
    const Integer& A = prefix.weighted;
    const Integer& S = prefix.divisor_sum;
    const Integer B(window.max_b);
    const auto next = [&](unsigned b) -> std::uint64_t {
        return std::uint64_t(b) + power_log(prime, 2 * (A * (Integer(b) + 1) + S)) + 2;
    };
    const auto coarse = next(window.max_b);
    if (coarse >= std::numeric_limits<unsigned>::max()) return window;
    const Integer C(static_cast<unsigned>(coarse));
    const unsigned K = power_log(prime, 2 * (S * p + (C + 1) * A)) + 1;
    if (K > window.max_b) return window;
    const Integer Q = (2 * (p * p * C * A * (B + 1) + (p + 1) * (S * p + C * A)) + 2)
        / (anchor / (2 * scale)) + 1;
    if (2 * origin * p * p * Q * Q * (B + 1) * (C + 1) >= anchor) return window;
    const Integer envelope = S + A * (B + C + 2);
    const unsigned E = std::max(1u, power_log(prime, envelope)) - 1;
    const auto bound = std::max(next(K), std::uint64_t(power_log(
        prime, 2 * (A * (E + 1) + S) * envelope)) + 1);
    window.max_b = static_cast<unsigned>(std::min(std::uint64_t(window.max_b), bound));
    window.max_c = static_cast<unsigned>(std::min(coarse, bound));
    return window;
}

HighResult scan_windows(const Moments& prefix, const std::vector<Window>& windows, unsigned workers,
                        unsigned thirteen_exponent) {
    std::atomic<std::size_t> next{0};
    std::mutex output;
    std::vector<HighResult> results(workers);
    std::vector<std::thread> pool;
    const Integer mass = 2*prefix.divisor_mass;
    const auto masks = terminal_masks<digit_modulus,digit_period>(prefix.weighted,prefix.divisor_sum,mass);
    // Divide the entire balance equation by its common factor before reducing
    // modulo odd primes: the unscaled coefficients may all vanish modulo 3 or 5.
    const Integer scale = gcd(gcd(prefix.weighted,prefix.divisor_sum),mass);
    const Integer A = prefix.weighted/scale, S = prefix.divisor_sum/scale, H = mass/scale;
    const auto mod3 = terminal_masks<3,6>(A,S,H);
    const auto mod5 = terminal_masks<5,20>(A,S,H);
    const auto mod7 = terminal_masks<7,42>(A,S,H);
    for (unsigned worker = 0; worker < workers; ++worker) {
        pool.emplace_back([&, worker] {
            auto& result = results[worker];
            for (auto j = next.fetch_add(1); j < windows.size(); j = next.fetch_add(1)) {
                const auto& window = windows[j];
                const unsigned p = window.prime;
                // For p>7, the larger last prime is also a unit at 3,5,7.
                // Otherwise use the unrestricted row zero for all three.
                const unsigned unit = p > 7 ? p : 0;
                const auto& three = mod3[unit%3];
                const auto& five = mod5[unit%5];
                const auto& seven = mod7[unit%7];
                const Integer p1 = p - 1;
                const Integer weighted_lead = prefix.weighted * p;
                const Integer negative_sigma_tail = prefix.divisor_sum * p1;
                const Integer sigma_tail = -negative_sigma_tail;
                const Integer mass_lead = 2 * prefix.divisor_mass * p1 * p1;
                Integer power = 1;
                Integer weighted = 1;
                Integer divisor_sum = 1;
                unsigned previous_exact = 0;
                for (unsigned b = 1; b <= window.max_b; ++b) {
                    const std::uint64_t first_length = std::uint64_t(b) + 1;
                    const auto last_length = window.max_count / first_length;
                    if (last_length < 2) break;
                    const auto min_length = std::max<std::uint64_t>(2,
                        window.min_count / first_length + (window.min_count % first_length != 0));
                    const auto c_cap = b > window.corner_b ? std::min(window.max_c, window.corner_c) : window.max_c;
                    const auto max_c = std::min<std::uint64_t>(c_cap, last_length - 1);
                    if (min_length - 1 > max_c) continue;
                    const ExponentMask mask{masks[p%digit_modulus][b%digit_period][0],
                        three[b%6].data(),five[b%20].data(),seven[b%42].data()};
                    ++result.first_exponents;
                    const auto start = static_cast<unsigned>(min_length-1);
                    const auto end = static_cast<unsigned>(max_c);
                    if (mask.next(start,end)>end) continue;
                    if (scan_short_tail(prefix,window,b,start,end,mask,p1,weighted_lead,negative_sigma_tail,
                                        mass_lead,result,output)) continue;
                    if (b == previous_exact+1) {
                        power *= p;
                        weighted += (b+1)*power;
                        divisor_sum += power;
                    } else {
                        mpz_ui_pow_ui(power.get_mpz_t(),p,b);
                        divisor_sum = (p*power-1)/p1;
                        weighted = (p*(Integer(b)+1)*power-divisor_sum)/p1;
                    }
                    previous_exact = b;
                    const Integer lead = weighted_lead * ((b + 1) * p1 - 1);
                    const ScaledMoments scaled = {power, lead, -sigma_tail * p,
                        mass_lead * (b + 1) - lead, prefix.weighted, sigma_tail};
                    const auto compact = twice_scaled_digit(thirteen_exponent, p, b, power);
                    check_terminal({prefix.weighted * weighted, prefix.divisor_sum * divisor_sum,
                                    prefix.divisor_mass * (b + 1) * power}, p, b,
                                   start, end,
                                   b >= window.discrete_first ? window.discrete_last : 0,
                                   mask, scaled, compact, result, output);
                }
            }
        });
    }
    for (auto& worker : pool) worker.join();
    HighResult total;
    for (const auto& row : results) {
        total.first_exponents += row.first_exponents;
        total.exponent_tests += row.exponent_tests;
        total.base_tests += row.base_tests;
        total.divisor_candidates += row.divisor_candidates;
        total.hits += row.hits;
    }
    return total;
}

int run_window(unsigned exponent, unsigned workers, bool near, unsigned order, unsigned least,
               bool squeeze = false, bool corner = false, unsigned count_floor = 0,
               std::optional<PrimeRange> range = std::nullopt) {
    const Moments prefix = fixed_prefix(order, least, exponent);
    const Integer mass = 2 * prefix.divisor_mass;
    const Integer gap = mass - prefix.weighted;
    if (gap <= 0) throw std::invalid_argument("The solver needs a positive prefix gap");
    const Integer lo = std::max(Integer(least + 1), near ? Integer(mass / gap + 1) :
                                Integer(prefix.weighted / (2 * gap) + 1));
    Integer hi = (mass - 1) / gap;
    if (near && least == 7) hi = 3 * mass / gap;
    if (near && least >= 13) {
        const Integer count = std::max(Integer(std::max(4u, count_floor)),
                                       Integer(prefix.divisor_sum / gap + 1));
        hi = 2 * mass * count / (gap * count - prefix.divisor_sum);
    }
    if (!lo.fits_uint_p() || !hi.fits_uint_p())
        throw std::invalid_argument("The prime window does not have valid unsigned endpoints");
    if (range && (range->first > range->last || range->first < lo || range->last > hi))
        throw std::invalid_argument("Requested middle-prime range must lie within the full near window");
    const Integer pole = mass / gap;
    if (pole > least && pole.fits_uint_p() && mass % gap == 0 &&
        !primes_between(pole.get_ui(), pole.get_ui()).empty())
        throw std::invalid_argument("The middle-prime Euler pole must be handled separately");
    const auto primes = range ? primes_in_shard(*range) : primes_between(lo.get_ui(), hi.get_ui());
    std::vector<Window> windows;
    Integer anchor, scale, origin;
    if (squeeze) {
        const Integer base_minus_one = least - 1;
        scale = base_minus_one * base_minus_one;
        const Integer dyadic = Integer(2) << order;
        origin = 1 + order * dyadic;
        const Integer drift = (dyadic - 1) * base_minus_one;
        squeeze = drift < 2 * origin && 4 * (4 * scale + 1) + 4 * drift <= 9 * origin;
        if (squeeze) mpz_ui_pow_ui(anchor.get_mpz_t(), least, exponent);
    }
    for (const unsigned p : primes) {
        if (near) {
            Window row{};
            if (!(std::cin >> row.prime >> row.max_b >> row.max_c >> row.min_count >> row.max_count) ||
                row.prime != p || row.max_b == std::numeric_limits<unsigned>::max())
                throw std::invalid_argument("Missing, out-of-order, or invalid verified prime bounds");
            if (corner && !(std::cin >> row.corner_b >> row.corner_c))
                throw std::invalid_argument("Missing verified corner bounds");
            if (range) row.min_count = std::max<std::uint64_t>(count_floor, row.min_count);
            windows.push_back(row);
        } else {
            const Integer delta = prefix.weighted * p - mass * (p - 1);
            const Integer limit = (prefix.weighted * p - 1) / ((p - 1) * delta);
            if (!limit.fits_uint_p()) throw std::overflow_error("First exponent cutoff out of range");
            const auto b = limit.get_ui();
            const Window row{p, b > 0 ? static_cast<unsigned>(b - 1) : 0u,
                std::numeric_limits<unsigned>::max(), 4, std::numeric_limits<std::uint64_t>::max()};
            windows.push_back(squeeze ? squeeze_high(prefix, anchor, scale, origin, row) : row);
        }
    }
    if (near && std::cin >> std::ws && !std::cin.eof())
        throw std::invalid_argument("Unexpected extra verified prime bounds");
    if (least >= 17)
        for (auto& window : windows) set_discrete_corner(prefix, order, exponent, window);
    const HighResult total = scan_windows(prefix, windows, workers, order == 12 && least == 13 ? exponent : 0);
    if (range)
        std::cout << "partial order=" << order << " least=" << least << " a=" << exponent
                  << " floor=" << count_floor << " middle=" << range->first << ".." << range->last
                  << " full_near=" << lo << ".." << hi << " below_floor=not_checked";
    else
        std::cout << "a=" << exponent << (near ? " near=" : " high=") << lo << ".." << hi;
    std::cout << " primes=" << primes.size() << " first_exponents=" << total.first_exponents
              << " exponent_tests=" << total.exponent_tests << " base_tests=" << total.base_tests
              << " divisor_candidates=" << total.divisor_candidates << " equalities=" << total.hits << std::endl;
    return total.hits ? 1 : 0;
}

int run_fixed_count(unsigned order, unsigned least, unsigned exponent,
                    unsigned count, unsigned workers) {
    if (primes_between(least, least).empty())
        throw std::invalid_argument("The least odd base must be prime");
    const Moments prefix = fixed_prefix(order, least, exponent);
    const Integer mass = 2 * prefix.divisor_mass;
    const Integer divisor_gap = (mass - prefix.weighted) * count - prefix.divisor_sum;
    if (divisor_gap <= 0) {
        std::cout << "No admissible length product: its divisor gap is nonpositive\n";
        return 0;
    }
    const Integer upper = 2 * mass * count / divisor_gap;
    struct Lengths {
        unsigned middle;
        unsigned last;
        unsigned first_prime;
        std::vector<ResidueFilter> filters;
    };
    std::vector<Lengths> lengths;
    unsigned vetoed = 0;
    const auto add_lengths = [&](unsigned left, unsigned right, std::vector<ResidueFilter> filters) {
        // CofactorWindow245212.weighted: p E > (left-1)(A*count+S)/left.
        const Integer minimum = (left - 1) * (prefix.weighted * count + prefix.divisor_sum) /
            (left * divisor_gap) + 1;
        if (minimum <= upper) {
            const auto first = minimum.fits_uint_p() ? static_cast<unsigned>(minimum.get_ui())
                : std::numeric_limits<unsigned>::max();
            lengths.push_back({left, right, first, std::move(filters)});
        }
    };
    for (unsigned left = 2; left <= count / left; ++left) {
        if (count % left != 0) continue;
        const unsigned right = count / left;
        std::vector<ResidueFilter> forward, reverse;
        if (least >= 7 && !residue_filters(prefix, left - 1, right - 1, forward, reverse)) {
            vetoed += left == right ? 1 : 2;
            continue;
        }
        add_lengths(left, right, std::move(forward));
        if (left != right) add_lengths(right, left, std::move(reverse));
    }
    const auto earliest = std::min_element(lengths.begin(), lengths.end(),
        [](const Lengths& a, const Lengths& b) { return a.first_prime < b.first_prime; });
    // A modularly impossible count needs no sieve, even if its theoretical
    // endpoint would exceed the supported 32-bit prime range.
    if (!lengths.empty() && !upper.fits_uint_p())
        throw std::overflow_error("Middle prime cutoff out of range after modular screening");
    const auto primes = lengths.empty() ? std::vector<unsigned>{} :
        primes_between(std::max(least + 1, earliest->first_prime), upper.get_ui());
    std::atomic<std::size_t> next{0};
    std::mutex output;
    std::vector<Result> results(workers);
    std::vector<std::thread> pool;
    for (unsigned worker = 0; worker < workers; ++worker) {
        pool.emplace_back([&, worker] {
            constexpr std::size_t block = 256;
            for (std::size_t i = next.fetch_add(block); i < primes.size(); i = next.fetch_add(block)) {
                for (std::size_t j = i; j < std::min(i + block, primes.size()); ++j) {
                    const unsigned middle = primes[j];
                    for (const auto& [left, right, first_prime, filters] : lengths) {
                        if (middle < first_prime || std::any_of(filters.begin(), filters.end(),
                            [&](const ResidueFilter& rule) { return !rule.allowed.test(middle % rule.modulus); }))
                            continue;
                        const Moments middle_power = power_moments(middle, left - 1);
                        const Moments cofactor{prefix.weighted * middle_power.weighted,
                                              prefix.divisor_sum * middle_power.divisor_sum,
                                              prefix.divisor_mass * middle_power.divisor_mass};
                        const Integer top = cofactor.weighted * (right - 1) + cofactor.divisor_sum;
                        const Integer bottom = (2 * cofactor.divisor_mass - cofactor.weighted) *
                            right - cofactor.divisor_sum;
                        check_exact_digit(cofactor, middle, left - 1, right - 1, top, bottom,
                                          results[worker], output);
                    }
                }
            }
        });
    }
    for (auto& worker : pool) worker.join();
    Result total;
    for (const auto& row : results) {
        total.exponent_pairs += row.exponent_pairs;
        total.divisor_candidates += row.divisor_candidates;
        total.hits += row.hits;
    }
    std::cout << "order=" << order << " least=" << least << " a=" << exponent << " count=" << count
              << " middle_through=" << upper << " primes=" << primes.size() << " lengths=" << lengths.size()
              << " modular_veto=" << vetoed
              << " exponent_tests=" << total.exponent_pairs << " divisor_candidates=" << total.divisor_candidates
              << " equalities=" << total.hits << '\n';
    return total.hits ? 1 : 0;
}

int main(int argc, char** argv) {
    try {
        const std::string mode = argc >= 2 ? argv[1] : "";
        if (mode == "--fixed-count") {
            if (argc < 6 || argc > 7)
                throw std::invalid_argument("Expected --fixed-count ORDER LEAST EXPONENT COUNT [WORKERS]");
            const auto order = std::stoul(argv[2]);
            const auto least = std::stoul(argv[3]);
            const auto exponent = std::stoul(argv[4]);
            const auto count = std::stoul(argv[5]);
            const auto workers = argc == 7 ? std::stoul(argv[6]) : 1;
            if (order < 1 || order >= std::numeric_limits<unsigned>::max() ||
                least < 3 || least >= std::numeric_limits<unsigned>::max() ||
                exponent < 1 || exponent >= std::numeric_limits<unsigned>::max() ||
                count < 4 || count > std::numeric_limits<unsigned>::max() || workers < 1 || workers > 30)
                throw std::invalid_argument("Require positive order/exponent, odd prime, count ≥4 and 1–30 workers");
            return run_fixed_count(order, least, exponent, count, workers);
        }
        const bool partial = mode == "--dyadic-near-range";
        if (mode == "--dyadic-high" || mode == "--dyadic-near" || partial) {
            if (partial && (argc < 8 || argc > 9))
                throw std::invalid_argument("Expected --dyadic-near-range ORDER LEAST EXPONENT FLOOR FIRST_MIDDLE LAST_MIDDLE [WORKERS]");
            if (!partial && (argc < 6 || argc > 7))
                throw std::invalid_argument("Expected order, least odd prime, exponent and endpoint or count floor");
            const bool near = mode != "--dyadic-high";
            const auto parse = [&](int i) { return partial ? range_number(argv[i]) : std::stoul(argv[i]); };
            const auto order = parse(2), least = parse(3), first = parse(4), bound = parse(5);
            const int worker_arg = partial ? 8 : 6;
            const auto workers = argc > worker_arg ? parse(worker_arg) : 1;
            const auto limit = std::numeric_limits<unsigned>::max();
            if (order < 1 || order >= limit || least < 13 || least >= limit ||
                first < 1 || first >= limit || bound >= limit || (!near && bound < first) ||
                workers < 1 || workers > 30)
                throw std::invalid_argument("Invalid dyadic order, least prime, exponent range, or worker count");
            if (primes_between(least, least).empty())
                throw std::invalid_argument("The least odd base must be prime");
            if (partial) {
                const PrimeRange range{range_number(argv[6]),range_number(argv[7])};
                return run_window(first, workers, true, order, least, false, true, bound, range);
            }
            if (near) {
                const auto prefix = fixed_prefix(order, least, first);
                const Integer gap = 2 * prefix.divisor_mass - prefix.weighted;
                if (gap <= 0) throw std::invalid_argument("The solver needs a positive prefix gap");
                const Integer minimum = std::max(Integer(4), Integer(prefix.divisor_sum / gap + 1));
                // Verify every length product skipped by the outer window.
                if (minimum < bound) {
                    for (auto count = minimum.get_ui(); count < bound; ++count) {
                        if (const int status = run_fixed_count(order, least, first, count, workers))
                            return status;
                    }
                }
                return run_window(first, workers, true, order, least, false, true, bound);
            }
            for (auto exponent = first; exponent <= bound; ++exponent) {
                if (const int status = run_window(exponent, workers, false, order, least, true))
                    return status;
            }
            return 0;
        }
        const bool later = mode == "--least-thirteen-high" || mode == "--least-thirteen-near";
        if (mode == "--thirteen-high" || mode == "--thirteen-high-squeezed" ||
            mode == "--thirteen-near" || mode == "--thirteen-near-corner" ||
            mode == "--order-thirteen-high" || mode == "--order-thirteen-near" || later) {
            const bool corner = mode == "--thirteen-near-corner" || mode == "--order-thirteen-near" ||
                mode == "--least-thirteen-near";
            const bool near = mode == "--thirteen-near" || corner;
            const bool squeeze = mode == "--thirteen-high-squeezed";
            const int first_arg = later ? 3 : 2;
            const int worker_arg = first_arg + (near ? 1 : 2);
            if (argc < worker_arg || argc > worker_arg + 1)
                throw std::invalid_argument("Expected one near exponent or two high endpoints, then optional workers");
            const bool thirteen = mode == "--order-thirteen-high" || mode == "--order-thirteen-near";
            const auto order = later ? std::stoul(argv[2]) : (thirteen ? 13u : 12u);
            if (later && (order < 14 || order > 25))
                throw std::invalid_argument("The later least-thirteen modes cover orders 14 through 25");
            const auto first = std::stoul(argv[first_arg]);
            const auto last = near ? first : std::stoul(argv[first_arg + 1]);
            const auto workers = argc > worker_arg ? std::stoul(argv[worker_arg]) : 1;
            const unsigned end = order == 12 ? 1339 : 13;
            if (first < 1 || last < first || last > end || workers < 1 || workers > 30)
                throw std::invalid_argument("Exponent outside the checked order range, or workers outside 1–30");
            const bool split = order == 13 && near && first == 13;
            if (split) {
                if (const int status = run_fixed_count(order, 13, 13, 180, workers))
                    return status;
            }
            for (auto exponent = first; exponent <= last; ++exponent) {
                if (const int status = run_window(exponent, workers, near, order, 13, squeeze, corner, split ? 182 : 0))
                    return status;
            }
            return 0;
        }
        if (mode == "--high" || mode == "--near") {
            if (argc < 3 || argc > 4) throw std::invalid_argument("Expected --high or --near EXPONENT [WORKERS]");
            const auto exponent = std::stoul(argv[2]);
            const auto workers = argc == 4 ? std::stoul(argv[3]) : 1;
            if (exponent < 110 || exponent > 126 || workers < 1 || workers > 30)
                throw std::invalid_argument("Near and high rows require exponent 110–126 and 1–30 workers");
            return run_window(exponent, workers, mode == "--near", 6, 7);
        }
        if (argc < 4 || argc > 5)
            throw std::invalid_argument("Expected EXPONENT FIRST LAST [WORKERS]");
        const auto exponent = std::stoul(argv[1]);
        const auto first = std::stoul(argv[2]);
        const auto last = std::stoul(argv[3]);
        const auto workers = argc == 5 ? std::stoul(argv[4]) : 1;
        if (exponent < 1 || exponent > 127 || first < 11 || first > last ||
            last > std::numeric_limits<unsigned>::max() || workers < 1 || workers > 30)
            throw std::invalid_argument("Require exponent 1–127, bounds in unsigned integers, and 1–30 workers");

        const Moments prefix = fixed_prefix(6, 7, exponent);
        const Integer twice_mass = 4 * prefix.divisor_mass;
        const Integer gap = 2 * prefix.divisor_mass - prefix.weighted;
        const Integer first_margin = first * gap - twice_mass;
        if (first_margin <= 0)
            throw std::invalid_argument("The first bound must be past the divisor-count pole");
        const Integer minimum = std::max(Integer(4), Integer(prefix.divisor_sum / gap + 1));
        const Integer maximum = first * prefix.divisor_sum / first_margin;
        if (!maximum.fits_uint_p())
            throw std::invalid_argument("The initial upper divisor count does not fit an unsigned integer");

        const auto primes = primes_between(first, last);
        std::atomic<std::size_t> next{0};
        std::mutex output;
        std::vector<Result> results(workers);
        std::vector<std::thread> pool;
        for (unsigned worker = 0; worker < workers; ++worker) {
            pool.emplace_back([&, worker] {
                constexpr std::size_t block = 256;
                for (std::size_t i = next.fetch_add(block); i < primes.size(); i = next.fetch_add(block)) {
                    for (std::size_t j = i; j < std::min(i + block, primes.size()); ++j) {
                        const auto p = primes[j];
                        const Integer bound = p * prefix.divisor_sum / (p * gap - twice_mass);
                        if (bound < minimum) continue;
                        const Result row = check_prime(prefix, p, minimum.get_ui(), bound.get_ui(), output);
                        results[worker].exponent_pairs += row.exponent_pairs;
                        results[worker].divisor_candidates += row.divisor_candidates;
                        results[worker].hits += row.hits;
                    }
                }
            });
        }
        for (auto& worker : pool) worker.join();
        Result total;
        for (const auto& row : results) {
            total.exponent_pairs += row.exponent_pairs;
            total.divisor_candidates += row.divisor_candidates;
            total.hits += row.hits;
        }
        std::cout << "a=" << exponent << " range=" << first << ".." << last
                  << " primes=" << primes.size() << " length_pairs=" << total.exponent_pairs
                  << " divisor_candidates=" << total.divisor_candidates << " equalities=" << total.hits << '\n';
        return total.hits ? 1 : 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
