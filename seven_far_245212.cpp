// Exhaust the count-limited far side of a rank-three exponent-of-seven row.
// c++ -O3 -std=c++17 -isystem /opt/homebrew/include -L/opt/homebrew/lib \
//   seven_far_245212.cpp -lgmpxx -lgmp -o seven-far
// seven-far EXPONENT FIRST_PRIME_BOUND LAST_PRIME_BOUND [WORKERS]
// seven-far --high EXPONENT [WORKERS]
// seven-far --near EXPONENT [WORKERS], reading the verified bounds from stdin
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <limits>
#include <mutex>
#include <stdexcept>
#include <string>
#include <thread>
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

Result check_prime(const Moments& prefix, unsigned middle, unsigned minimum_count,
                   unsigned maximum_count, std::mutex& output) {
    Result result;
    for (unsigned first_length = 2; first_length <= maximum_count / 2; ++first_length) {
        const unsigned from = std::max(2u, minimum_count / first_length + (minimum_count % first_length != 0));
        const unsigned through = maximum_count / first_length;
        if (from > through) continue;

        const Moments middle_power = power_moments(middle, first_length - 1);
        const Integer weighted = prefix.weighted * middle_power.weighted;
        const Integer divisor_sum = prefix.divisor_sum * middle_power.divisor_sum;
        const Integer full_mass = 2 * prefix.divisor_mass * middle_power.divisor_mass;
        const Integer gap = full_mass - weighted;
        const Integer norm = weighted + divisor_sum;
        Integer top = weighted * (from - 1) + divisor_sum;
        Integer bottom = gap * from - divisor_sum;
        for (unsigned last_length = from; last_length <= through; ++last_length) {
            ++result.exponent_pairs;
            if (bottom > 0) {
                Integer last;
                mpz_cdiv_q(last.get_mpz_t(), top.get_mpz_t(), bottom.get_mpz_t());
                if (last > middle && mpz_odd_p(last.get_mpz_t()) &&
                    mpz_divisible_p(norm.get_mpz_t(), last.get_mpz_t())) {
                    ++result.divisor_candidates;
                    if (exact_balance(weighted, divisor_sum, full_mass, last, last_length - 1)) {
                        ++result.hits;
                        std::lock_guard<std::mutex> lock(output);
                        std::cout << "equality: " << middle << '^' << first_length - 1
                                  << ' ' << last << '^' << last_length - 1 << '\n';
                    }
                }
            }
            top += weighted;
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
                    unsigned max_c, const ScaledMoments& scaled, HighResult& result,
                    std::mutex& output) {
    const Integer& weight = prefix.weighted;
    const Integer& sigma = prefix.divisor_sum;
    const Integer mass = 2 * prefix.divisor_mass;
    const Integer gap = mass - weight;
    if (gap <= 0) return;
    const Integer sum = weight + sigma;
    const Integer base_floor = std::max(Integer(middle + 1), Integer(weight / (2 * gap)));
    const unsigned last_exp = std::min(max_c, exponent_upper(base_floor, sum));
    const Integer first_exp = std::max(Integer(min_c), Integer(sigma / gap));
    if (first_exp > last_exp) return;

    // Direct division won on the near-pole sample (powers up to 12,000
    // bits). Strip the large power only when the operands are bigger.
    const bool use_lead = mpz_sizeinbase(scaled.power.get_mpz_t(), 2) > 16384;
    const Integer sum_lead = scaled.weight_lead + scaled.sigma_lead;
    const Integer sum_tail = scaled.weight_tail + scaled.sigma_tail;
    const auto divides = [&](const Integer& q) {
        if (!mpz_odd_p(q.get_mpz_t())) return false;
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
    const auto candidate = [&](unsigned c) { return ceiling_digit(weight, sigma, gap, scaled, use_lead, c); };
    for (std::uint64_t block = 1; block <= last_exp; block *= 2) {
        const auto lo = static_cast<unsigned>(std::max(block, std::uint64_t(first_exp.get_ui())));
        const auto hi = static_cast<unsigned>(std::min(2 * block - 1, std::uint64_t(last_exp)));
        if (lo > hi) continue;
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
                if (length >= lo + 1 && length <= hi + 1)
                    terminal(q, static_cast<unsigned>(length.get_ui()) - 1);
            }
        } else {
            for (unsigned c = lo; c <= hi; ++c) {
                ++result.exponent_tests;
                const Integer q = candidate(c);
                if (q >= base_floor && divides(q)) terminal(q, c);
            }
        }
    }
}

Moments seven_prefix(unsigned exponent) {
    const Moments two = power_moments(2, 6);
    const Moments seven = power_moments(7, exponent);
    return {two.weighted * seven.weighted, two.divisor_sum * seven.divisor_sum,
            two.divisor_mass * seven.divisor_mass};
}

struct Window {
    unsigned prime;
    unsigned max_b;
    unsigned max_c;
    std::uint64_t min_count;
    std::uint64_t max_count;
};

HighResult scan_windows(const Moments& prefix, const std::vector<Window>& windows, unsigned workers) {
    std::atomic<std::size_t> next{0};
    std::mutex output;
    std::vector<HighResult> results(workers);
    std::vector<std::thread> pool;
    for (unsigned worker = 0; worker < workers; ++worker) {
        pool.emplace_back([&, worker] {
            auto& result = results[worker];
            for (auto j = next.fetch_add(1); j < windows.size(); j = next.fetch_add(1)) {
                const auto& window = windows[j];
                const unsigned p = window.prime;
                const Integer p1 = p - 1;
                const Integer weighted_lead = prefix.weighted * p;
                const Integer sigma_tail = -prefix.divisor_sum * p1;
                const Integer mass_lead = 2 * prefix.divisor_mass * p1 * p1;
                Integer power = 1;
                Integer weighted = 1;
                Integer divisor_sum = 1;
                for (unsigned b = 1; b <= window.max_b; ++b) {
                    power *= p;
                    weighted += (b + 1) * power;
                    divisor_sum += power;
                    const std::uint64_t first_length = std::uint64_t(b) + 1;
                    const auto last_length = window.max_count / first_length;
                    if (last_length < 2) break;
                    const auto min_length = std::max<std::uint64_t>(2,
                        window.min_count / first_length + (window.min_count % first_length != 0));
                    const auto max_c = std::min<std::uint64_t>(window.max_c, last_length - 1);
                    if (min_length - 1 > max_c) continue;
                    ++result.first_exponents;
                    const Integer lead = weighted_lead * ((b + 1) * p1 - 1);
                    const ScaledMoments scaled = {power, lead, -sigma_tail * p,
                        mass_lead * (b + 1) - lead, prefix.weighted, sigma_tail};
                    check_terminal({prefix.weighted * weighted, prefix.divisor_sum * divisor_sum,
                                    prefix.divisor_mass * (b + 1) * power}, p, b,
                                   static_cast<unsigned>(min_length - 1), static_cast<unsigned>(max_c),
                                   scaled, result, output);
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

int run_window(unsigned exponent, unsigned workers, bool near) {
    const Moments prefix = seven_prefix(exponent);
    const Integer mass = 2 * prefix.divisor_mass;
    const Integer gap = mass - prefix.weighted;
    if (gap <= 0) throw std::invalid_argument("The solver needs a positive prefix gap");
    const Integer lo = near ? Integer(mass / gap + 1) : Integer(prefix.weighted / (2 * gap) + 1);
    const Integer hi = near ? Integer(3 * mass / gap) : Integer((mass - 1) / gap);
    if (!lo.fits_uint_p() || !hi.fits_uint_p() || lo <= 7)
        throw std::invalid_argument("The prime window does not have valid unsigned endpoints");
    const auto primes = primes_between(lo.get_ui(), hi.get_ui());
    std::vector<Window> windows;
    for (const unsigned p : primes) {
        if (near) {
            Window row{};
            if (!(std::cin >> row.prime >> row.max_b >> row.max_c >> row.min_count >> row.max_count) ||
                row.prime != p || row.max_b == std::numeric_limits<unsigned>::max())
                throw std::invalid_argument("Missing, out-of-order, or invalid verified prime bounds");
            windows.push_back(row);
        } else {
            const Integer delta = prefix.weighted * p - mass * (p - 1);
            const Integer limit = (prefix.weighted * p - 1) / ((p - 1) * delta);
            if (!limit.fits_uint_p()) throw std::overflow_error("First exponent cutoff out of range");
            const auto b = limit.get_ui();
            windows.push_back({p, b > 0 ? static_cast<unsigned>(b - 1) : 0u,
                std::numeric_limits<unsigned>::max(), 4, std::numeric_limits<std::uint64_t>::max()});
        }
    }
    if (near && std::cin >> std::ws && !std::cin.eof())
        throw std::invalid_argument("Unexpected extra verified prime bounds");
    const HighResult total = scan_windows(prefix, windows, workers);
    std::cout << "a=" << exponent << (near ? " near=" : " high=") << lo << ".." << hi
              << " primes=" << primes.size() << " first_exponents=" << total.first_exponents
              << " exponent_tests=" << total.exponent_tests << " base_tests=" << total.base_tests
              << " divisor_candidates=" << total.divisor_candidates << " equalities=" << total.hits << '\n';
    return total.hits ? 1 : 0;
}

int main(int argc, char** argv) {
    try {
        const std::string mode = argc >= 2 ? argv[1] : "";
        if (mode == "--high" || mode == "--near") {
            if (argc < 3 || argc > 4) throw std::invalid_argument("Expected --high or --near EXPONENT [WORKERS]");
            const auto exponent = std::stoul(argv[2]);
            const auto workers = argc == 4 ? std::stoul(argv[3]) : 1;
            if (exponent < 110 || exponent > 126 || workers < 1 || workers > 30)
                throw std::invalid_argument("Near and high rows require exponent 110–126 and 1–30 workers");
            return run_window(exponent, workers, mode == "--near");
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

        const Moments prefix = seven_prefix(exponent);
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
