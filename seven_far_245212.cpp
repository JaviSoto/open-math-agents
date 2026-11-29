// Exhaust the count-limited far side of a rank-three exponent-of-seven row.
// c++ -O3 -std=c++17 -isystem /opt/homebrew/include -L/opt/homebrew/lib \
//   seven_far_245212.cpp -lgmpxx -lgmp -o seven-far
// seven-far EXPONENT FIRST_PRIME_BOUND LAST_PRIME_BOUND [WORKERS]
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <limits>
#include <mutex>
#include <stdexcept>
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
                    const Moments last_power = power_moments(last, last_length - 1);
                    if (weighted * last_power.weighted + divisor_sum * last_power.divisor_sum ==
                        full_mass * last_power.divisor_mass) {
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

int main(int argc, char** argv) {
    try {
        if (argc < 4 || argc > 5)
            throw std::invalid_argument("Expected EXPONENT FIRST LAST [WORKERS]");
        const auto exponent = std::stoul(argv[1]);
        const auto first = std::stoul(argv[2]);
        const auto last = std::stoul(argv[3]);
        const auto workers = argc == 5 ? std::stoul(argv[4]) : 1;
        if (exponent < 1 || exponent > 127 || first < 11 || first > last ||
            last > std::numeric_limits<unsigned>::max() || workers < 1 || workers > 30)
            throw std::invalid_argument("Require exponent 1–127, bounds in unsigned integers, and 1–30 workers");

        const Moments two = power_moments(2, 6);
        const Moments seven = power_moments(7, exponent);
        const Moments prefix = {two.weighted * seven.weighted, two.divisor_sum * seven.divisor_sum,
                                two.divisor_mass * seven.divisor_mass};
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
