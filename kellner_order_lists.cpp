// Exact small-range threshold certificate for the integral Bernoulli derivatives.
// c++ -O3 -std=c++17 kellner_order_lists.cpp -o kellner-order-lists
// kellner-order-lists MAX_ORDER ROOT_LIMIT
// Output: t and its exact least integral derivative order, when <= MAX_ORDER.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Number = std::uint64_t;

struct Interval {
    Number first;
    Number last;
};

std::vector<Number> primes_through(Number limit) {
    std::vector<bool> composite(limit + 1);
    for (Number p = 2; p <= limit / p; ++p) {
        if (!composite[p]) {
            for (Number multiple = p * p; multiple <= limit; multiple += p)
                composite[multiple] = true;
        }
    }
    std::vector<Number> primes;
    for (Number p = 2; p <= limit; ++p) {
        if (!composite[p]) primes.push_back(p);
    }
    return primes;
}

void append(std::vector<Interval>& intervals, Number first, Number last) {
    if (first > last) return;
    if (!intervals.empty() && intervals.back().last + 1 == first) {
        intervals.back().last = last;
    } else {
        intervals.push_back({first, last});
    }
}

// For p > sqrt(t), write t = q*p + r. The allowed carry distances
// order <= p-r <= q remove a whole interval of t at each fixed q.
std::vector<Interval> remove_two_digit_witnesses(const std::vector<Interval>& open,
                                                 Number prime, Number order) {
    std::vector<Interval> remaining;
    for (const auto& interval : open) {
        for (Number first = interval.first; first <= interval.last;) {
            const Number quotient = first / prime;
            const Number next_multiple = (quotient + 1) * prime;
            const Number last = std::min(interval.last, next_multiple - 1);
            if (quotient >= order) {
                const Number from = std::max(first, next_multiple - quotient);
                const Number through = std::min(last, next_multiple - order);
                if (from <= through) {
                    append(remaining, first, from - 1);
                    append(remaining, through + 1, last);
                } else {
                    append(remaining, first, last);
                }
            } else {
                append(remaining, first, last);
            }
            first = last + 1;
        }
    }
    return remaining;
}

Number least_order(Number t, Number max_order, const std::vector<Number>& primes) {
    Number square_root = std::sqrt(static_cast<long double>(t));
    while ((square_root + 1) * (square_root + 1) <= t) ++square_root;
    while (square_root * square_root > t) --square_root;
    Number largest_gap = 0;
    const auto middle = std::upper_bound(primes.begin(), primes.end(), square_root);
    for (auto it = middle; it != primes.end(); ++it) {
        const Number prime = *it;
        // Above the square root, any obstruction has distance at most
        // floor(t/p). That quantity decreases along this loop.
        if (prime > (t + 1) / 2 || t / prime <= largest_gap) break;
        const Number residue = t % prime;
        if (residue != 0 && prime - residue > largest_gap && residue + t / prime >= prime) {
            largest_gap = prime - residue;
            if (largest_gap >= max_order) return largest_gap + 1;
        }
    }
    for (auto it = middle; it != primes.begin();) {
        const Number prime = *--it;
        // Below the square root the distance is always strictly below p.
        if (prime - 1 <= largest_gap) break;
        const Number residue = t % prime;
        if (residue == 0 || prime - residue <= largest_gap) continue;
        Number digits = residue;
        for (Number q = t / prime; q != 0 && digits < prime; q /= prime)
            digits += q % prime;
        if (digits >= prime) {
            largest_gap = prime - residue;
            if (largest_gap >= max_order) break;
        }
    }
    return largest_gap + 1;
}

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("Expected MAX_ORDER ROOT_LIMIT");
        const Number max_order = std::stoull(argv[1]);
        const Number root_limit = std::stoull(argv[2]);
        if (max_order == 0 || root_limit < 2 || root_limit > std::numeric_limits<unsigned>::max() / 2)
            throw std::invalid_argument("Require a positive order and a representable square cutoff");
        auto primes = primes_through(2 * root_limit);
        std::vector<Interval> residual;
        for (Number m = 1; m < root_limit; ++m) {
            std::vector<Interval> open{{m*m, (m+1)*(m+1)-1}};
            auto prime = std::upper_bound(primes.begin(), primes.end(), std::max(m, max_order));
            // This is just a bulk-rejection optimization. Any integer left
            // after the sixteen primes goes to the full exact digit test.
            for (unsigned attempted = 0; !open.empty() && prime != primes.end() && attempted < 16;
                 ++prime, ++attempted) {
                if (*prime > open.back().last / max_order) break;
                open = remove_two_digit_witnesses(open, *prime, max_order);
            }
            for (const auto& interval : open) append(residual, interval.first, interval.last);
        }

        const Number residual_max = residual.empty() ? 0 : residual.back().last;
        const Number needed = (residual_max + 1) / 2;
        if (needed > 2 * root_limit) primes = primes_through(needed);
        Number full_checks = 0;
        Number retained = 0;
        for (const auto& interval : residual) {
            for (Number t = interval.first; t <= interval.last; ++t) {
                ++full_checks;
                const Number order = least_order(t, max_order, primes);
                if (order <= max_order) {
                    ++retained;
                    std::cout << t << ' ' << order << '\n';
                }
            }
        }
        std::cerr << "checked t=1.." << root_limit * root_limit - 1 << "; exact fallback=" << full_checks
                  << ", largest fallback t=" << residual_max << ", retained=" << retained << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
