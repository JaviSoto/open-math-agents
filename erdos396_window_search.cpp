// Search an inclusive interval of endpoints for Erdős 396.
// Build: clang++ -O3 -std=c++20 erdos396_window_search.cpp -o "$task_cache/erdos396-window"
// Run:   erdos396-window START END LENGTH
// Uses a necessary test shared by every window containing a failed term.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>

using Integer = std::uint64_t;
using Wide = __uint128_t;

constexpr std::array<Integer, 25> smallPrimes{
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97};

Integer productMod(Integer a, Integer b, Integer modulus) {
    return static_cast<Integer>((Wide(a) * b) % modulus);
}

Integer powerMod(Integer base, Integer exponent, Integer modulus) {
    Integer result = 1;
    for (; exponent != 0; exponent >>= 1) {
        if (exponent & 1) {
            result = productMod(result, base, modulus);
        }
        base = productMod(base, base, modulus);
    }
    return result;
}

bool prime(Integer n) {
    if (n < 2) {
        return false;
    }
    for (Integer p : smallPrimes) {
        if (n % p == 0) {
            return n == p;
        }
    }
    Integer odd = n - 1;
    unsigned shifts = 0;
    for (; (odd & 1) == 0; odd >>= 1) {
        ++shifts;
    }
    // Sinclair's deterministic witnesses for unsigned 64-bit inputs.
    for (Integer base : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL,
                         9780504ULL, 1795265022ULL}) {
        if (base % n == 0) {
            continue;
        }
        Integer value = powerMod(base % n, odd, n);
        if (value == 1 || value == n - 1) {
            continue;
        }
        for (unsigned j = 1; j < shifts && value != n - 1; ++j) {
            value = productMod(value, value, n);
        }
        if (value != n - 1) {
            return false;
        }
    }
    return true;
}

Integer difference(Integer a, Integer b) {
    return a < b ? b - a : a - b;
}

Integer factor(Integer n) {
    // Brent's batched cycle search. A bad seed is retried with a new polynomial.
    for (Integer seed = 1; seed < n; ++seed) {
        auto step = [n, seed](Integer x) {
            return static_cast<Integer>((Wide(x) * x + seed) % n);
        };
        Integer y = seed + 1, x = 0, previous = 0, divisor = 1;
        for (Integer width = 1; divisor == 1 && width <= (1U << 18); width *= 2) {
            x = y;
            for (Integer j = 0; j < width; ++j) {
                y = step(y);
            }
            for (Integer start = 0; start < width && divisor == 1; start += 64) {
                previous = y;
                Integer accumulator = 1;
                for (Integer j = start; j < std::min(width, start + 64); ++j) {
                    y = step(y);
                    accumulator = productMod(accumulator, difference(x, y), n);
                }
                divisor = std::gcd(accumulator, n);
            }
        }
        if (divisor == n) {
            do {
                previous = step(previous);
                divisor = std::gcd(difference(x, previous), n);
            } while (divisor == 1);
        }
        if (1 < divisor && divisor < n) {
            return divisor;
        }
    }
    throw std::runtime_error("Could not factor a required composite");
}

void split(Integer n, std::vector<Integer>& factors) {
    if (n == 1) {
        return;
    }
    if (prime(n)) {
        factors.push_back(n);
        return;
    }
    const Integer divisor = factor(n);
    split(divisor, factors);
    split(n / divisor, factors);
}

unsigned carryCount(Integer n, Integer p) {
    unsigned carry = 0, count = 0;
    while (n != 0) {
        carry = Wide(2) * (n % p) + carry >= p;
        count += carry;
        n /= p;
    }
    return count;
}

bool isolated(Integer term, Integer cutoff, std::vector<Integer>& factors) {
    factors.clear();
    Integer residual = term;
    for (Integer p : smallPrimes) {
        unsigned exponent = 0;
        while (residual % p == 0) {
            residual /= p;
            ++exponent;
        }
        if (p > cutoff && exponent > carryCount(term, p)) {
            return false;
        }
        if (residual == 1) {
            return true;
        }
    }
    split(residual, factors);
    std::sort(factors.begin(), factors.end());
    for (auto it = factors.begin(); it != factors.end();) {
        auto end = std::find_if(it, factors.end(), [p = *it](Integer q) { return p != q; });
        if (*it > cutoff && end - it > carryCount(term, *it)) {
            return false;
        }
        it = end;
    }
    return true;
}

bool smallPrimeWindow(Integer end, Integer length, const std::vector<Integer>& primes) {
    for (Integer p : primes) {
        Integer valuation = 0;
        for (Wide power = p; power <= end; power *= p) {
            valuation += end / power - (end - length) / power;
        }
        if (valuation > carryCount(end, p)) {
            return false;
        }
    }
    return true;
}

Integer number(std::string_view input) {
    Integer result = 0;
    auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), result);
    if (error != std::errc{} || end != input.data() + input.size()) {
        throw std::invalid_argument("Expected unsigned decimal arguments");
    }
    return result;
}

int main(int argc, char** argv) {
    try {
        if (argc != 4) {
            throw std::invalid_argument("Usage: erdos396-window START END LENGTH");
        }
        const Integer start = number(argv[1]), finish = number(argv[2]), length = number(argv[3]);
        if (length == 0 || length > 1000 || start < length ||
            finish < start || finish > std::numeric_limits<Integer>::max() / 2) {
            throw std::invalid_argument("Require 1 ≤ LENGTH ≤ 1000 and LENGTH ≤ START ≤ END < 2^63");
        }
        const Integer cutoff = 2 * length;
        std::vector<Integer> lowPrimes, factors;
        for (Integer p = 2; p <= cutoff; ++p) {
            if (prime(p)) {
                lowPrimes.push_back(p);
            }
        }
        Integer visits = 0, factored = 0, fullChecks = 0, hits = 0;
        for (Integer current = start; current <= finish;) {
            ++visits;
            Integer offset = 0;
            for (; offset < length; ++offset) {
                ++factored;
                if (!isolated(current - offset, cutoff, factors)) {
                    break;
                }
            }
            if (offset == length) {
                ++fullChecks;
                if (smallPrimeWindow(current, length, lowPrimes)) {
                    ++hits;
                    std::cout << "witness " << current << '\n' << std::flush;
                }
                ++current;
            } else {
                current += length - offset;
            }
        }
        std::cout << "searched " << start << ".." << finish << " length " << length
                  << ", " << visits << " visited endpoints, " << factored
                  << " isolated tests, " << fullChecks << " full checks, " << hits << " witnesses\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
