// Find the least positive start of a width-k block meeting every prime through 101.
// Build: c++ -O3 -std=c++17 prime_complete_crt_min.cpp -o /tmp/prime-complete-crt
// Run: /tmp/prime-complete-crt 3 101  or  /tmp/prime-complete-crt 4 101
// Add "alternate" to change which primes go into each half, preserving the answer.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Wide = __uint128_t;
using Word = std::uint64_t;

std::string decimal(Wide n) {
    if (n == 0) return "0";
    std::string digits;
    while (n > 0) {
        digits.push_back(static_cast<char>('0' + n % 10));
        n /= 10;
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}

Wide product(const std::vector<int>& primes) {
    Wide result = 1;
    for (int p : primes) result *= p;
    return result;
}

struct Half {
    Wide modulus;
    std::vector<Wide> steps;
};

Half make_half(const std::vector<int>& primes, Wide full) {
    Half half{product(primes), {}};
    for (int p : primes) {
        int reduced = static_cast<int>((full / p) % p);
        int inverse = 1;
        while (reduced * inverse % p != 1) ++inverse;
        // Multiplying this step by the opposite modulus gives -1 modulo p
        // and zero modulo every other prime. Each j is an offset in the window.
        half.steps.push_back(half.modulus - (half.modulus / p) * inverse);
    }
    return half;
}

template<class Visit>
void visit_half(const Half& half, unsigned index, Wide value, int width, const Visit& visit) {
    if (index == half.steps.size()) {
        visit(value);
        return;
    }
    for (int j = 0; j < width; ++j) {
        visit_half(half, index + 1, value, width, visit);
        value += half.steps[index];
        if (value >= half.modulus) value -= half.modulus;
    }
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) throw std::invalid_argument("width limit [alternate]");
    const int k = std::stoi(argv[1]), limit = std::stoi(argv[2]);
    if ((k != 3 && k != 4) || limit < 7 || limit > 101)
        throw std::invalid_argument("choose width 3 or 4 and prime limit 7..101");
    std::vector<int> primes;
    for (int p = k+1; p <= limit; ++p) {
        bool prime = true;
        for (int d = 2; d*d <= p; ++d) if (p % d == 0) prime = false;
        if (prime) primes.push_back(p);
    }
    if (argc == 4) {
        if (std::string(argv[3]) != "alternate") throw std::invalid_argument("expected alternate");
        // Different partition, rather than merely permuting residues inside one half.
        std::swap(primes.front(), primes.back());
    }
    auto middle = primes.begin() + primes.size()/2;
    const Wide full = product(primes);
    const Half right = make_half({primes.begin(), middle}, full);
    const Half left = make_half({middle, primes.end()}, full);
    if (right.modulus > std::numeric_limits<Word>::max()) throw std::overflow_error("right half");
    std::size_t rows = 1;
    for (std::size_t i = 0; i < right.steps.size(); ++i) rows *= k;
    std::vector<Word> right_rows;
    right_rows.reserve(rows);
    visit_half(right, 0, 0, k, [&](Wide x) { right_rows.push_back(static_cast<Word>(x)); });
    std::sort(right_rows.begin(), right_rows.end());
    if (std::adjacent_find(right_rows.begin(), right_rows.end()) != right_rows.end())
        throw std::logic_error("duplicate CRT residues");
    Wide best = full;
    visit_half(left, 0, 0, k, [&](Wide x) {
        const Wide start = right.modulus*x;
        if (start > 0) best = std::min(best, start);
        else if (right_rows.size() > 1)
            best = std::min(best, left.modulus*right_rows[1]);
        // The unreduced sum lies in [0,2*full). Above full, only the first
        // right entry strictly past full can minimize the positive residue.
        const auto boundary = static_cast<Word>((full-start)/left.modulus);
        auto it = std::upper_bound(right_rows.begin(), right_rows.end(), boundary);
        if (it != right_rows.end()) best = std::min(best, start + left.modulus*(*it) - full);
    });
    for (int p : primes) {
        bool covered = false;
        for (int j = 0; j < k; ++j) if ((best+j) % p == 0) covered = true;
        if (!covered) throw std::logic_error("reported window misses a prime");
    }
    std::cout << "width=" << k << " cutoff=" << limit << " primes=" << primes.size()
              << " modulus=" << decimal(full) << " first_positive=" << decimal(best) << '\n';
}
