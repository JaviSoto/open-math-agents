// Search a residue class for prime divisors of a fixed, positive integer.
// Build: c++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib
//        quartic_progression.cpp -lgmpxx -lgmp -o quartic_progression
// Usage: quartic_progression first last modulus residue workers < numerator_decimal
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <exception>
#include <future>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Rule = std::pair<unsigned, unsigned>;

static U modpow(U x, unsigned n, unsigned p) {
    U y = 1;
    while (n) {
        if (n & 1) y = y * x % p;
        x = x * x % p;
        n >>= 1;
    }
    return y;
}

static std::vector<Rule> rules(unsigned bound, U modulus, U residue) {
    std::vector<bool> composite(bound + 1, false);
    std::vector<Rule> out;
    for (unsigned l = 2; l <= bound; ++l) {
        if (composite[l]) continue;
        for (U i = U(l)*l; i <= bound; i += l) composite[i] = true;
        if (modulus % l)
            out.emplace_back(l,(l-residue % l) * modpow(modulus % l,l-2,l) % l);
    }
    return out;
}

struct Result {
    U entries = 0, primes = 0;
    std::vector<U> divisors;
};

// A balanced product keeps the large-limb multiplications inside GMP.
static mpz_class product(const std::vector<U>& v, unsigned lo, unsigned hi) {
    if (hi-lo <= 24) {
        mpz_class out = 1;
        for (unsigned i=lo; i<hi; ++i) mpz_mul_ui(out.get_mpz_t(),out.get_mpz_t(),v[i]);
        return out;
    }
    unsigned mid = lo + (hi-lo)/2;
    mpz_class a = product(v,lo,mid);
    a *= product(v,mid,hi);
    return a;
}

static Result scan(U start, U stop, U modulus, U residue, const std::vector<Rule>& sieve,
                   const mpz_class& num) {
    Result result;
    std::vector<U> primes;
    primes.reserve(16384);
    const auto flush = [&] {
        if (primes.empty()) return;
        mpz_class g = product(primes,0,primes.size());
        mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),num.get_mpz_t());
        if (g != 1)
            for (U q : primes) if (mpz_divisible_ui_p(g.get_mpz_t(),q)) result.divisors.push_back(q);
        primes.clear();
    };
    for (U lo=start; lo<stop; lo+=U(1)<<21) {
        U size = std::min(stop-lo,U(1)<<21);
        std::vector<std::uint8_t> keep(size,1);
        result.entries += size;
        for (auto [l, root] : sieve) {
            U i = (root+l-lo%l)%l;
            // Small trial runs may include l itself; never mark the prime l as composite.
            if (i<size && residue+modulus*(lo+i)==l) i+=l;
            for (; i<size; i+=l) keep[i]=0;
        }
        for (U i=0; i<size; ++i) if (keep[i]) {
            primes.push_back(residue+modulus*(lo+i));
            ++result.primes;
            if (primes.size()==16384) flush();
        }
    }
    flush();
    return result;
}

int main(int argc,char **argv) {
    if (argc!=6) throw std::invalid_argument("first last modulus residue workers");
    U first=std::stoull(argv[1]), last=std::stoull(argv[2]), m=std::stoull(argv[3]),
      r=std::stoull(argv[4]), workers=std::stoull(argv[5]);
    if (first<2 || first>last || last>(U(1)<<52) || !m || m>(U(1)<<52) || r>=m || std::gcd(m,r)!=1 ||
        !workers || workers>64) throw std::invalid_argument("invalid search bounds");
    mpz_class num;
    if (!(std::cin>>num) || num<=0) throw std::invalid_argument("expected positive numerator on stdin");
    U bound=std::sqrt(double(last));
    while ((bound+1)*(bound+1)<=last) ++bound;
    while (bound*bound>last) --bound;
    auto sieve=rules(bound,m,r);
    U start=first>r ? (first-r+m-1)/m : 0, stop=last>=r ? (last-r)/m+1 : 0;
    std::vector<std::future<Result>> jobs;
    for (U j=0; j<workers; ++j)
        jobs.emplace_back(std::async(std::launch::async,scan,start+(stop-start)*j/workers,
            start+(stop-start)*(j+1)/workers,m,r,std::cref(sieve),std::cref(num)));
    Result all;
    for (auto& job : jobs) {
        Result part=job.get(); all.entries+=part.entries; all.primes+=part.primes;
        all.divisors.insert(all.divisors.end(),part.divisors.begin(),part.divisors.end());
    }
    std::cout<<"progression positions "<<all.entries<<"; prime positions "<<all.primes<<"\n";
    for (U q : all.divisors) std::cout<<"divisor "<<q<<"\n";
    std::cout<<"divisors "<<all.divisors.size()<<"\n";
}
