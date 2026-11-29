// Exact replay inside OMA.RankThreeTenElevenBox245212.original.
// c++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib rank_three_ten_eleven_search_245212.cpp -lgmpxx -lgmp -o /tmp/ten-eleven
// /tmp/ten-eleven [workers [first_a last_a]]; positive candidate => exit 1.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <exception>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <vector>
#include <gmpxx.h>

using Big = mpz_class;
struct Counts {
    uint64_t primes = 0, prefixes = 0, intervals = 0, residues = 0, divides = 0, hits = 0;
    void add(const Counts& c) {
        primes += c.primes; prefixes += c.prefixes; intervals += c.intervals;
        residues += c.residues; divides += c.divides; hits += c.hits;
    }
};
struct Moments {
    Big power = 1, sigma = 1, weight = 1;
    void advance(unsigned prime, unsigned e) {
        power *= prime; sigma += power; weight += (e+1)*power;
    }
};
std::mutex output_lock;

bool prime(unsigned n) {
    for (unsigned j=2; j*j<=n; ++j) if (n%j==0) return false;
    return n>=2;
}
Big power(const Big& r, unsigned d) {
    Big t;
    mpz_pow_ui(t.get_mpz_t(), r.get_mpz_t(), d);
    return t;
}

// For a fixed prefix the only possible last prime at exponent d is
// ceil((A*d+S)/(gap*(d+1)-S)). Its derivative has constant sign.
struct Terminal {
    const Big A, S, H, gap, sum;
    const unsigned a, q, b;
    Counts& count;
    bool quiet;

    Terminal(Big w, Big s, Big height, unsigned first, unsigned middle, unsigned second,
             Counts& cnt, bool testing=false):
        A(std::move(w)), S(std::move(s)), H(std::move(height)), gap(H-A), sum(A+S),
        a(first), q(middle), b(second), count(cnt), quiet(testing) {}
    Big candidate(unsigned d) const {
        return 1+(A*d+S-1)/(gap*(d+1)-S);
    }
    void test(const Big& r, unsigned low, unsigned high) const {
        if (r<=q || mpz_even_p(r.get_mpz_t())) return;
        ++count.residues;
        if (r.fits_ulong_p()) {
            if (!mpz_divisible_ui_p(sum.get_mpz_t(),r.get_ui())) return;
        } else if (!mpz_divisible_p(sum.get_mpz_t(),r.get_mpz_t())) return;
        ++count.divides;
        // The proved reverse digit recovers d+1 as a signed floor.
        const Big u=r-1, den=u*(H*u-r*A), num=r*(u*S-A);
        if (den==0) return; // the reverse-digit denominator is nonzero at an equality
        Big length;
        mpz_fdiv_q(length.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
        if (length<low+1 || length>high+1) return;
        unsigned d=length.get_ui()-1;
        Big P=power(r,d), sig=(r*P-1)/u, tax=(d+1)*P, wt=(r*tax-sig)/u;
        if (A*wt+S*sig==H*tax) {
            ++count.hits;
            if (!quiet) {
                std::lock_guard<std::mutex> lock(output_lock);
                std::cout<<"candidate a="<<a<<" q="<<q<<" b="<<b<<" r="<<r<<" d="<<d<<std::endl;
            }
        }
    }
    void scan(unsigned l, unsigned h, const Big& first, const Big& last) const {
        ++count.intervals;
        const Big& small=std::min(first,last);
        const Big& large=std::max(first,last);
        if (large<=q) return;
        Big L=std::max(small, Big(q+1));
        if (large-L<=2*(h-l)+2) {
            if (mpz_even_p(L.get_mpz_t())) ++L;
            for (Big r=L;r<=large;r+=2) test(r,l,h);
        } else if (h-l<=9) {
            for (unsigned d=l; d<=h; ++d) test(d==l?first:(d==h?last:candidate(d)),d,d);
        } else {
            const unsigned mid=(l+h)/2;
            scan(l,mid,first,candidate(mid));
            scan(mid+1,h,candidate(mid+1),last);
        }
    }
    void run(unsigned max_d) const {
        if (gap<=0) return;
        Big first=S/gap;
        if (first>max_d) return;
        unsigned l=std::max(1u,static_cast<unsigned>(first.get_ui()));
        scan(l,max_d,candidate(l),candidate(max_d));
    }
};

Counts row(unsigned a) {
    Moments s;
    for (unsigned i=1; i<=a; ++i) s.advance(11,i);
    const Big A=20481*s.weight, S=2047*s.sigma, H=22528*(a+1)*s.power;
    const Big D=H-A;
    if (D<=0) throw std::runtime_error("unexpected nonpositive first gap");
    const Big L=std::max(Big(4),Big(S/D+1));
    const Big top=2*H*L/(D*L-S);
    const unsigned Q=std::min(top,Big(6845)).get_ui();
    Counts cnt;
    for (unsigned q=13;q<=Q;q+=2) {
        if (!prime(q)) continue;
        ++cnt.primes;
        Moments s2;
        for (unsigned b=1;b<=158;++b) {
            s2.advance(q,b);
            const Big W=A*s2.weight, T=H*(b+1)*s2.power;
            // This normalized weighted moment increases as b grows.
            if (T<=W) break;
            ++cnt.prefixes;
            Terminal(W,S*s2.sigma,T,a,q,b,cnt).run(std::min(388u,a+b+11));
        }
    }
    return cnt;
}

int main(int argc,char**argv) {
    try {
        unsigned workers=argc>1?std::stoul(argv[1]):1;
        unsigned start=argc>2?std::stoul(argv[2]):1;
        unsigned end=argc>3?std::stoul(argv[3]):219;
        if (!(workers>=1 && workers<=32 && start>=1 && start<=end && end<=219 && argc<=4))
            throw std::invalid_argument("expected workers=1..32 and a range inside 1..219");
        // Positive control: prescribe a genuine terminal balance with odd
        // candidate 17 at every exponent 1..6 using synthetic prefix moments.
        for (unsigned d=1;d<=6;++d) {
            Moments s;
            for (unsigned i=1;i<=d;++i) s.advance(17,i);
            Counts test;
            Terminal(2*(d+1)*s.power,2*(d+1)*s.power,2*(s.weight+s.sigma),0,13,0,test,true).run(d+5);
            if (test.hits!=1) throw std::runtime_error("terminal positive control failed");
        }
        std::atomic<unsigned> next{start};
        std::vector<Counts> rows(end-start+1);
        std::vector<std::thread> team;
        for (unsigned i=0;i<workers;++i) team.emplace_back([&] {
            for (unsigned a=next++;a<=end;a=next++) rows[a-start]=row(a);
        });
        for (auto& t:team) t.join();
        Counts total;
        for (auto& r:rows) total.add(r);
        std::cout<<"a="<<start<<".."<<end<<" pairs="<<total.primes<<" prefixes="<<total.prefixes
                 <<" intervals="<<total.intervals<<" residues="<<total.residues<<" divisibilities="<<total.divides
                 <<" equalities="<<total.hits<<"\n";
        return total.hits?1:0;
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<"\n";return 2;
    }
}
