// Independent exact replay of the 219 x 158 least-eleven exponent box.
// c++ -O3 -std=c++17 -I/opt/homebrew/include -L/opt/homebrew/lib rank_three_ten_eleven_direct_245212.cpp -lgmpxx -lgmp -o /tmp/ten-direct
// /tmp/ten-direct [jobs [first_a last_a]]. Uses closed forms and direct
// last-exponent enumeration, without the reverse digit or interval splitting.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
#include <gmpxx.h>

using Z=mpz_class;
using U=uint64_t;
std::mutex output;
struct Totals { U pairs=0, prefixes=0, exponents=0, hits=0; };
struct Parts { Z w,s,t; };

Parts values(const Z& p, unsigned e) {
    Z x; mpz_pow_ui(x.get_mpz_t(),p.get_mpz_t(),e);
    Z s=(p*x-1)/(p-1), t=(e+1)*x;
    return {(p*t-s)/(p-1),s,t};
}
Totals check(unsigned a,const std::vector<unsigned>& ps) {
    Totals total;
    const auto two=values(2,10), eleven=values(11,a);
    const Z W=two.w*eleven.w, S=two.s*eleven.s,T=2*two.t*eleven.t, diff=T-W;
    const Z min_length=std::max(Z(4),Z(S/diff+1));
    for (unsigned q:ps) {
        if (Z(q)*(diff*min_length-S)>2*T*min_length) break;
        ++total.pairs;
        for (unsigned b=1;b<=158;++b) {
            const auto middle=values(q,b);
            const Z A=W*middle.w,B=S*middle.s,H=T*middle.t,G=H-A;
            if (G<=0) continue;
            ++total.prefixes;
            const unsigned last=std::min(388u,a+b+11);
            Z norm=A+B, denominator=2*G-B, numerator=norm, r;
            for (unsigned c=1;c<=last;++c,denominator+=G,numerator+=A) {
                if (denominator<=0) continue;
                ++total.exponents;
                mpz_cdiv_q(r.get_mpz_t(),numerator.get_mpz_t(),denominator.get_mpz_t());
                if (r<=q || mpz_even_p(r.get_mpz_t())) continue;
                if (!mpz_divisible_p(norm.get_mpz_t(),r.get_mpz_t())) continue;
                // True at this c? Compare the full product directly.
                const auto end=values(r,c);
                if (A*end.w+B*end.s==H*end.t) {
                    ++total.hits;
                    std::lock_guard<std::mutex> lock(output);
                    std::cout<<"candidate "<<a<<' '<<q<<' '<<b<<' '<<r<<' '<<c<<'\n';
                }
            }
        }
    }
    return total;
}
int main(int argc,char** argv) {
    const unsigned jobs=argc>1?std::stoul(argv[1]):1;
    const unsigned start=argc>2?std::stoul(argv[2]):1, end=argc>3?std::stoul(argv[3]):219;
    if (!jobs || jobs>32 || !start || start>end || end>219 || argc>4) return 2;
    // Independent sieve of Eratosthenes; q=11 is outside this branch.
    std::vector<bool> strip(6846,true);
    for (unsigned i=2;i*i<strip.size();++i) if(strip[i])
        for (unsigned j=i*i;j<strip.size();j+=i) strip[j]=false;
    std::vector<unsigned> ps;
    for (unsigned i=13;i<strip.size();++i) if(strip[i]) ps.push_back(i);
    std::vector<Totals> counts(end+1);
    std::atomic<unsigned> j{start};
    std::vector<std::thread> threads;
    for (unsigned i=0;i<jobs;++i) threads.emplace_back([&] {
        for (unsigned a=j++;a<=end;a=j++) counts[a]=check(a,ps);
    });
    for (auto& t:threads)t.join();
    Totals all;
    for (auto v:counts) {all.pairs+=v.pairs;all.prefixes+=v.prefixes;all.exponents+=v.exponents;all.hits+=v.hits;}
    std::cout<<"a="<<start<<".."<<end<<" pairs="<<all.pairs<<" prefixes="<<all.prefixes
             <<" positive_exponent_tests="<<all.exponents<<" equalities="<<all.hits<<'\n';
    return all.hits?1:0;
}
