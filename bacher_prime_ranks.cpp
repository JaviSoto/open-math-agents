// Rank is the number of prime factors of N-1, counted with multiplicity.
// Input: the ascending, complete prime/index rows of Hart, Harvey and Ong.
// Print failures of either bound, not just the successful certificates.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = std::uint64_t;
using Rank = unsigned;
constexpr Rank none = std::numeric_limits<Rank>::max();

struct Factors {
    Rank length = 0;
    std::vector<Z> primes;
};

struct Table {
    std::vector<unsigned> trial;
    std::vector<Z> rows;
    std::map<std::pair<Rank,Rank>, std::pair<Z,Z>> histogram;
    Z missing = 0, undecided = 0;

    Table() {
        for (unsigned i = 2; i <= 46340; ++i) {
            bool prime = true;
            for (unsigned q : trial) {
                if (q*q > i) break;
                if (i%q == 0) { prime = false; break; }
            }
            if (prime) trial.push_back(i);
        }
    }
    Factors factor(Z g) const {
        Factors f;
        for (Z q : trial) {
            if (q*q > g) break;
            if (g%q == 0) {
                f.primes.push_back(q);
                do { ++f.length; g /= q; } while (g%q == 0);
            }
        }
        if (g > 1) { ++f.length; f.primes.push_back(g); }
        return f;
    }
    bool irregular(Z p, Z k) const {
        return std::binary_search(rows.begin(),rows.end(),(p<<32)|k);
    }
    bool irregular(Z p) const {
        auto it = std::lower_bound(rows.begin(),rows.end(),p<<32);
        return it != rows.end() && (*it>>32) == p;
    }
    void classify(Z p, const std::vector<Z>& indices) {
        Rank lo = none, linf = none, hi = none, hinf = none;
        for (Z k : indices) {
            Z g = std::gcd(k-1,p-1);
            auto f = factor(g);
            std::vector<Z> relevant;
            bool blocked = false;
            for (Z q : f.primes) if (irregular(q)) {
                if ((p-1)%(q-1) == 0 && irregular(q,k%(q-1))) blocked = true;
                relevant.push_back(q);
            }
            if (blocked) continue;
            Rank base = 1 + f.length;
            // N-1=p*g is the only possible occurrence at rank base on this branch.
            bool sporadic = g == k-1;
            for (Z q : relevant) if (irregular(q,(1+p*g)%(q-1))) sporadic = false;
            linf = std::min(linf,base+1);
            lo = std::min(lo,base+!sporadic);
            if (sporadic) hi = std::min(hi,base);
            // Seek infinitely many N-1=p*g*s with s in a reduced prime class.
            for (Z j = 0; j <= 128; ++j) {
                Z x = (k-1)/g+j*((p-1)/g);
                bool good = true;
                for (Z q : relevant) {
                    Z v=q-1, index=(1+((p%v)*(g%v)%v)*(x%v))%v;
                    if (std::gcd(x,v)!=1 || irregular(q,index)) { good=false; break; }
                }
                if (good) {
                    hi = std::min(hi,base+1);
                    hinf = std::min(hinf,base+1);
                    break;
                }
            }
        }
        if (lo==none) { ++missing; return; }
        if (lo!=hi || linf!=hinf) {
            ++undecided;
            std::cout<<"undecided "<<p<<" "<<lo<<":"<<hi<<" "<<linf<<":"<<hinf<<"\n";
            return;
        }
        auto& cell = histogram[{lo,linf}];
        if (cell.first==0) cell.second=p;
        ++cell.first;
        if(lo!=linf || linf>=10) {
            std::cout<<"example "<<p<<" rank "<<lo<<" recurring "<<linf<<" indices";
            for (Z k : indices) std::cout<<" "<<k;
            std::cout<<"\n";
        }
    }
};

int main(int argc, char** argv) {
    if (argc!=2) throw std::runtime_error("expected final prime <= 2147483647");
    Z end=std::stoull(argv[1]),last=0;
    if (end>2147483647) throw std::runtime_error("out of survey range");
    std::ios::sync_with_stdio(false); std::cin.tie(nullptr);
    Table table;
    std::vector<Z> indices;
    std::string line;
    while (std::getline(std::cin,line)) {
        auto ptr=line.data(); const char* stop=ptr+line.size();
        Z p; auto read=std::from_chars(ptr,stop,p);
        if (read.ec!=std::errc() || p<=last || p>2147483647)
            throw std::runtime_error("invalid prime row");
        if (p>end) break;
        last=p;
        const char* pos=read.ptr; indices.clear();
        while (pos<stop) {
            while(pos<stop && *pos==' ') ++pos;
            if(pos==stop) break;
            Z k; auto value=std::from_chars(pos,stop,k);
            if(value.ec!=std::errc() || k<2 || k>=p-1 || k%2 ||
                    (!indices.empty() && k<=indices.back()))
                throw std::runtime_error("invalid irregular index");
            indices.push_back(k); pos=value.ptr;
        }
        if (!indices.empty()) {
            table.classify(p,indices);
            for(Z k : indices) table.rows.push_back((p<<32)|k);
        }
    }
    if(last!=end) throw std::runtime_error("incomplete survey");
    for(const auto& [r,h] : table.histogram)
        std::cout<<"rank "<<r.first<<" recurring "<<r.second<<" count "<<h.first<<" first "<<h.second<<"\n";
    std::cout<<"last "<<last<<" missing "<<table.missing<<" undecided "<<table.undecided<<"\n";
}
