// Join the irregular-prime rows for the original n=m*p*q, with fixed m.
// Feed sorted HHO rows on stdin. The Python driver checks the source digest.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
using I=std::int64_t;

struct Mark { U m, modulus, residue; bool half; };
constexpr std::array<Mark,4> marks = {{
    {6263,6262,3289,false}, {59,116,31,true},
    {379,756,727,true}, {22361,21924,17285,true}
}};

U inverse(U a,U n) {
    I r=n,t=0,s=a%n,u=1;
    while(s) {
        I j=r/s, nr=r-j*s,nt=t-j*u;
        r=s;s=nr;t=u;u=nt;
    }
    if(r!=1) throw std::logic_error("noninvertible multiplier");
    return t<0 ? n+t : t;
}

struct RecordIndex {
    std::vector<U> records;
    std::vector<std::size_t> page;
    void append(U p,U k) {
        while(page.size()<=p>>16) page.push_back(records.size());
        records.push_back(p<<32|k);
    }
    bool contains(U p,U k) const {
        auto i=p>>16;
        if(i>=page.size()) return false;
        auto last=i+1<page.size()?page[i+1]:records.size();
        return std::binary_search(records.begin()+page[i],records.begin()+last,p<<32|k);
    }
};

int main(int argc,char** argv) {
    if(argc!=2) throw std::invalid_argument("usage: marked_semiprimes first_prime");
    U first=std::stoull(argv[1]),last=0,pairs=0,rows=0;
    if(first<5) throw std::invalid_argument("first must be >=5");
    std::array<U,4> checked{},hits{};
    RecordIndex table;
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::string line;
    std::vector<U> values;
    while(std::getline(std::cin,line)) {
        values.clear();
        const char* t=line.data();const char* stop=t+line.size();
        while(t!=stop) {
            if(*t==' '||*t=='\t'||*t=='\r'){++t;continue;}
            U a;
            auto end=std::from_chars(t,stop,a);
            if(end.ec!=std::errc{}) throw std::runtime_error("invalid index record");
            values.push_back(a);t=end.ptr;
        }
        if(values.empty()) continue;
        U q=values[0];
        if(q<=last||q>=(U(1)<<31)) throw std::runtime_error("invalid prime order or range");
        last=q;++rows;pairs+=values.size()-1;
        if(q<first||values.size()==1) continue;
        if(!std::is_sorted(values.begin()+1,values.end())||values.back()>=q-1)
            throw std::runtime_error("unordered or oversized irregular index");
        for(std::size_t j=0;j<marks.size();++j) {
            auto [m,ell,target,half]=marks[j];
            U mod=(half?2:1)*(q-1), g=std::gcd(m,mod), step=mod/g;
            U inv=inverse(m/g,step);
            for(auto it=values.begin()+1;it!=values.end();++it) {
                U k=*it, rhs=(half ? 2*k+2+mod-q : k+3)%mod;
                if(rhs%g) continue;
                U p=(rhs/g*inv)%step;
                if(p<first) p+=(first-p+step-1)/step*step;
                for(;p<q;p+=step) {
                    if(!(p&1)||p*q%ell!=target) continue;
                    ++checked[j];
                    U other=half ? ((m*q+p-2)/2)%(p-1) : (m*q-3)%(p-1);
                    if(!table.contains(p,other)) continue;
                    ++hits[j];std::cout<<m<<' '<<p<<' '<<q<<' '<<other<<' '<<k<<'\n';
                }
            }
        }
        for(auto it=values.begin()+1;it!=values.end();++it) table.append(q,*it);
    }
    if(!std::cin.eof()) throw std::runtime_error("input read failed");
    std::cerr<<"input "<<rows<<" primes "<<pairs<<" pairs last "<<last<<'\n';
    for(std::size_t j=0;j<marks.size();++j)
        std::cerr<<marks[j].m<<": reciprocal lookups "<<checked[j]<<", hits "<<hits[j]<<'\n';
}
