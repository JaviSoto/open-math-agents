// Classify exact prime values of Bacher's quotient from ascending complete
// irregular-index rows. Unresolved rows are always printed, never discarded.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Z=std::uint64_t;
struct Scan {
    std::vector<Z> pairs;
    std::vector<unsigned> trial;
    Z seen=0,present=0,missing=0,unresolved=0,maxj=0;
    Scan() {
        for(unsigned i=2;i<=46340;++i) {
            bool ok=true;
            for(unsigned q:trial) {if(q*q>i) break;if(i%q==0){ok=false;break;}}
            if(ok) trial.push_back(i);
        }
    }
    bool divides(Z q,Z k) const {return std::binary_search(pairs.begin(),pairs.end(),(q<<32)|k);}
    bool irregular(Z q) const {
        auto it=std::lower_bound(pairs.begin(),pairs.end(),q<<32);
        return it!=pairs.end() && (*it>>32)==q;
    }
    std::vector<Z> relevant(Z g) const {
        std::vector<Z> out;
        for(Z q:trial) {
            if(q*q>g)break;
            if(g%q==0) {if(irregular(q)) out.push_back(q); do{g/=q;}while(g%q==0);}
        }
        if(g>1 && irregular(g))out.push_back(g);
        return out;
    }
    // Positive certificate: put d=p*g*s, where s is prime in a reduced
    // class modulo lcm(M,q-1 for q irregular dividing g).
    bool ray(Z p,Z k,const std::vector<Z>& old,Z g) {
        Z M=(p-1)/g, a=(k-1)/g;
        for(Z j=0;j<=128;++j) {
            Z x=a+j*M;
            bool ok=true;
            for(Z q:old) {
                Z v=q-1, index=(1+(((p%v)*(g%v)%v)*(x%v)%v))%v;
                if(std::gcd(x,v)!=1 || divides(q,index)){ok=false;break;}
            }
            if(ok){maxj=std::max(maxj,j);return true;}
        }
        return false;
    }
    void classify(Z p,const std::vector<Z>& ks) {
        ++seen;
        std::vector<std::pair<Z,Z>> exclusions;
        for(Z k:ks) {
            Z g=std::gcd(p-1,k-1);
            auto old=relevant(g);
            Z forced=0;
            for(Z q:old)
                if((p-1)%(q-1)==0 && divides(q,k%(q-1))) {forced=q;break;}
            if(forced){exclusions.emplace_back(k,forced);continue;}
            if(ray(p,k,old,g)){++present;return;}
        }
        if(exclusions.size()==ks.size()) {
            ++missing;
            std::cout<<"missing "<<seen<<" "<<p;
            for(auto [k,q]:exclusions)std::cout<<" "<<k<<":"<<q;
            std::cout<<"\n";
        } else {
            ++unresolved;std::cout<<"unresolved "<<seen<<" "<<p<<"\n";
        }
    }
};

int main(int argc,char**argv) {
    if(argc!=2)throw std::runtime_error("usage: bacher_prime_spectrum last-prime");
    Z end=std::stoull(argv[1]),last=0;
    Scan scan;std::string line;std::vector<Z> indices;
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    while(std::getline(std::cin,line)) {
        Z p;const char* ptr=line.data(); const char* stop=ptr+line.size();
        auto cur=std::from_chars(ptr,stop,p);
        if(cur.ec!=std::errc() || p<=last || p>2147483647)throw std::runtime_error("prime order");
        if(p>end)break;
        last=p;ptr=cur.ptr;indices.clear();
        while(ptr!=stop) {
            while(ptr!=stop && *ptr==' ')++ptr;
            if(ptr==stop)break;
            Z k;auto it=std::from_chars(ptr,stop,k);
            if(it.ec!=std::errc() || k%2 || k<2 || k>=p-1 || (!indices.empty() && k<=indices.back()))
                throw std::runtime_error("index row");
            indices.push_back(k);ptr=it.ptr;
        }
        if(!indices.empty()) {
            scan.classify(p,indices);
            for(Z k:indices)scan.pairs.push_back((p<<32)|k);
        }
    }
    if(last!=end)throw std::runtime_error("missing requested final prime");
    std::cout<<"last "<<last<<"; irregular "<<scan.seen<<"; attained "<<scan.present
             <<"; missing "<<scan.missing<<"; unresolved "<<scan.unresolved<<"; max-j "<<scan.maxj<<"\n";
}
