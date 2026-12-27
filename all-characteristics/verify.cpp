// Companion IV, sections 5-12. Build with make and run from this directory.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using namespace std;

extern "C" int check_det(int,int,int,const int*,const int*,const int*,const int*,const char*);
using State = array<int,10>;
using Vec = vector<int>;
void require(bool ok, const string &what) { if(!ok) throw runtime_error(what); }

// Restricted grammar of the supplied JSON (only unescaped ASCII strings).
struct Input {
    ifstream in;
    explicit Input(string name):in(name) { require(in.good(),"cannot open "+name); }
    bool take(char c) {
        if ((in>>ws).peek()!=c) return false;
        in.get();
        return true;
    }
    void expect(char c) { require(take(c),string("expected ")+c); }
    string word() {
        expect('"');
        string x;
        getline(in,x,'"');
        require(in.good() && x.find('\\')==string::npos,"bad string");
        return x;
    }
    Vec numbers() {
        Vec v;
        expect('[');
        do {
            int x;
            require(bool(in>>x) && x>=0 && x<=10000,"bad integer");
            v.push_back(x);
        } while(take(','));
        expect(']');
        return v;
    }
    void end() { in>>ws; require(in.eof(),"unexpected trailing data"); }
};

string key(State s) {
    string k;
    for(int x:s) k+=(k.empty()?"":"_")+to_string(x);
    return k;
}
State normal(State s) {
    auto [p,h,t,c,o,T,A,B,E,F]=s;
    return min(s,State{h,p,t,o,c,T,B,A,F,E});
}
int ambient(State s) {
    long m=1;
    for(int i=1;i<=s[0];++i) m=m*(s[1]+i)/i;
    return int(m);
}
Vec sizes(State s) {
    int p=s[0],h=s[1],d=1+p*h;
    return {d,h+1,p+1,2*d-4,2*h+2,2*p+2,2*h+6,2*p+6};
}
int weight(State s) {
    auto d=sizes(s);
    return inner_product(d.begin(),d.end(),s.begin()+2,0);
}

map<string,Vec> routes;
set<string> visited;
vector<State> matrices;

void visit(State s) {
    s=normal(s);
    string k=key(s);
    if(!visited.insert(k).second) return;
    auto [p,h,t,c,o,T,A,B,E,F]=s;
    require(p>=2 && p+h<=25 && *min_element(s.begin(),s.end())>=0 &&
            (p>=3 || A+E==0) && (h>=3 || B+F==0),"invalid state "+k);
    require(routes.count(k),"missing "+k);
    auto z=routes.at(k);
    if(z==Vec{-2}) { matrices.push_back(s); return; }
    if(z==Vec{-1}) {
        if(accumulate(s.begin()+2,s.end(),0)<=1) return;
        vector<pair<int,int>> groups;
        auto dims=sizes(s);
        for(int i=0;i<8;i++) if(s[i+2]) groups.emplace_back(dims[i],s[i+2]);
        sort(groups.rbegin(),groups.rend());
        int sum=0;
        for(auto [d,n]:groups) {
            int loss=sum ? groups.front().first*(d-1) : d*(d-1)/2;
            sum+=d*n;
            require(sum-d+loss<ambient(s),"stationarity "+k);
        }
        require(sum<=ambient(s),"prefix overflow "+k);
        return;
    }
    require(p>=3 && z.size()==10,"bad instruction "+k);
    State instruction;
    copy(z.begin(),z.end(),instruction.begin());
    auto [x,y,u,v,a,b,d,f,I,J]=instruction;
    for(int i=0;i<8;++i) require(z[i]<=s[i+2],"excess placements "+k);
    require(I*J==0 && 2*I<=x && 2*J<=t-x,"invalid transfer "+k);
    // Closed formulas from section 8, including reverse transfers.
    State l={p,h-1,x-2*I,t-x-2*J+y,u,v+I,T-v+a,b,d+J,f};
    State r={p-1,h,t-x-2*J,c-y,x-2*I+o-u,T-v+J,A-a,v+B-b,E-d,F-f+I};
    visit(l);
    visit(r);
    int wl=weight(l)+o-u+2*(B-b+F-f),wr=weight(r)+y+2*(a+d);
    require(wl+wr==weight(s) && ambient(l)+ambient(r)==ambient(s) &&
            min(wl,ambient(l))+min(wr,ambient(r))==min(weight(s),ambient(s)),
            "wrong budgets "+k);
}

// Lexicographic exterior basis, represented by bit masks.
void choose(int n,int p,int first,int mask,Vec &out) {
    if(!p) { out.push_back(mask); return; }
    for(int i=first;i<=n-p;++i) choose(n,p-1,i+1,mask|(1<<i),out);
}
int bits(int m) { return __builtin_popcount(unsigned(m)); }
bool contains(int p,int h,int type,int m) {
    if(type==2 || type==5 || type==7)
        return contains(h,p,type-1,((1<<(p+h))-1)^m);
    if(type<2) return bits(m&((1<<(p-type))-1))>=p-1;
    int w=p-(type==3?2:3);
    int core=bits(m&((1<<w)-1)),x=bits((m>>w)&3),y=bits((m>>(w+2))&3);
    return core+max(x,y)>=p-1 ||
        (type==6 && core==w && x==1 && y==1 && ((m>>(w+4))&1));
}
void axes(Vec &dest,int mask) {
    for(int i=0;mask;++i,mask>>=1) if(mask&1) dest.push_back(i);
}
int verify(State s) {
    int p=s[0],h=s[1],n=p+h,m=min(weight(s),ambient(s));
    require(p<=6 && m>0 && max(weight(s),ambient(s))<=512,"bad matrix size");
    Vec bases,columns,slots;
    choose(n,p,0,0,bases);
    int count=0;
    for(int type=0;type<8;++type) for(int j=0;j<s[2+type];++j) {
        int initial=columns.size();
        for(int mask:bases) if(contains(p,h,type,mask)) {
            columns.push_back(mask);
            slots.push_back(count);
        }
        require(int(columns.size())-initial==sizes(s)[type],"bad slot");
        ++count;
    }
    Input in("cert/"+key(s)+".json");
    mpz_class gcd=0;
    int records=0;
    in.expect('[');
    do {
        in.expect('[');
        string word=in.word();
        require(int(word.size())==count*n*n,"wrong word length");
        Vec x,rows,ids,cols;
        for(char z:word) {
            require(z>='0' && z<='2',"invalid coefficient");
            x.push_back(z-'1');
        }
        in.expect(',');
        Vec index=in.numbers();
        require(int(index.size())==m && int(set<int>(index.begin(),index.end()).size())==m,
                "invalid minor indices");
        in.expect(',');
        mpz_class value(in.word(),0);
        in.expect(']');
        for(int i=0;i<m;++i) {
            bool selectRows=columns.size()<=bases.size();
            int j=selectRows?i:index[i];
            axes(rows,bases.at(selectRows?index[i]:i));
            axes(cols,columns.at(j));
            ids.push_back(slots.at(j));
        }
        require(check_det(n,p,m,x.data(),rows.data(),ids.data(),cols.data(),
                          value.get_str().c_str())==1,"signed determinant mismatch");
        mpz_gcd(gcd.get_mpz_t(),gcd.get_mpz_t(),value.get_mpz_t());
        ++records;
    } while(in.take(','));
    in.expect(']');
    in.end();
    require(gcd==1,"nonunit gcd");
    return records;
}

int main() try {
    Input file("routes.json");
    file.expect('{');
    do {
        string k=file.word();
        file.expect(':');
        Vec z;
        if((file.in>>ws).peek()=='"') {
            string tag=file.word();
            require(tag=="matrix" || tag=="simple","bad leaf");
            z={tag=="matrix"?-2:-1};
        } else z=file.numbers();
        require(routes.emplace(k,z).second,"duplicate state");
    } while(file.take(','));
    file.expect('}');
    file.end();
    ifstream table("prior/classification.csv");
    string line;
    getline(table,line);
    set<State> roots;
    while(getline(table,line)) {
        replace(line.begin(),line.end(),',',' ');
        istringstream row(line);
        int n,k,r;
        string kind;
        require(bool(row>>n>>k>>r>>kind),"invalid row");
        if(kind!="remaining") continue;
        require(n>=6 && n<=25 && k>=3 && k<=n/2,"invalid root");
        State s={k,n-k,r};
        int D=1+k*(n-k);
        require(r==ambient(s)/D || r==(ambient(s)+D-1)/D,"noncritical order");
        require(roots.insert(s).second,"duplicate root");
        visit(s);
    }
    require(roots.size()==39 && visited.size()==7428 && routes.size()==visited.size()
            && matrices.size()==840,"incomplete graph");
    cout<<"39 roots, 7428 reachable states, 840 matrix leaves"<<endl;
    int total=0,errors=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total,errors)
    for(int i=0;i<int(matrices.size());++i) {
        try { total+=verify(matrices[i]); }
        catch(const exception &e) {
            ++errors;
            #pragma omp critical
            cerr<<key(matrices[i])<<" "<<e.what()<<endl;
        }
    }
    require(!errors && total==2061,"matrix checks failed");
    cout<<total<<" signed determinants verified, every gcd is one. Note IV replay passed.\n";
    return 0;
} catch(const exception &e) {
    cerr<<"Verification failed: "<<e.what()<<'\n';
    return 1;
}
