// Deterministic verification of nested sign orbits over F3.
// Separate exterior multiplication and increasing pivot order.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using W=uint64_t;
static void check(bool v,const char* s){if(!v)throw runtime_error(s);}
static int low(W w){return __builtin_ctzll(w);} static int pop(W w){return __builtin_popcountll(w);}
// Portable extraction, using BMI2 only when the compiler targets that CPU.
static W extract_bits(W value,W mask){
#if defined(__BMI2__)
 return _pext_u64(value,mask);
#else
 W out=0,b=1;while(mask){W bit=mask&-mask;if(value&bit)out|=b;mask^=bit;b<<=1;}return out;
#endif
}
struct Packed {
 int rows,words,cols; vector<W> buf;
 Packed(int r,int c):rows(r),words((r+63)/64),cols(c),buf(size_t(words)*2*c,0){}
 W* at(int c){return buf.data()+size_t(2*words)*c;}
 void put(int c,int row,int v){if(v)at(c)[(v==2?words:0)+row/64]|=W(1)<<(row%64);}
};
struct Elimination {
 int n,w,rank=0;vector<W> seen,keep,data;
 Elimination(int n_):n(n_),w((n+63)/64),seen(w),keep(w),data(size_t(n)*2*w){}
 W* basis(int r){return data.data()+size_t(2*w)*r;}
 void subtract(W* x,int p,int word){
  W* v=basis(p); bool neg=x[w+word]&(W(1)<<(p%64));
  // subtract v if x_p=1, add v if x_p=2
  W* c=v+(neg?0:w),*d=v+(neg?w:0);
  for(int i=word;i<w;++i){ W a=x[i], b=x[w+i], a0=~(a|b), c0=~(c[i]|d[i]);
   x[i]=(a&c0)|(a0&c[i])|(b&d[i]); x[w+i]=(b&c0)|(a0&d[i])|(a&c[i]); }
 }
 bool insert(W* x){
  for(int j=0;j<w;++j)while(W z=x[j]|x[w+j]){int i=low(z),p=64*j+i;check(p<n,"pivot outside rows");W b=W(1)<<i;
   if(seen[j]&b)subtract(x,p,j);
   else{W* v=basis(p);bool neg=x[w+j]&b;copy_n(x+(neg?w:0),w,v);copy_n(x+(neg?0:w),w,v+w);seen[j]|=b;++rank;return true;}}
  return false;
 }
 void finish(){for(int j=0;j<w;++j)keep[j]=~seen[j];if(w&&n%64)keep.back()&=(W(1)<<(n%64))-1;}
 void project(W* x,W* y,int yw,int offset){
  for(int j=0;j<w;++j)while(W z=(x[j]|x[w+j])&seen[j])subtract(x,64*j+low(z),j);
  int t=offset;for(int j=0;j<w;++j){int l=pop(keep[j]);if(!l)continue;W a=extract_bits(x[j],keep[j]),b=extract_bits(x[w+j],keep[j]);int i=t/64,s=t%64; y[i]|=a<<s;y[yw+i]|=b<<s;if(s&&s+l>64){y[i+1]|=a>>(64-s);y[yw+i+1]|=b>>(64-s);}t+=l;}
  check(t==offset+n-rank,"quotient length");
 }
};
struct Term{uint32_t par;uint8_t var;uint8_t sign;};
struct Exterior {
 int n,k,G,D;vector<int> weights,len,chr,row;vector<vector<W>> masks;vector<vector<Term>> terms;int C[64][12]{};
 int idx(W w){int i=1,x=0;while(w){int j=low(w);x+=C[j][i++];w&=w-1;}return x;}
 Exterior(int n_,int k_,int G_,vector<int> ws):n(n_),k(k_),G(G_),D(k*(n-k)+1),weights(move(ws)),len(G),masks(k+1),terms(k+1){
  for(int j=0;j<=n;++j){C[j][0]=1;for(int a=1;a<=min(j,k);++a)C[j][a]=(j?C[j-1][a-1]+C[j-1][a]:0);}
  masks[0]={0};for(int a=1;a<=k;++a){W x=(W(1)<<a)-1,limit=W(1)<<n;auto& m=masks[a];auto& ts=terms[a];m.reserve(C[n][a]);ts.reserve(size_t(C[n][a])*a);
   while(x<limit){check(idx(x)==int(m.size()),"colex index");m.push_back(x);int pos=0;for(W t=x;t;t&=t-1,++pos){int j=low(t);ts.push_back({uint32_t(idx(x^(W(1)<<j))),uint8_t(j),uint8_t((a-1-pos)&1)});}W y=x&-x,z=x+y;x=z|(((x^z)/y)>>2);}
  }
  for(W m:masks[k]){int h=0;for(W t=m;t;t&=t-1)h^=weights[low(t)];chr.push_back(h);row.push_back(len[h]++);}
 }
 vector<uint8_t> wedge(vector<vector<int>> const& pts,int omit){vector<uint8_t> v(1,1);int a=0;for(int i=0;i<k;++i)if(i!=omit){++a;vector<uint8_t> u(masks[a].size());auto& t=terms[a];for(size_t j=0;j<u.size();++j){int z=0;for(int b=0;b<a;++b){auto e=t[j*a+b];int c=pts[i][e.var]*v[e.par];z+=e.sign?-c:c;}u[j]=(z%3+3)%3;}v=move(u);}return v;}
 vector<Packed> build(vector<vector<int>> const& pts){vector<Packed> out;for(int l:len)out.emplace_back(l,D);
  auto radial=wedge(pts,-1);for(size_t i=0;i<radial.size();++i)out[chr[i]].put(0,row[i],radial[i]);
  for(int j=0;j<k;++j){auto cof=wedge(pts,j);for(size_t i=0;i<masks[k].size();++i){auto& B=out[chr[i]];int r=row[i];for(int a=0;a<k;++a){auto t=terms[k][i*k+a];if(t.var<k)continue;int v=cof[t.par];if(t.sign&&v)v=3-v;B.put(1+j*(n-k)+t.var-k,r,v);}}}
  return out;
 }
};
int main(int argc,char** argv){try{
 check(argc==2,"input path");ifstream f(argv[1]);int k,n,G,p,ns;f>>k>>n>>G>>p>>ns;check(f.good()&&p==3&&k>=1&&k<=10&&n>k&&n<63&&G>0&&(G&(G-1))==0,"header");vector<int> w(n);for(int& x:w){f>>x;check(x>=0&&x<G,"weight");}
 vector<pair<int,vector<vector<int>>>> seeds;int previous=G;for(int i=0;i<ns;++i){int g;f>>g;check(f.good()&&g>0&&g<=previous&&(g&(g-1))==0,"seed group");previous=g;vector<vector<int>> X(k,vector<int>(n));for(int a=0;a<k;++a)for(int b=0;b<n;++b){f>>X[a][b];check(X[a][b]>=0&&X[a][b]<3,"coordinate");if(b<k)check(X[a][b]==(a==b),"chart");}seeds.emplace_back(g,move(X));}check(!f.fail(),"read seed");
 auto start=chrono::steady_clock::now();auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 Exterior e(n,k,G,w);int M=e.masks[k].size(),D=e.D,lo=M/D,hi=(M+D-1)/D,count=0,si=0,totalrank=0;vector<int> lens=e.len;vector<vector<Elimination>> past;
 while(G){vector<Elimination> b;for(int l:lens)b.emplace_back(l);int before=count;
  while(si<ns&&seeds[si].first==G){auto a=e.build(seeds[si].second);for(auto& old:past){int half=old.size()/2;vector<Packed> v;for(int i=0;i<half;++i)v.emplace_back(old[i].n-old[i].rank+old[i+half].n-old[i+half].rank,D);
    for(int i=0;i<half;++i)for(int j=0;j<D;++j){old[i].project(a[i].at(j),v[i].at(j),v[i].words,0);old[i+half].project(a[i+half].at(j),v[i].at(j),v[i].words,old[i].n-old[i].rank);}a=move(v);}
   check(count+G<=hi,"point count");bool filling=count==lo&&G==1&&lo!=hi;int inc=0;
   for(int i=0;i<G;++i)for(int j=0;j<D;++j){bool ok=b[i].insert(a[i].at(j));if(ok)++inc;else check(filling,"dependent lower prefix");}
   count+=G;totalrank+=inc;++si;if(count==lo)check(totalrank==lo*D,"lower critical rank");if(filling)check(totalrank==M,"upper critical rank");if(count==lo||count==hi)cout<<"RANK "<<count<<" "<<totalrank<<endl;
  }
  for(auto& a:b)a.finish();cout<<"group "<<G<<" points "<<count<<" rank "<<totalrank<<" time "<<elapsed()<<endl;
  if(G==1)break;G/=2;lens.resize(G);for(int i=0;i<G;++i)lens[i]=b[i].n-b[i].rank+b[i+G].n-b[i+G].rank;past.push_back(move(b));
 }
 check(si==ns&&count==hi&&totalrank==M,"final rank/count");cout<<"VERIFIED "<<k<<" "<<n<<" "<<lo<<" "<<hi<<" "<<M<<" seconds "<<elapsed()<<endl;
 }catch(exception const& ex){cerr<<"ERROR "<<ex.what()<<endl;return 1;}}
