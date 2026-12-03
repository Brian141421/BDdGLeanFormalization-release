// Minimal freestanding runtime for the unchanged nested rank algorithm.
// On Windows, use only system DLLs, not an installed compiler or C++ runtime.
#pragma once
using size_t = decltype(sizeof(0));
using uint8_t = unsigned char;
using uint32_t = unsigned int;
using uint64_t = unsigned long long;
using W = uint64_t;
#ifdef _WIN32
using PathChar = wchar_t;
#define IMPORT __declspec(dllimport)
#define CALL __stdcall
#else
using PathChar = char;
#define IMPORT
#define CALL
#endif
struct BddFile;
extern "C" {
IMPORT void* malloc(size_t);
IMPORT void free(void*);
IMPORT void* memcpy(void*, const void*, size_t);
IMPORT void* memmove(void*, const void*, size_t);
IMPORT void* memset(void*, int, size_t);
IMPORT int printf(const char*, ...);
IMPORT int fflush(BddFile*);
IMPORT int fscanf(BddFile*,const char*, ...);
IMPORT int fclose(BddFile*);
#ifdef _WIN32
IMPORT BddFile* _wfopen(const wchar_t*,const wchar_t*);
IMPORT wchar_t* CALL GetCommandLineW();
IMPORT wchar_t** CALL CommandLineToArgvW(const wchar_t*,int*);
IMPORT void* CALL LocalFree(void*);
IMPORT int CALL QueryPerformanceCounter(long long*);
IMPORT int CALL QueryPerformanceFrequency(long long*);
IMPORT __declspec(noreturn) void CALL ExitProcess(unsigned int);
#else
BddFile* fopen(const char*,const char*);
struct BddTimespec { long tv_sec, tv_nsec; };
int clock_gettime(int,BddTimespec*);
[[noreturn]] void exit(int);
#endif
}
[[noreturn]] static void fatal(const char* msg) {
 printf("ERROR %s\n", msg); fflush(nullptr);
#ifdef _WIN32
 ExitProcess(1);
#else
 exit(1);
#endif
}
inline void* operator new(size_t,void* p) noexcept {return p;}
namespace std {
 template<class T> constexpr T&& move(T& v) noexcept { return static_cast<T&&>(v); }
 template<class T> constexpr T&& move(T&& v) noexcept { return static_cast<T&&>(v); }
 template<class T> constexpr T min(T a,T b){ return a<b?a:b; }
 template<class T> void copy_n(const T* in,size_t n,T* out){ if(n)memcpy(out,in,n*sizeof(T)); }
 template<class T,class U> struct pair {
  T first; U second;
  pair(const T& a,U&& b):first(a),second(move(b)){}
 };
 template<class T> class vector {
  T* p=nullptr; size_t len=0,cap=0;
  static T* allocate(size_t n) {
   if(n==0)return nullptr;
   if(n>(size_t(-1)/sizeof(T)))fatal("allocation size overflow");
   T* x=static_cast<T*>(malloc(n*sizeof(T)));if(!x)fatal("out of memory");return x;
  }
  void clear(){if constexpr (!__is_trivially_destructible(T))for(size_t i=0;i<len;++i)p[i].~T();len=0;}
  void destroy(){clear();free(p);p=nullptr;cap=0;}
  void ensure(){if(len==cap){if(cap>size_t(-1)/2)fatal("vector capacity overflow");reserve(cap?cap*2:1);}}
 public:
  vector()=default;
  explicit vector(size_t n):p(allocate(n)),len(n),cap(n) {
   if constexpr (__is_trivially_constructible(T)&&__is_trivially_copyable(T)) {if(n)memset(p,0,n*sizeof(T));}
   else for(size_t i=0;i<n;++i)new(p+i)T();
  }
  vector(size_t n,const T& a):p(allocate(n)),len(n),cap(n){for(size_t i=0;i<n;++i)new(p+i)T(a);}
  vector(const vector& o):p(allocate(o.len)),len(o.len),cap(o.len){
   if constexpr(__is_trivially_copyable(T)){if(len)memcpy(p,o.p,len*sizeof(T));}
   else for(size_t i=0;i<len;++i)new(p+i)T(o.p[i]);
  }
  vector(vector&& o) noexcept:p(o.p),len(o.len),cap(o.cap){o.p=nullptr;o.len=o.cap=0;}
  vector& operator=(vector&& o) noexcept {if(this!=&o){destroy();p=o.p;len=o.len;cap=o.cap;o.p=nullptr;o.len=o.cap=0;}return *this;}
  vector& operator=(const vector& o){if(this!=&o){vector tmp(o);*this=move(tmp);}return *this;}
  ~vector(){destroy();}
  void reserve(size_t n){if(n<=cap)return;T* x=allocate(n);
   if constexpr(__is_trivially_copyable(T)){if(len)memcpy(x,p,len*sizeof(T));}
   else for(size_t i=0;i<len;++i){new(x+i)T(move(p[i]));p[i].~T();}
   free(p);p=x;cap=n;
  }
  void resize(size_t n){if(n<len){if constexpr(!__is_trivially_destructible(T))for(size_t i=n;i<len;++i)p[i].~T();len=n;return;}reserve(n);for(size_t i=len;i<n;++i)new(p+i)T();len=n;}
  void push_back(const T& x){ensure();new(p+len)T(x);++len;}
  void push_back(T&& x){ensure();new(p+len)T(move(x));++len;}
  template<class... A> T& emplace_back(A&&... args){ensure();new(p+len)T(static_cast<A&&>(args)...);return p[len++];}
  size_t size()const{return len;}
  T* data(){return p;}
  const T* data()const{return p;}
  T* begin(){return p;} T* end(){return len?p+len:p;}
  const T* begin()const{return p;} const T* end()const{return len?p+len:p;}
  T& operator[](size_t i){return p[i];}const T& operator[](size_t i)const{return p[i];}
  T& back(){return p[len-1];}
 };
 struct ifstream {
  BddFile* f;bool bad;
  explicit ifstream(const PathChar* s):f(
#ifdef _WIN32
   _wfopen(s,L"rb")
#else
   fopen(s,"rb")
#endif
  ),bad(!f){}
  ~ifstream(){if(f)fclose(f);}
  ifstream& operator>>(int& x){if(!f||fscanf(f,"%d",&x)!=1)bad=true;return *this;}
  bool good()const{return !bad;}bool fail()const{return bad;}
 };
 struct Endl{}; constexpr Endl endl{};
 struct Stream {
  Stream& operator<<(const char* s){printf("%s",s);return *this;}
  Stream& operator<<(int v){printf("%d",v);return *this;}
  Stream& operator<<(double v){printf("%.9g",v);return *this;}
  Stream& operator<<(Endl){printf("\n");fflush(nullptr);return *this;}
 };
 static Stream cout, cerr;
 namespace chrono {
  static double seconds_per_tick=0;
  static void init(){
#ifdef _WIN32
   long long f=0;if(!QueryPerformanceFrequency(&f)||f<=0)fatal("performance clock unavailable");seconds_per_tick=1.0/double(f);
#else
   seconds_per_tick=1e-9;
#endif
  }
  struct steady_clock { static long long now(){
#ifdef _WIN32
   long long x=0;if(!QueryPerformanceCounter(&x))fatal("performance clock failed");return x;
#else
   BddTimespec t;if(clock_gettime(1,&t))fatal("performance clock failed");return (long long)t.tv_sec*1000000000+t.tv_nsec;
#endif
  }};
  template<class T> struct duration{long long ticks;explicit duration(long long t):ticks(t){} T count(){return T(ticks)*seconds_per_tick;}};
 }
}
// Hardware PEXT is an optimization only. The portable fallback is identical
// to the original source. CPUID guards all calls to the hardware variant.
static bool use_bmi2=false;
static void init_cpu(){unsigned a,b,c,d;__asm__ volatile("cpuid":"=a"(a),"=b"(b),"=c"(c),"=d"(d):"a"(0u),"c"(0u));
 if(a>=7){__asm__ volatile("cpuid":"=a"(a),"=b"(b),"=c"(c),"=d"(d):"a"(7u),"c"(0u));use_bmi2=(b&(1u<<8))!=0;}}
__attribute__((target("bmi2"),noinline)) static W pext_hw(W x,W m){return __builtin_ia32_pext_di(x,m);}
