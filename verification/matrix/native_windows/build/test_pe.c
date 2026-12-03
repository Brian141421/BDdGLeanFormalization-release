// Test-only loader: execute x64 PE machine code on Linux, using ABI-compatible
// stubs for the small set of Windows system DLL imports. Not a Windows emulator.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#include <errno.h>
#define MS __attribute__((ms_abi))
static uint16_t *widepath;
static uint16_t name[]={ 'n','e','s','t','e','d','.','e','x','e',0};
static uint16_t *argv_ms[3];
static MS uint16_t* getcommand(void){return name;}
static MS uint16_t** commandargv(const uint16_t* s,int* n){(void)s;*n=2;return argv_ms;}
static MS void* localfree(void* p){(void)p;return NULL;}
static MS int counter(long long* n){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);*n=(long long)t.tv_sec*1000000000+t.tv_nsec;return 1;}
static MS int freq(long long* n){*n=1000000000;return 1;}
static MS __attribute__((noreturn)) void exitproc(unsigned n){exit(n);}
static MS FILE* wfopen(const uint16_t* name_,const uint16_t* mode){(void)mode;size_t n=0;while(name_[n])++n;char* s=malloc(n+1);for(size_t i=0;i<n;++i)s[i]=(char)name_[i];s[n]=0;FILE* f=fopen(s,"rb");free(s);return f;}
static MS void* alloc(size_t n){return malloc(n);}
static MS void dealloc(void* p){free(p);}
static MS void* copy(void* a,const void* b,size_t n){return memcpy(a,b,n);}
static MS void* mov(void* a,const void* b,size_t n){return memmove(a,b,n);}
static MS void* set(void* a,int c,size_t n){return memset(a,c,n);}
static MS int scan(FILE* f,const char* s,int* x){return fscanf(f,s,x);}
static MS int closef(FILE* f){return fclose(f);}
static MS int flush(FILE* f){return fflush(f);}
static MS int print(const char* fmt,uint64_t val){
 if(!strcmp(fmt,"%d"))return printf(fmt,(int)val);
 if(!strcmp(fmt,"%.9g")){double d;memcpy(&d,&val,8);return printf(fmt,d);}
 if(!strcmp(fmt,"%s")||!strcmp(fmt,"ERROR %s\n"))return printf(fmt,(char*)(uintptr_t)val);
 if(!strcmp(fmt,"\n"))return printf("\n");
 fprintf(stderr,"unhandled printf format %s\n",fmt);exit(99);
}
static void* resolve(const char* name_){
#define RES(s,fn) if(!strcmp(name_,s))return (void*)fn
 RES("malloc",alloc);RES("free",dealloc);RES("memcpy",copy);RES("memmove",mov);RES("memset",set);RES("fscanf",scan);RES("printf",print);RES("fclose",closef);RES("fflush",flush);RES("_wfopen",wfopen);RES("GetCommandLineW",getcommand);RES("CommandLineToArgvW",commandargv);RES("LocalFree",localfree);RES("QueryPerformanceCounter",counter);RES("QueryPerformanceFrequency",freq);RES("ExitProcess",exitproc);
#undef RES
 fprintf(stderr,"unknown import %s\n",name_);exit(98);
}
static uint16_t u16(const unsigned char* p){uint16_t x;memcpy(&x,p,2);return x;}
static uint32_t u32(const unsigned char* p){uint32_t x;memcpy(&x,p,4);return x;}
static uint64_t u64(const unsigned char* p){uint64_t x;memcpy(&x,p,8);return x;}
static void die(const char* s){fprintf(stderr,"PE test loader: %s\n",s);exit(97);}
int main(int argc,char** argv){
 if(argc!=3)die("usage: test_pe nested.exe input.txt");
 size_t n=strlen(argv[2]);widepath=calloc(n+1,sizeof(uint16_t));for(size_t i=0;i<n;++i)widepath[i]=(unsigned char)argv[2][i];argv_ms[0]=name;argv_ms[1]=widepath;
 FILE* f=fopen(argv[1],"rb");if(!f)die("open exe");fseek(f,0,SEEK_END);size_t len=ftell(f);rewind(f);unsigned char* buf=malloc(len);if(fread(buf,1,len,f)!=len)die("read exe");fclose(f);
 if(len<0x40||u16(buf)!=0x5a4d)die("not MZ");uint32_t pe=u32(buf+0x3c);if(pe+0x108>len||u32(buf+pe)!=0x4550||u16(buf+pe+4)!=0x8664)die("not x64 PE");
 uint16_t ns=u16(buf+pe+6),optsize=u16(buf+pe+20);const unsigned char* opt=buf+pe+24;if(u16(opt)!=0x20b)die("not PE32+");uint32_t entry=u32(opt+16),size=u32(opt+56),headers=u32(opt+60);uint64_t base=u64(opt+24);uint32_t imrva=u32(opt+120);if(!size||headers>len||headers>size||entry>=size)die("invalid size");
 unsigned char* mem=mmap((void*)(uintptr_t)base,size,PROT_READ|PROT_WRITE|PROT_EXEC,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE,-1,0);if(mem==MAP_FAILED){perror("mmap");return 96;}
 memcpy(mem,buf,headers);const unsigned char* sec=opt+optsize;for(unsigned i=0;i<ns;++i,sec+=40){uint32_t va=u32(sec+12),rs=u32(sec+16),ro=u32(sec+20);if((uint64_t)va+rs>size||(uint64_t)ro+rs>len)die("invalid section");memcpy(mem+va,buf+ro,rs);}
 for(unsigned char* d=mem+imrva;u32(d+12);d+=20){uint32_t names=u32(d),iat=u32(d+16);if(!names)names=iat;for(unsigned i=0;;++i){uint64_t thunk=u64(mem+names+8*i);if(!thunk)break;if(thunk>>63)die("ordinal import");void* p=resolve((char*)mem+thunk+2);memcpy(mem+iat+8*i,&p,8);}}
 free(buf);fflush(stdout);typedef void (MS *entry_fn)(void);((entry_fn)(mem+entry))();die("entry unexpectedly returned");
}
