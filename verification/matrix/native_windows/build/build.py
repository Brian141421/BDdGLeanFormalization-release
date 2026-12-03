"""Build the pinned nested.cpp with a minimal Windows runtime using clang/lld."""
from pathlib import Path
import hashlib,sys,subprocess
root=Path(__file__).resolve().parent
src=Path(sys.argv[1]) if len(sys.argv)>1 else root/'nested.cpp'
source=src.read_bytes();s=source.decode();print('Original source SHA256:',hashlib.sha256(source).hexdigest())
# Computational code is retained. Adapt only runtime dependencies, entry/exit,
# and run-time guarded hardware PEXT dispatch.
start=s.index('using namespace std;')
s='#include "runtime.hpp"\n'+s[start:]
s=s.replace('if(!v)throw runtime_error(s);','if(!v)fatal(s);')
s=s.replace('#if defined(__BMI2__)\n return _pext_u64(value,mask);\n#else\n',' if(use_bmi2)return pext_hw(value,mask);\n').replace('\n#endif\n}\nstruct Packed','\n}\nstruct Packed')
s=s.replace('masks[0]={0};','masks[0].push_back(0);')
s=s.replace('int main(int argc,char** argv){try{','static int run_nested(int argc,PathChar** argv){\n init_cpu();chrono::init();')
s=s.replace(' }catch(exception const& ex){cerr<<"ERROR "<<ex.what()<<endl;return 1;}}',' return 0;\n}')
assert 'try{' not in s and 'throw ' not in s and '#if defined(__BMI2__)' not in s
s+='''
#ifdef _WIN32
extern "C" { int _fltused=0; }
extern "C" void entry(){int argc=0;PathChar** argv=CommandLineToArgvW(GetCommandLineW(),&argc);if(!argv)fatal("command line");int rc=run_nested(argc,argv);LocalFree(argv);ExitProcess(rc);}
#else
extern "C" int main(int argc,char** argv){return run_nested(argc,argv);}
#endif
'''
(root/'nested_portable.cpp').write_text(s)
subprocess.run(['clang++','-std=c++17','-O3','-fno-exceptions','-fno-rtti','-ffreestanding',str(root/'nested_portable.cpp'),'-o',str(root/'nested_linux')],check=True)
for dll,exports in {'msvcrt':['malloc','free','memcpy','memmove','memset','printf','fflush','fscanf','fclose','_wfopen'],'kernel32':['GetCommandLineW','LocalFree','QueryPerformanceCounter','QueryPerformanceFrequency','ExitProcess'],'shell32':['CommandLineToArgvW']}.items():
    p=root/f'{dll}.def';p.write_text('LIBRARY '+dll+'.dll\nEXPORTS\n'+'\n'.join(exports)+'\n')
    subprocess.run(['lld-link','/lib','/machine:x64','/def:'+str(p),'/out:'+str(root/f'{dll}.lib')],check=True)
subprocess.run(['clang++','--target=x86_64-pc-windows-msvc','-std=c++17','-O3','-fno-exceptions','-fno-rtti','-ffreestanding','-fno-stack-protector','-mno-stack-arg-probe','-c',str(root/'nested_portable.cpp'),'-o',str(root/'nested.obj')],check=True)
subprocess.run(['lld-link','/machine:x64','/entry:entry','/subsystem:console','/nodefaultlib','/dynamicbase','/nxcompat','/stack:8388608,8388608','/out:'+str(root/'nested.exe'),str(root/'nested.obj'),*[str(root/f'{d}.lib') for d in ['msvcrt','kernel32','shell32']]],check=True)
print('Windows executable SHA256:',hashlib.sha256((root/'nested.exe').read_bytes()).hexdigest())
