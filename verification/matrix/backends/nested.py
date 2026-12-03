"""Nested sign orbit rank verification over GF(3).
Native backend uses bit-packed exact elimination from the historical archive.
Portable fallback implements the same character decomposition with Python ints.
"""
import json,math,os,re,shutil,subprocess,sys,time
from pathlib import Path
from hashlib import sha256
from .binding import require,chart


def verify_header(data, orders):
    n,k,G,p=(data[x] for x in ('n','k','initial_group','p'));M=math.comb(n,k);D=k*(n-k)+1
    lo=M//D;hi=(M+D-1)//D;ws=data['weights'];seeds=data['accepted']
    require(p==3 and 1<=k<=10 and k<n<63 and G>0 and not G&(G-1),'nested header');require(len(ws)==n and all(type(w) is int and 0<=w<G for w in ws),'sign weights')
    previous=G;count=0;boundaries=set()
    for z in seeds:
        g=z['group'];require(type(g) is int and 0<g<=previous and not g&(g-1),'nested subgroup order');previous=g
        chart(z['rows'],k,n,p);count+=g;boundaries.add(count)
    require(count==hi and {lo,hi}<=boundaries and set(orders)<={lo,hi},'nested prefix boundaries')
    return n,k,G,p,M,D,lo,hi


def compile_native(source,cache,compiler='g++'):
    exe_path=shutil.which(compiler)
    if exe_path is None:
        raise RuntimeError(f'C++ compiler {compiler!r} not found (use --nested-engine python or install a 64-bit GCC/Clang).')
    version=subprocess.run([exe_path,'--version'],capture_output=True,check=True).stdout
    # Compile locally for the actual CPU; source has a portable non-BMI2 path.
    flags=['-std=c++17','-O3','-march=native']
    if os.name=='nt':flags+=['-static-libgcc','-static-libstdc++']
    ident=sha256(source.read_bytes()+version+str(flags).encode()+sys.platform.encode()).hexdigest()
    folder=cache/ident;folder.mkdir(parents=True,exist_ok=True);target=folder/('nested.exe' if os.name=='nt' else 'nested')
    meta=folder/'sha256.txt'
    if target.is_file() and meta.is_file() and sha256(target.read_bytes()).hexdigest()==meta.read_text().strip():return target.resolve()
    temp=folder/('nested.build.exe' if os.name=='nt' else 'nested.build')
    print('Compiling the bundled native GF(3) verifier...',flush=True)
    subprocess.run([exe_path,*flags,str(source),'-o',str(temp)],check=True)
    os.replace(temp,target);meta.write_text(sha256(target.read_bytes()).hexdigest()+'\n');return target.resolve()


def verify_native(data,orders,exe,work):
    n,k,G,p,M,D,lo,hi=verify_header(data,orders);work.mkdir(parents=True,exist_ok=True);f=work/'native_input.txt'
    with f.open('w',encoding='ascii') as out:
        print(k,n,G,p,len(data['accepted']),file=out);print(*data['weights'],file=out)
        for z in data['accepted']:
            print(z['group'],file=out)
            for row in z['rows']:print(*row,file=out)
    proc=subprocess.Popen([str(exe),str(f)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8',errors='replace',bufsize=1)
    got={};final=None
    try:
        for line in proc.stdout:
            print('  '+line.rstrip(),flush=True)
            m=re.fullmatch(r'RANK (\d+) (\d+)',line.strip())
            if m:
                r,rank=map(int,m.groups());require(r not in got,'duplicate native rank marker');got[r]=rank
            m=re.fullmatch(r'VERIFIED (\d+) (\d+) (\d+) (\d+) (\d+) seconds [0-9.eE+\-]+',line.strip())
            if m:final=tuple(map(int,m.groups()))
        code=proc.wait();require(code==0 and final==(k,n,lo,hi,M) and got=={lo:lo*D,hi:M},'native nested verifier rejected source')
    finally:
        if proc.poll() is None:proc.kill();proc.wait()
    return {r:got[r] for r in orders}


def add(a,b,c,d):
    """Disjoint bitplanes for residues 1 and 2, addition modulo 3."""
    a0=~(a|b);c0=~(c|d)
    return (a&c0)|(a0&c)|(b&d), (b&c0)|(a0&d)|(a&c)


class Elim:
    def __init__(self,n):self.n=n;self.piv={};self.seen=0;self.keep=None
    def subtract(self,a,b,i):
        c,d=self.piv[i]
        if not (b>>i)&1:c,d=d,c
        return add(a,b,c,d)
    def insert(self,a,b):
        while a|b:
            z=(a|b)&-(a|b);i=z.bit_length()-1
            require(i<self.n,'ternary pivot out of range')
            if i in self.piv:a,b=self.subtract(a,b,i)
            else:
                if b&z:a,b=b,a
                self.piv[i]=(a,b);self.seen|=z;return 1
        return 0
    def finish(self):
        import numpy as np
        self.keep=np.array([i for i in range(self.n) if not self.seen>>i&1],dtype=np.int64)
    def project(self,a,b):
        import numpy as np
        z=(a|b)&self.seen
        while z:
            i=(z&-z).bit_length()-1;a,b=self.subtract(a,b,i);z=(a|b)&self.seen
        # Convert only the nonpivot rows back to densely packed bitplanes.
        if not len(self.keep):return 0,0
        width=(self.n+7)//8
        def compress(x):
            raw=np.frombuffer(x.to_bytes(width,'little'),dtype=np.uint8)
            bits=np.unpackbits(raw,bitorder='little')[self.keep]
            return int.from_bytes(np.packbits(bits,bitorder='little').tobytes(),'little')
        return compress(a),compress(b)


def verify_python(data,orders):
    """Exact fallback: deliberately slower than the native backend."""
    import numpy as np
    from .cyclic import Exterior
    n,k,G,p,M,D,lo,hi=verify_header(data,orders);G0=G;seeds=data['accepted'];ws=np.array(data['weights'],dtype=np.int64)
    ext=Exterior(n,k);chars=np.bitwise_xor.reduce(ws[ext.subsets[k]],axis=1);ids=[np.flatnonzero(chars==chi) for chi in range(G0)]
    lens=[len(idx) for idx in ids];past=[];si=count=total=0;got={}
    def packed(A):
        one=np.packbits((A==1).T,axis=1,bitorder='little');two=np.packbits((A==2).T,axis=1,bitorder='little')
        return [(int.from_bytes(a.tobytes(),'little'),int.from_bytes(b.tobytes(),'little')) for a,b in zip(one,two)]
    while G:
        b=[Elim(l) for l in lens]
        while si<len(seeds) and seeds[si]['group']==G:
            tick=time.monotonic();seed=seeds[si]['rows'];cof=ext.cofactors(seed,3)
            blocks=[packed(ext.tangent_block([cof],idx,3)) for idx in ids]
            for old in past:
                half=len(old)//2;new=[]
                for i in range(half):
                    left=old[i];right=old[i+half];shift=left.n-len(left.piv);row=[]
                    for v,w in zip(blocks[i],blocks[i+half]):
                        a1,b1=left.project(*v);a2,b2=right.project(*w);row.append((a1|(a2<<shift),b1|(b2<<shift)))
                    new.append(row)
                blocks=new
            inc=0;filling=count==lo and G==1 and lo!=hi
            require(len(blocks)==G,'nested blocks')
            for i,cols in enumerate(blocks):
                require(len(cols)==D,'nested block columns')
                for a,c in cols:
                    ok=b[i].insert(a,c);inc+=ok;require(ok or filling,'dependent lower prefix')
            count+=G;si+=1;total+=inc;require(count<=hi,'nested point count')
            if count in (lo,hi):
                require(total==min(M,count*D),'nested critical rank');got[count]=total
            print('  nested python group',G,'seed',si,'/',len(seeds),'points',count,'rank',total,'seconds',round(time.monotonic()-tick,2),flush=True)
        for x in b:x.finish()
        if G==1:break
        G//=2;lens=[b[i].n-len(b[i].piv)+b[i+G].n-len(b[i+G].piv) for i in range(G)];past.append(b)
    require(si==len(seeds) and count==hi and total==M and got=={lo:lo*D,hi:M},'nested final rank');return {r:got[r] for r in orders}
