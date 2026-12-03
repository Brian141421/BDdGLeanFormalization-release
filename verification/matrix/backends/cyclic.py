"""Exact cyclic-character decomposition and residual quotient elimination.
Derived from the independent historical verifier; no reported ranks or pivots used.
Uses FLINT when available, otherwise exact NumPy integer row operations.
"""
import hashlib,itertools,json,math,os,time
from pathlib import Path
import numpy as np
from .binding import require,chart


def atomic_bytes(path, data):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+f'.{os.getpid()}.tmp')
    with tmp.open('wb') as f:f.write(data);f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)


def atomic_json(path, obj):atomic_bytes(path,(json.dumps(obj,sort_keys=True,indent=2)+'\n').encode())


class Exterior:
    def __init__(self,n,k):
        self.n,self.k=n,k;self.subsets={0:np.empty((1,0),dtype=np.int32)};self.remove={}
        # Increasing colexicographic row order (combinatorial number system).
        for d in range(1,k+1):
            tuples=list(itertools.combinations(range(n),d));tuples.sort(key=lambda t:t[::-1]);I=np.asarray(tuples,dtype=np.int32)
            self.subsets[d]=I;removed=np.zeros((len(I),d),dtype=np.int64)
            for j in range(d):
                for pos in range(d-1):
                    table=np.array([math.comb(x,pos+1) for x in range(n)],dtype=np.int64)
                    removed[:,j]+=table[I[:,pos+(pos>=j)]]
            self.remove[d]=removed
    def wedge(self,rows,p):
        value=np.ones(1,dtype=np.int64)
        for d,v in enumerate(rows,1):
            I,removed=self.subsets[d],self.remove[d];v=np.asarray(v,dtype=np.int64);out=np.zeros(len(I),dtype=np.int64)
            for j in range(d):out+=(1 if (d-1-j)%2==0 else -1)*value[removed[:,j]]*v[I[:,j]]
            value=out%p
        return value
    def cofactors(self,rows,p):
        rows=np.asarray(rows,dtype=np.int64);cof=np.array([self.wedge(np.delete(rows,j,axis=0),p) for j in range(self.k)])
        I,rem=self.subsets[self.k],self.remove[self.k];radial=np.zeros(len(I),dtype=np.int64)
        for j in range(self.k):radial+=(1 if (self.k-1-j)%2==0 else -1)*cof[-1,rem[:,j]]*rows[-1,I[:,j]]
        return cof,radial%p
    def tangent_block(self, data, idx, p):
        n,k=self.n,self.k;D=k*(n-k)+1
        dtype=np.uint8 if p<=256 else np.uint16
        block=np.zeros((len(idx),len(data)*D),dtype=dtype);I=self.subsets[k][idx];rem=self.remove[k][idx]
        positions=[]
        for j in range(k):
            rr=np.flatnonzero(I[:,j]>=k);positions.append((rr,I[rr,j]-k,rem[rr,j],1 if (k-1-j)%2==0 else -1))
        for a,(cofac,radial) in enumerate(data):
            offset=a*D;block[:,offset]=radial[idx]
            for omitted in range(k):
                for rr,outside,previous,sign in positions:block[rr,offset+1+omitted*(n-k)+outside]=(sign*cofac[omitted,previous])%p
        return block


def verify_orbit_coordinates(co):
    n,k,p=co['n'],co['k'],co['p'];N=co.get('group_order',n);zeta=co['zeta'];weights=co.get('weights',list(range(n)))
    require(N==n and p>=2 and all(p%d for d in range(2,math.isqrt(p)+1)) and N%p!=0,'cyclic group field')
    require(pow(zeta,N,p)==1 and all(pow(zeta,d,p)!=1 for d in range(1,N) if N%d==0),'primitive root')
    require(len(weights)==n and all(type(w) is int and 0<=w<N for w in weights),'cyclic weights')
    seeds,general,orbits=co['seeds'],co['general_points'],co['explicit_orbits']
    require(len(seeds)==co['orbit_count']==len(orbits) and len(general)==co['general_count'],'cyclic counts')
    for f in seeds+general:chart(f,k,n,p)
    for seed,orbit in zip(seeds,orbits):
        require(len(orbit)==N,'cyclic orbit length')
        for t,point in enumerate(orbit):
            expected=[[seed[i][j]*pow(zeta,(t*(weights[j]-weights[i]))%N,p)%p for j in range(n)] for i in range(k)]
            require(point==expected,'explicit orbit coordinate mismatch')
    require(k*(p-1)**2<2**63 and p<32768,'integer arithmetic bounds')
    return n,k,p,N,np.array(weights,dtype=np.int64)


def eliminate_numpy(A,C,p):
    """Row-reduce only columns of A in [A|C]; residual rows are a quotient.
    All intermediates are bounded by p^2 in signed int64, no rounding.
    """
    nr,nc=A.shape;require(C.shape[0]==nr,'quotient row mismatch')
    if nc==0:return 0,C.copy()
    mat=np.concatenate((A,C),axis=1).astype(np.int64);r=0
    for col in range(nc):
        candidates=np.flatnonzero(mat[r:,col]);
        if not len(candidates):continue
        piv=r+int(candidates[0]);mat[[r,piv]]=mat[[piv,r]]
        mat[r,col:]=(mat[r,col:]*pow(int(mat[r,col]),-1,p))%p
        # Chunk the updates to bound temporary allocation.
        for start in range(r+1,nr,128):
            end=min(start+128,nr);mult=mat[start:end,col].copy();nz=np.flatnonzero(mult)
            if len(nz):
                rows=start+nz;mat[rows,col:]=(mat[rows,col:]-mult[nz,None]*mat[r,col:])%p
        r+=1
        if r==nr:break
    require(not np.any(mat[r:,:nc]),'elimination residual is not zero')
    return r,mat[r:,nc:].astype(C.dtype,copy=False)


def select_engine(name):
    if name not in ('auto','flint','numpy'):raise ValueError('unknown cyclic engine')
    if name!='numpy':
        try:import flint;return 'flint',flint
        except ImportError:
            if name=='flint':raise RuntimeError('Install python-flint: python -m pip install python-flint')
    return 'numpy',None


def fm(flint,a,p):
    return flint.nmod_mat(a.shape[0],a.shape[1],a.ravel().tolist(),p)


def quotient(A,C,p,engine,flint):
    if A.shape[1]==0:return 0,C.copy()
    if engine=='numpy':return eliminate_numpy(A,C,p)
    a=fm(flint,A,p);X,nullity=a.transpose().nullspace();rank=A.shape[0]-nullity
    if nullity==0:return rank,np.empty((0,C.shape[1]),dtype=C.dtype)
    Q=flint.nmod_mat(nullity,A.shape[0],[int(X[j,i]) for i in range(nullity) for j in range(A.shape[0])],p)
    require(Q.rank()==nullity and all(int(v)==0 for v in (Q*a).entries()),'left nullspace verification')
    if C.shape[1]==0:return rank,np.empty((nullity,0),dtype=C.dtype)
    R=Q*fm(flint,C,p)
    return rank,np.fromiter((int(v) for v in R.entries()),dtype=C.dtype,count=nullity*C.shape[1]).reshape(nullity,C.shape[1])


def rank_matrix(A,p,engine,flint):
    if min(A.shape)==0:return 0
    if engine=='flint':return int(fm(flint,A,p).rank())
    return eliminate_numpy(A,np.empty((A.shape[0],0),dtype=A.dtype),p)[0]


def cached_block(cache,chi,signature,rows,cols,p):
    meta=cache/f'chi_{chi:03d}.json';path=cache/f'chi_{chi:03d}.npy'
    try:
        m=json.loads(meta.read_bytes());raw=path.read_bytes()
        require(m['signature']==signature and m['chi']==chi and m['rows']==rows and m['sha256']==hashlib.sha256(raw).hexdigest(),'stale/corrupt cyclic cache')
        r=m['rank'];require(type(r) is int and 0<=r<=rows,'invalid cached rank')
        arr=np.load(path,allow_pickle=False);require(arr.shape==(rows-r,cols) and arr.dtype in (np.uint8,np.uint16) and not np.any(arr>=p),'invalid cached quotient')
        return r,arr
    except (OSError,ValueError,TypeError,KeyError,EOFError):return None


def save_block(cache,chi,signature,rows,rank,arr):
    cache.mkdir(parents=True,exist_ok=True);path=cache/f'chi_{chi:03d}.npy';tmp=path.with_suffix(f'.{os.getpid()}.tmp')
    with tmp.open('wb') as f:np.save(f,arr,allow_pickle=False);f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)
    atomic_json(cache/f'chi_{chi:03d}.json',{'signature':signature,'chi':chi,'rows':rows,'rank':rank,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()})


def verify(co,orders,cache,signature,engine_name='auto',threads=1):
    n,k,p,N,weights=verify_orbit_coordinates(co);engine,flint=select_engine(engine_name)
    if flint:flint.ctx.threads=threads
    print('  cyclic engine',engine,'n,k,p,characters',n,k,p,N,flush=True)
    ext=Exterior(n,k);D=k*(n-k)+1;M=math.comb(n,k);m=len(co['seeds']);t=max(orders)-N*m
    require(0<=t<=len(co['general_points']) and all(0<=r-N*m<=t for r in orders),'cyclic required prefix')
    chars=np.sum(weights[ext.subsets[k]],axis=1)%N
    parts=[];orbit_rank=0;seed_data=gen_data=None
    signature=signature+'|'+engine
    for chi in range(N):
        tick=time.monotonic();idx=np.flatnonzero(chars==chi)
        cached=cached_block(cache,chi,signature,len(idx),t*D,p)
        if cached is None:
            if seed_data is None:
                seed_data=[ext.cofactors(point,p) for point in co['seeds']];gen_data=[ext.cofactors(point,p) for point in co['general_points'][:t]]
            A=ext.tangent_block(seed_data,idx,p);C=ext.tangent_block(gen_data,idx,p);rank,R=quotient(A,C,p,engine,flint)
            require(0<=rank<=min(len(idx),m*D) and R.shape==(len(idx)-rank,t*D),'cyclic quotient dimensions')
            save_block(cache,chi,signature,len(idx),rank,R)
            print('  character',chi,'/',N,'rank',rank,'residual',len(idx)-rank,'seconds',round(time.monotonic()-tick,2),flush=True)
        else:
            rank,R=cached;require(rank<=m*D,'cached orbit rank too large');print('  character',chi,'/',N,'resumed',flush=True)
        orbit_rank+=rank;parts.append(R)
    residual=np.vstack(parts);require(residual.shape==(M-orbit_rank,t*D),'cyclic residual census')
    ranks={}
    for r in sorted(set(orders)):
        rr=rank_matrix(residual[:,:(r-N*m)*D],p,engine,flint);ranks[r]=orbit_rank+rr
        print('  cyclic prefix',r,'orbit rank',orbit_rank,'quotient rank',rr,'total',ranks[r],flush=True)
    return ranks
