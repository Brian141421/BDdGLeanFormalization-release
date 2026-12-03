#!/usr/bin/env python3
"""Quick independent mathematical and integrity controls; no production state touched."""
import itertools,json,math,random,shutil,subprocess,sys,tempfile
from pathlib import Path
import numpy as np
from backends import binding as b,cyclic,nested,binary,original
from verify_bdd import ROOT,INPUTS,make_jobs,checked_result,job_signature,code_fingerprint,SCHEMA


def require(ok,msg):
    if not ok:raise RuntimeError(msg)


def det(rows,cols,p):
    k=len(rows);ans=0
    for perm in itertools.permutations(range(k)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(k) for j in range(i+1,k));v=sign
        for i,j in enumerate(perm):v*=rows[i][cols[j]]
        ans+=v
    return ans%p


def dense_graph(frames,n,k,p):
    """Independent permutation determinants, with literal row replacement."""
    coords=list(itertools.combinations(range(n),k));cols=[]
    for frame in frames:
        cols.append([det(frame,S,p) for S in coords])
        for i in range(k):
            for j in range(k,n):
                changed=[list(row) for row in frame];changed[i]=[int(t==j) for t in range(n)]
                cols.append([det(changed,S,p) for S in coords])
    return np.array(cols,dtype=np.int64).T


def slow_rank(A,p):
    """Independent scalar field elimination on small test matrices."""
    a=A.tolist();n,m=A.shape;r=0
    for j in range(m):
        q=next((i for i in range(r,n) if a[i][j]%p),None)
        if q is None:continue
        a[r],a[q]=a[q],a[r];inv=pow(a[r][j]%p,-1,p);a[r]=[(v*inv)%p for v in a[r]]
        for i in range(r+1,n):
            x=a[i][j]%p
            if x:a[i]=[(u-x*v)%p for u,v in zip(a[i],a[r])]
        r+=1
        if r==n:break
    return r


def main():
    orig,arc,seeds,bindings=b.validate(INPUTS);jobs=make_jobs(orig,arc,seeds);require(len(bindings)==32,'data binding');print('PASS: all 387 exact premises and 32 pinned Git data blobs')
    rng=random.Random(38491)
    for p in (2,3,7,11):
        for k in (2,3,4):
            n=k+3;ext=cyclic.Exterior(n,k);rows=[[rng.randrange(p) for _ in range(n)] for _ in range(k)]
            v=ext.wedge(rows,p);expected=[det(rows,S,p) for S in ext.subsets[k]];require(np.array_equal(v,expected),'exterior coefficients differ from determinant')
            A=np.array([[rng.randrange(p) for _ in range(7)] for _ in range(9)],dtype=np.uint8);C=np.array([[rng.randrange(p) for _ in range(4)] for _ in range(9)],dtype=np.uint8)
            r,R=cyclic.eliminate_numpy(A,C,p);require(r==slow_rank(A,p),'first matrix rank');require(r+slow_rank(R,p)==slow_rank(np.concatenate((A,C),axis=1),p),'quotient rank mismatch')
    for x,y in itertools.product(range(3),repeat=2):
        a,bb,c,d=int(x==1),int(x==2),int(y==1),int(y==2);z,w=nested.add(a,bb,c,d);require(z+2*w==(x+y)%3,'ternary bitplane addition')
    print('PASS: exterior determinant, quotient, ternary bitplane controls')
    # Tiny sign orbit with two complementary graphs, verified by expansion.
    data={'n':6,'k':3,'p':3,'initial_group':2,'weights':[0,0,0,1,1,1],
          'accepted':[{'group':2,'rows':[[1,0,0,1,0,0],[0,1,0,0,1,0],[0,0,1,0,0,1]]}]}
    seed=data['accepted'][0]['rows'];frames=[[[v*((-1)**((g&(data['weights'][i]^data['weights'][j])).bit_count()))%3 for j,v in enumerate(row)] for i,row in enumerate(seed)] for g in range(2)]
    expanded=slow_rank(dense_graph(frames,6,3,3),3);require(expanded==20,'tiny expanded sign orbit');require(nested.verify_python(data,[2])=={2:expanded},'nested Python control')
    with tempfile.TemporaryDirectory(prefix='bdd_selftest_') as td:
        d=Path(td)
        if shutil.which('g++'):
            exe=nested.compile_native(ROOT/'backends/nested.cpp',d/'native');require(nested.verify_native(data,[2],exe,d/'work')=={2:expanded},'native nested vs expanded');print('PASS: native GF(3) against full expanded matrix')
        else:print('SKIP: g++ unavailable; Python GF(3) fallback tested')
        # Real archive cyclic case, including a nonempty orbit plus residual.
        co=json.loads((INPUTS/'archive/numerical_sources/cyclic_gr4_11.json').read_bytes());orders=[11,12]
        ranks=cyclic.verify(co,orders,d/'cyclic','selftest','numpy');require(ranks=={11:319,12:330},'real cyclic rank')
        require(cyclic.verify(co,orders,d/'cyclic','selftest','numpy')==ranks,'cyclic resumed result')
        path=d/'cyclic/chi_000.npy';raw=path.read_bytes();path.write_bytes(raw[:-1]+bytes([raw[-1]^1]));require(cyclic.cached_block(d/'cyclic',0,'selftest|numpy',len(np.flatnonzero(np.sum(np.array(list(range(11)))[cyclic.Exterior(11,4).subsets[4]],axis=1)%11==0)),29,23) is None,'damaged block cache accepted')
        print('PASS: real cyclic rank, completed block resume, corrupted cache rejected')
        # If FLINT is installed, also check its actual branch on the same input.
        engine,_=cyclic.select_engine('auto')
        if engine=='flint':require(cyclic.verify(co,orders,d/'flint','selftest','flint')==ranks,'FLINT cyclic control');print('PASS: FLINT agrees with NumPy')
        else:print('SKIP: optional python-flint not installed')
        # Verify that a one-byte mutation in source data cannot pass validation.
        shutil.copytree(INPUTS,d/'corrupt');p=d/'corrupt/original/data/F_31.json';raw=p.read_bytes();p.write_bytes(raw+b' ')
        try:b.validate(d/'corrupt')
        except ValueError:pass
        else:raise RuntimeError('corrupted source passed binding')
        print('PASS: corrupted source rejected')
    print('SELFTEST PASS (controls, not full 387-rank verification)')

if __name__=='__main__':main()
