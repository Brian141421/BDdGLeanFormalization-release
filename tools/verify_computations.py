#!/usr/bin/env python3
"""Independent exact finite-field verifier for BDD_COMPUTATIONS.json.

Uses Python integers only; no floating point ranks, reported-rank fields,
random witnesses, or trust in archived pivot lists. This is external evidence,
not a Lean kernel certificate. Exit 0 means every SELECTED check passed.
"""
import argparse
import hashlib
import itertools
import json
import math
import sys
import time
from collections import Counter
from pathlib import Path

OPEN_CONE = {(4,h) for h in (6,7,8,9,10,11,12,13,14,15,16,17,18,20,24,26,28,32,34,36,40)} | {(5,5),(6,3)}
PRIME = 2147483647
PAIRS = ((0,1),(0,2),(1,2))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def Q(n):
    return ((9*n*n-3*n)//2+5)//81


def canonical_id(group,key):
    return group+'-'+('-'.join(map(str,key)) if isinstance(key,list) else str(key))


def expected_keys():
    ordinary=[]
    for n in range(14,44):
        M=math.comb(n,3);D=3*n-8
        ordinary.extend(canonical_id('cubic_ordinary',[n,r]) for r in sorted({M//D,(M+D-1)//D}))
    return set(ordinary+['cubic_monitored_base-54']+[f'cubic_rectangular-{d}' for d in (4,5)]+[f'cubic_mixed-{n}-{e}' for n in range(31,58) for e in (0,1)]+[f'pure_cone_auxiliary-{q}-{h}' for q,h in OPEN_CONE])


def load_manifest(path):
    manifest=json.loads(path.read_text(encoding='utf-8'))
    require(manifest.get('schema')=='bdd-computations-v1','unsupported manifest schema')
    entries=manifest['entries']; ids=[e['id'] for e in entries]
    require(len(ids)==len(set(ids))==manifest['count'],'duplicate IDs or wrong count')
    # This starter verifier deliberately rejects missing or extra assertions.
    # Update this coverage condition explicitly when extending the manifest.
    require(set(ids)==expected_keys(),'manifest does not match the fixed 139-key universe')
    for e in entries:
        require(e['id']==canonical_id(e['group'],e['key']),'noncanonical ID')
        require(e['relation']=='>=' and e['prime'] in (2,PRIME),'unsupported rank assertion')
        require(e['field']==f"ZMod {e['prime']}",'field mismatch')
    # Trial division here is small, exact and deterministic.
    require(all(PRIME%d for d in range(2,math.isqrt(PRIME)+1)), 'rectangle modulus is composite')
    return manifest


def compare_cubic_registry(manifest, path):
    """Compare every cubic assertion with the current repository registry.
    Equality of metadata is not a proof of entry-level matrix equivalence.
    """
    registry=json.loads(path.read_text(encoding='utf-8'))
    require(registry.get('schema')=='bdd-cubic-fixed-matrices-v1','wrong cubic registry schema')
    def key(e):return canonical_id(e['group'],e['key'])
    def info(e,hashfield):
        return (e['field'],e['rows'],e['columns'],e['target'],e[hashfield],e['lean_matrix'])
    actual={e['id']:info(e,'data_sha256') for e in manifest['entries'] if e['group'].startswith('cubic_')}
    expected={key(e):info(e,'member_sha256') for e in registry['entries']}
    require(len(expected)==len(registry['entries'])==registry['count']==116,'duplicate or missing repository cubic keys')
    require(actual==expected,'cubic assertion metadata or matrix declaration mismatch')
    print('Exact cubic metadata comparison: 116/116 keys, fields, shapes, targets, source hashes and Lean matrix names agree.')


def source(root, e):
    f=(root/e['data']).resolve()
    require(f.is_relative_to(root.resolve()),'data path escapes bundle')
    data=f.read_bytes()
    require(hashlib.sha256(data).hexdigest()==e['data_sha256'],'source SHA-256 mismatch')
    return json.loads(data)


def bit_positions(v):
    while v:
        b=v&-v; v^=b
        yield b.bit_length()-1


def wedge(vectors):
    """Set of nonzero exterior monomials over F2; sign is +1 mod 2."""
    out={0}
    for v in vectors:
        nxt=set()
        for a in out:
            rem=v&~a
            while rem:
                b=rem&-rem;rem^=b; t=a|b
                if t in nxt:nxt.remove(t)
                else:nxt.add(t)
        out=nxt
    return out


def row_index(n,q,keep=lambda mask: True):
    idx={}
    for t in itertools.combinations(range(n),q):
        mask=sum(1<<j for j in t)
        if keep(mask):idx[mask]=len(idx)
    return idx


def pack(monomials,idx):
    bits=bytearray((len(idx)+7)//8)
    for m in monomials:
        i=idx.get(m)
        if i is not None:bits[i//8]|=1<<(i%8)
    return int.from_bytes(bits,'little')


def append_coord(w,j):
    b=1<<j
    return (m|b for m in w if not m&b)


def frame_ok(rows,n):
    return len(rows)==3 and all(isinstance(v,int) and 0<=v<1<<n for v in rows) and len({(i*rows[0])^(j*rows[1])^(k*rows[2]) for i,j,k in itertools.product((0,1),repeat=3)})==8


def chart(point,n,base,forbidden):
    rows=point['rows']; mask=sum(1<<i for i in forbidden)
    require(point['chart']==list(range(base,base+3)) and frame_ok(rows,n),'invalid full graph frame')
    require(all(((v>>base)&7)==1<<i and not v&mask for i,v in enumerate(rows)),'bad identity chart or mask')
    return rows


def replacement_cols(frames,n,idx):
    for w in frames:
        for i in range(3):
            v=wedge(w[:i]+w[i+1:])
            for j in range(n):yield pack(append_coord(v,j),idx)


def cubic(e,data):
    g=e['group']; key=e['key']; mask=(1<<27)-1
    if g=='cubic_ordinary':
        n,r=key; M=math.comb(n,3);D=3*n-8
        require((data['k'],data['n'],data['field'])==(3,n,2),'ordinary archive header mismatch')
        require(r in {M//D,(M+D-1)//D},'not a critical order')
        frames=data['points'][:r]
        require(len(frames)==r and all(frame_ok(w,n) for w in frames),'ordinary frame list malformed')
        target=min(M,r*D);idx=row_index(n,3)
        recipe='cubic-ordinary-replacements-v1'
    elif g=='cubic_monitored_base':
        n=54; r=161
        require(key==54 and (data['kind'],data['n'],data['field'],data['checkpoints'])==('B',54,2,[161]),'B archive header mismatch')
        points=data['points'];require([p['type'] for p in points]==['A']*40+['B']*40+['general']*81,'B point labels mismatch')
        frames=[chart(p,n,27,range(27)) if p['type']=='A' else chart(p,n,0,range(27,54) if p['type']=='B' else ()) for p in points]
        idx=row_index(n,3,lambda m:bool(m&mask) and bool(m&(mask<<27)))
        target=729*(n-28);recipe='cubic-B-replacements-v1'
    elif g=='cubic_mixed':
        n,order=key;a=Q(n-27);f=3*n-41;r=a+f+order
        require(order in (0,1) and (data['kind'],data['n'],data['field'],data['a'],data['c'],data['checkpoints'])==('F',n,2,a,f,[a+f,a+f+1]),'F archive header mismatch')
        points=data['points'];require([p['type'] for p in points]==['A']*a+['general']*f+['A'],'F point labels mismatch')
        full=[chart(p,n,27,range(27)) if p['type']=='A' else chart(p,n,0,()) for p in points]
        # Literal Lean FPoints order: restricted block first, then free block.
        frames=full[:a]+([full[-1]] if order else [])+full[a:a+f]
        idx=row_index(n,3,lambda m:bool(m&mask));residue=((9*n*n-3*n)//2+5)%81
        target=len(idx) if order else len(idx)-residue;recipe='cubic-F-replacements-v1'
    else: raise ValueError('unsupported cubic group')
    return len(idx),len(frames)*3*n,target,2,recipe,lambda:replacement_cols(frames,n,idx)


def cone(e,data):
    q,h=e['key'];n=q+h-1; L=math.comb(n,q); R=math.comb(n,q-1)
    b=(L+R+h)//(h+1);beta,m=divmod(L,h); c=b-beta-2*m;P=m*(2*h+1)+c*(h+1)
    require((q,h) in OPEN_CONE,'not an open pure-cone state')
    matches=[r for r in data if (r['q'],r['h'])==(q,h)];require(len(matches)==1,'missing or duplicate cone state')
    rec=matches[0];frames=rec['frames']
    require((rec['n_right'],rec['rows'],rec['columns'],rec['b'],rec['beta'],rec['m'],rec['c'])==(n,R,P,b,beta,m,c),'cone budget mismatch')
    require(Counter(tag for tag,_ in frames)==Counter({k:v for k,v in [('pair',m),('A',c)] if v}),'cone block counts mismatch')
    for tag,v in frames:
        s=q-1 if tag=='pair' else q-2
        require(len(v)==s and all(isinstance(w,int) and 0<=w<1<<n and w%(1<<s)==1<<i for i,w in enumerate(v)),'bad cone identity chart')
    idx=row_index(n,q-1)
    def cols():
        # Same stable block partition as PureCone.Archived.Columns.
        for tag,v in sorted(frames, key=lambda block: block[0] == 'pair'):
            s=len(v)
            if tag=='pair':
                yield pack(wedge(v),idx)
                A=v[:-2]
                for x in v[-2:]:
                    w=wedge(A+[x])
                    for j in range(s,n):yield pack(append_coord(w,j),idx)
            else:
                w=wedge(v)
                for j in range(s,n):yield pack(append_coord(w,j),idx)
    return R,P,P,2,'pure-cone-chart-bases-v1',cols


def rank_prime(cols,p,nrows,target,exact=False):
    """Column elimination over a prime field. No machine overflow."""
    piv={};count=0;skipped=False
    for col in cols:
        count+=1
        require(len(col)==nrows,'bad odd-prime column length')
        if not exact and len(piv)>=target:
            skipped=True;continue
        v=[x%p for x in col]
        # Each normalized pivot has highest nonzero index j.
        for j in range(nrows-1,-1,-1):
            a=v[j]
            if a==0:continue
            if j not in piv:
                inv=pow(a,-1,p)
                piv[j]=[(x*inv)%p for x in v[:j+1]]
                break
            w=piv[j]
            v[:j+1]=[(x-a*y)%p for x,y in zip(v[:j+1],w)]
    return len(piv),count,not skipped


def rectangle(e,data):
    d=e['key'];p=PRIME
    require(d in (4,5) and data['prime']==p and data['params']['counts']==[d,d,9],'rectangle archive header mismatch')
    a,b,c=(data['points'][tag+'_type'] for tag in ('A','B','Z'))
    for fs,count,width in zip((a,b,c),(d,d,9),(9+d,9+d,18)):
        require(len(fs)==count,'rectangle frame count mismatch')
        for f in fs:
            require(len(f)==3 and all(len(row)==width and all(isinstance(x,int) and 0<=x<p for x in row) for row in f),'invalid rectangle frame')
            require(rank_prime(iter(f),p,width,3,True)[0]==3,'rectangle frame rank below 3')
    rows=list(itertools.product(range(9),range(9),range(d)))
    def cross(f,s,t,i,j):return (f[s][i]*f[t][9+j]-f[t][i]*f[s][9+j])%p
    def cols():
        # Exactly rectLabel: group, point, absent coordinate, pair.
        for f in a:
            for i0 in range(9):
                for s,t in PAIRS:yield [cross(f,s,t,j,z) if i==i0 else 0 for i,j,z in rows]
        for f in b:
            for j0 in range(9):
                for s,t in PAIRS:yield [cross(f,s,t,i,z) if j==j0 else 0 for i,j,z in rows]
        for f in c:
            for z0 in range(d):
                for s,t in PAIRS:yield [cross(f,s,t,i,j) if z==z0 else 0 for i,j,z in rows]
    return 81*d,81*d,81*d,p,'rectangle-cross-v1',cols


def rank_binary(cols,nrows,target,exact=False):
    piv={};count=0;skipped=False
    for v in cols:
        count+=1
        require(isinstance(v,int) and 0<=v<1<<nrows,'bad binary column')
        if not exact and len(piv)>=target:
            skipped=True;continue
        while v:
            j=v.bit_length()-1
            w=piv.get(j)
            if w is None:
                piv[j]=v;break
            v^=w
    return len(piv),count,not skipped


def verify(root,e,validate_only=False,exact=False):
    data=source(root,e)
    if e['group']=='pure_cone_auxiliary': spec=cone(e,data)
    elif e['group']=='cubic_rectangular':spec=rectangle(e,data)
    else:spec=cubic(e,data)
    nr,nc,target,p,recipe,cols=spec
    require((nr,nc,target,p,recipe)==(e['rows'],e['columns'],e['target'],e['prime'],e['recipe']),'manifest differs from reconstructed matrix')
    require(0<=target<=min(nr,nc),'inconsistent rank target')
    if validate_only:return {'status':'validated_only','rows':nr,'columns':nc,'target':target}
    rank,count,full=(rank_binary(cols(),nr,target,exact) if p==2 else rank_prime(cols(),p,nr,target,exact))
    require(count==nc,'column census mismatch')
    return {'status':'pass' if rank>=target else 'fail','rank_lower_bound':rank,'rank_exact':full or rank==min(nr,nc),'rows':nr,'columns':nc,'target':target}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--manifest',type=Path,default=Path(__file__).resolve().parents[1] / 'BDD_COMPUTATIONS.json')
    ap.add_argument('--data-root',type=Path,help='extracted starter directory containing data/')
    ap.add_argument('--id',action='append',default=[],help='select one ID (repeatable)')
    ap.add_argument('--family',action='append',default=[],help='select group (repeatable); union with --id')
    ap.add_argument('--compare-cubic',type=Path,help='compare with current GitHub CUBIC_FINITE_MATRICES.json');ap.add_argument('--list',action='store_true');ap.add_argument('--validate-only',action='store_true')
    ap.add_argument('--exact',action='store_true',help='continue elimination after reaching target')
    ap.add_argument('--report',type=Path,help='write separate results JSON')
    a=ap.parse_args(); manifest=load_manifest(a.manifest); entries=manifest['entries']; root=a.data_root or a.manifest.parent
    if a.compare_cubic:compare_cubic_registry(manifest,a.compare_cubic)
    ids={e['id'] for e in entries};families={e['group'] for e in entries}
    require(set(a.id)<=ids and set(a.family)<=families,'unknown ID or family')
    selected=[e for e in entries if not(a.id or a.family) or e['id'] in a.id or e['group'] in a.family]
    if a.list:
        for e in selected:print(f"{e['id']:<31} {e['rows']:>6} x {e['columns']:<6} {e['field']:<16} rank >= {e['target']}")
        return 0
    results=[]
    for e in selected:
        start=time.perf_counter()
        try:res=verify(root,e,a.validate_only,a.exact)
        except Exception as exc:res={'status':'error','error':f'{type(exc).__name__}: {exc}'}
        res.update(id=e['id'],elapsed_seconds=round(time.perf_counter()-start,3));results.append(res)
        print(json.dumps(res),flush=True)
    count=Counter(x['status'] for x in results)
    report={'schema':'bdd-external-verification-results-v1','manifest_sha256':hashlib.sha256(a.manifest.read_bytes()).hexdigest(),'manifest_count':len(entries),'selected_count':len(selected),'status_counts':dict(count),'all_required_ranks_pass':len(selected)==len(entries) and count['pass']==len(entries),'results':results,'trust':'external exact arithmetic; not Lean kernel proof'}
    if a.report:a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(f"Selected {len(selected)}/{len(entries)}; {dict(count)}; all required ranks verified externally: {report['all_required_ranks_pass']}")
    return int(count['error']+count['fail']>0)

if __name__=='__main__':
    try:sys.exit(main())
    except (ValueError,KeyError,OSError) as exc:print(f'ERROR: {exc}',file=sys.stderr);sys.exit(1)
