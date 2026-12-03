"""Independent graph and cubic seed rank lower bounds over GF(2)."""
from math import comb
from collections import defaultdict
from . import original as o
from .binding import require, binary_chart


def insert(piv, x):
    while x:
        j=x.bit_length()-1
        y=piv.get(j)
        if y is None:
            piv[j]=x
            return 1
        x^=y
    return 0


def graph_columns(frame, n, k, idx):
    yield o.pack(o.wedge(frame),idx)
    for i in range(k):
        w=o.wedge(frame[:i]+frame[i+1:])
        for j in range(k,n):
            yield o.pack(o.append_coord(w,j),idx)


def direct(data, orders):
    k,n=data['k'],data['n'];M=comb(n,k);D=k*(n-k)+1
    require(data['field']==2 and all(r<=len(data['points']) for r in orders),'direct prefix')
    idx=o.row_index(n,k);piv={};ranks={};count=0
    for r,frame in enumerate(data['points'][:max(orders)],1):
        binary_chart(frame,k,n)
        for col in graph_columns(frame,n,k,idx):
            count+=1
            if len(piv)<M:insert(piv,col)
        if r in orders:
            require(count==r*D,'direct column count');ranks[r]=len(piv)
            print('  direct prefix',r,'rank',len(piv),flush=True)
    return ranks


def seed(data):
    n=data['n'];idx=o.row_index(n,3);piv={};count=0;target=data['target']
    # The order of columns is immaterial. Put sparse coordinate extras first.
    def push(x):
        nonlocal count
        count+=1
        if len(piv)<target: insert(piv,x)
    for e in data.get('extras',[]):
        for m in e['monomials']:
            push(1<<idx[sum(1<<j for j in m)])
    grouped=defaultdict(list)
    for tag,frame in data['points']:grouped[tag].append(frame)
    # Exact same adapted column span as SeedMatrix.lean, up to permutations.
    for tag in ('A','B','T'):
        for frame in grouped[tag]:
            k={'A':2,'B':4,'T':3}[tag];binary_chart(frame,k,n)
            if tag=='A':
                w=o.wedge(frame)
                for j in range(2,n):push(o.pack(o.append_coord(w,j),idx))
            elif tag=='B':
                for j in range(4):push(o.pack(o.wedge(frame[:j]+frame[j+1:]),idx))
            else:
                for col in graph_columns(frame,n,3,idx):push(col)
    require(count==target,'seed column count');return len(piv)
