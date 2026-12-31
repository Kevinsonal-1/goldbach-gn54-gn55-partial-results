"""Verify finite witnesses and counts on the supplied layers. depth.ps1 verifies completeness."""
from collections import defaultdict
from functools import cache
from math import isqrt
from pathlib import Path
if not __debug__:
    raise RuntimeError("Do not use -O")
base=Path(__file__).resolve().parent
n=60119912
@cache
def prime(x):
    return x>1 and all(x%q for q in range(2,isqrt(x)+1))
jumps={6*p for p in range(2,626) if prime(p)}
assert max(jumps)==6*619
assert 13*1342177-78*6*619>2**24
def good(x):
    return 5<=x<2**24 and prime(x) and prime(n-x)
def rows(name):
    for line in (base/(name+".txt")).read_text().splitlines():
        yield tuple(map(int,line.split()))
def verify(name,t,ban):
    layers=defaultdict(dict)
    used=set()
    for h,x,y,c in rows(name):
        assert 2<=h<=t and good(x) and good(y) and x<y and c>0
        assert (x,y) not in layers[h]
        layers[h][x,y]=c
        used.update([x,y])
    assert used.isdisjoint(ban)
    assert all(v==1 for v in layers[t].values())
    edges=0
    for h in range(2,t):
        nxt=layers[h+1]
        reached=set()
        for (x,y),c in layers[h].items():
            out=[(y,2*y-x+j) for j in jumps if (y,2*y-x+j) in nxt]
            assert sum(nxt[v] for v in out)==c
            edges+=len(out)
            reached.update(out)
        assert reached==nxt.keys()
    print(name,t,len(used),sum(map(len,layers.values())),edges,sum(layers[2].values()))
    if t==354:
        for depth in (160,175,176):
            lo,hi=2+depth,t-depth
            cnt={v:1 for v in layers[hi]}
            arcs=0
            for h in range(hi-1,lo-1,-1):
                prev={}
                for x,y in layers[h]:
                    out=[cnt[y,2*y-x+j] for j in jumps if (y,2*y-x+j) in cnt]
                    prev[x,y]=sum(out)
                    arcs+=len(out)
                cnt=prev
            print("middle",depth,sum(len(layers[i]) for i in range(lo,hi+1)),arcs,sum(cnt.values()))
    return used

ban=verify("Critical",354,set())
assert len(ban)==1171
verify("ResidualCritical",339,ban)
used=set()
for line in (base/"Disjoint.txt").read_text().splitlines():
    seq=list(map(int,line.split(",")))
    assert len(seq)==25 and all(map(good,seq))
    assert all(x<y for x,y in zip(seq,seq[1:]))
    assert all(x+z-2*y in jumps for x,y,z in zip(seq,seq[1:],seq[2:]))
    assert used.isdisjoint(seq) and ban.isdisjoint(seq)
    used.update(seq)
assert len(used)==2713*25
print("disjoint",len(used)//25)
H={(l,r):c for l,r,c in rows("Histogram")}
S=sum(H.values())
assert S==522735108 and max(l+r for l,r in H)==352
def overlap(a,b):
    A=sum(c for (l,r),c in H.items() if l>=a)
    B=sum(c for (l,r),c in H.items() if r>=b)
    J=sum(c for (l,r),c in H.items() if l>=a and r>=b)
    return A,B,J,S*J-A*B
for a in range(1,23):
    for b in range(1,24-a):
        assert overlap(a,b)[3]<0
for h in (1,8,11,12,71,160,175,176,177):
    print("depth",h,*overlap(h,h))
