"""Two independent finite checks. Python 3.10+, no external packages."""
from pathlib import Path
from itertools import product
if not __debug__:
    raise RuntimeError("Run without -O")

def prime(n):
    # Sorenson & Webster, https://arxiv.org/abs/1509.00864
    assert 0 <= n < 2**64
    if n < 2:
        return False
    d,s=n-1,0
    while d%2==0:
        d//=2
        s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%a==0:
            return n==a
        x=pow(a,d,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:
                break
        else:
            return False
    return True

def check(n,k,ps):
    assert n%2==0 and 2**k<=n<2**(k+1)
    assert all(5<=p<2**(k-1) and prime(p) and prime(n-p) for p in ps)

n,k=16410968,23
ps=[131317,202291,144961,169531,154789,132679,199021]
check(n,k,ps)
assert len(ps)==k//3
assert not any(prime(p) and prime(n-p) for p in range(210,421))
for j,(p,r) in enumerate(zip(ps,[481,741,531,621,567,486,729],strict=True)):
    assert r%3**j==0 and r%3**(j+1)!=0 and abs(50*p-65*210*r)<=210
values=sorted(sum(row)%n for row in product(*[(0,p,n-p) for p in ps]))
gap=min(b-a for a,b in zip(values,values[1:]+[n+values[0]]))
assert gap>=k
print("GN53",n,"codes",len(values),"minimum circular gap",gap)

n,k=18446744073709542098,63
ps=list(map(int,(Path(__file__).parent/"curvature-refute/chain63.csv").read_text().split(",")))
check(n,k,ps)
assert len(ps)==k and all(a<b for a,b in zip(ps,ps[1:]))
rs=[]
for a,b,c in zip(ps,ps[1:],ps[2:]):
    r,h=divmod(a+c-2*b,6)
    assert h==0 and 2<=r<=k*k and prime(r)
    rs.append(r)
print("GN54",n,"chain",len(ps),"endpoints",ps[0],ps[-1],"curvatures",len(rs),min(rs),max(rs))
