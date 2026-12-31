"""Independent selected-case replay with plain modular arithmetic. Requires PowerShell 7."""
from collections import Counter
from math import isqrt
from pathlib import Path
from subprocess import check_output

if not __debug__:
    raise RuntimeError("Assertions required")
path=Path(__file__).resolve().with_name("endpoints.ps1")
B=1_000_000
sieve=bytearray([1])*(B+1)
for p in range(2,isqrt(B)+1):
    if sieve[p]:
        sieve[p*p::p]=bytes(1+(B-p*p)//p)
primes=[p for p in range(2,B+1) if sieve[p]]

def gram_rank(words,d,extra=0):
    # Columns of YY^T. Eliminate by highest nonzero bit.
    cols=[0]*d
    for word in words:
        v=word%(1<<(d+extra))
        for i in range(d):
            if v>>i&1:
                cols[i]^=v
    pivots={}
    for u in cols:
        while u:
            j=u.bit_length()-1
            if j not in pivots:
                pivots[j]=u
                break
            u^=pivots[j]
    return len(pivots)

def check(n,k,edges):
    m=k**3
    labels=primes[1:m+1]
    assert len(labels)==m and 2**k<=n<2**(k+1) and n%2==0
    z=2**((2*(k+1)+4)//5)
    # Mark the actual multiplicities of prime factors up to sqrt(n).
    small=set()
    count=Counter()
    lookup={n-p:i for i,p in enumerate(labels)}
    lo=n-labels[-1]
    top=isqrt(n)
    assert lo>top and top<B
    for p in primes:
        if p>top:
            break
        for x in range((-lo)%p+lo,n,p):
            if x not in lookup:
                continue
            v=lookup[x]
            if p<=z:
                small.add(v)
            y=x
            while y%p==0:
                count[v]+=1
                y//=p
    F=[(a,b) for a,b in edges if a not in small and b not in small]
    R=[(a,b) for a,b in F if count[a]+count[b]<=1]
    degree=Counter(x for pair in R for x in pair)
    singles=[(a,b) for a,b in R if degree[a]==degree[b]==1]
    others=[(a,b) for a,b in R if max(degree[a],degree[b])>1]
    def wins(pairs):
        return [(a,b) for a,b in pairs if not(count[a] or count[b])]
    X,Y=wins(singles),wins(others)
    assert len(wins(edges))==len(X)+len(Y)
    r=k//3
    d=r+3
    h=max(2,min(d-2,(d*len(singles)+len(R)//2)//len(R)))
    raw=[x//2 for x in labels]
    lift=[pow(5,t,1<<(d+5))>>2 for t in raw]
    def rank(seq,code,w):
        return gram_rank((code[i]^code[j] for i,j in seq),w)
    a=rank(X+Y,raw,d)
    b=rank(X+Y,lift,d)
    u=rank(X,lift,h)
    v=rank(Y,lift,d-h)
    # Rank increase when adjoining the three cross columns to each low-bit Gram matrix.
    def extra(seq,w,old):
        return gram_rank((lift[i]^lift[j] for i,j in seq),w,3)-old
    x,y=extra(X,h,u),extra(Y,d-h,v)
    assert u+2*x<=len(X) and v+2*y<=len(Y)
    fixed=u+v+2*(x+y)
    reference={480266:(2,1,11),33337382312:(1,2,16),62019711148:(1,1,16),
               63807725908:(0,0,11),67769392078:(0,0,12)}
    if n in reference:
        assert (x,y,fixed)==reference[n]
    row=(n,r,len(F),len(R),len(singles),len(others),a,b,h,u,d-h,v,u+v,len(X),len(Y),len(X)+len(Y),x,y,fixed)
    print(*row,flush=True)
    if n==33337382312:
        assert (r,len(R),len(singles),a,b,h,u,d-h,v,len(X),len(Y))==(11,249,168,10,10,9,7,5,3,71,42)
    if n==480266:
        assert (u,v,len(X)+len(Y))==(3,2,33)
    if n in (63807725908,67769392078):
        assert len(others)>0 and not Y
    if n==62019711148:
        assert len(X)+len(Y)==60

print("n threshold F R single other raw lift d1 rank1 d2 rank2 split w1 w2 W extra1 extra2 enhanced",flush=True)
for k,ns in [(18,[480266]),(34,[33337382312,28668104446,23422307860]),
             (35,[63807725908,67769392078,62019711148])]:
    lines=check_output(["pwsh","-NoProfile","-NonInteractive","-File",str(path),"-k",str(k)],text=True)
    edges=[]
    for c,line in enumerate(lines.splitlines(),1):
        step,i,j=map(int,line.split())
        assert c==step and 0<=i<k**3 and 0<=j<k**3 and i!=j
        edges.append((i,j))
    assert len(edges)==k**3
    for n in ns:
        check(n,k,edges)
