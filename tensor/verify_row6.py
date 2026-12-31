"""Independent validation of the integer half-space witnesses for partially hidden rows."""
import math, json
from pathlib import Path
def prime(x):
    return x>=3 and x%2==1 and all(x%t for t in range(3,math.isqrt(x)+1,2))
p={n for n in range(3,524347,2) if prime(n)}
witnesses=json.loads(Path("row6.json").read_text(encoding="utf-8"))
assert [v['n'] for v in witnesses]==[524288,524290,524294,524312,524346]
for v in witnesses:
    n,r,a,U,w=(v[k] for k in ('n','r','a','U','w'))
    J=set(v["keep"])
    assert 0<=r<8 and 6<=len(J)<=8 and J<=set(range(8))
    assert a>0 and w[0]+w[3]>0
    layers=[[[0]*8 for _ in range(8)] for _ in range(4)]
    for q in p:
        if n-q not in p:continue
        t,vv=divmod(((n-q)//2)%256,64)
        i,j=divmod(vv,8)
        layers[t][i][j]+=1
    x,y,z,_=layers
    removed=sum(x[r][j] for j in J)
    for j in J:x[r][j]=0
    A=[]
    for i in range(8): A.append([0]*8+z[i]+[-v for v in y[i]])
    for i in range(8): A.append([-v for v in z[i]]+[0]*8+x[i])
    for i in range(8): A.append(y[i]+[-v for v in x[i]]+[0]*8)
    assert all(sum(U[i][k]*A[k][j] for k in range(24))==a*(i==j)
               for i in range(24) for j in range(24))
    b,c,e,f=w
    assert all(b*U[16+j][8+r]-c*U[8+j][8+r]+e*U[16+j][16+r]-f*U[8+j][16+r]>=0 for j in J)
    print(n,'row',r,'hidden columns',sorted(J),'withheld records',removed,'verified')
