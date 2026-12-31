"""Independent integer checks for the one-window ceiling calculation."""
import json, math
from pathlib import Path
def isprime(x):
    return x>=3 and x%2==1 and all(x%y for y in range(3,math.isqrt(x)+1,2))
ps={p for p in range(3,524347,2) if isprime(p)}
def block(n):
    d=8
    assert 2**16<=n<2**31
    layer=[[[0]*8 for _ in range(8)] for _ in range(4)]
    for p in ps:
        if n-p in ps:
            t,r=divmod((p//2)%256,64); i,j=divmod(r,8)
            layer[t][i][j]+=1
    x,y,z,_=layer
    k=[]
    for i in range(8): k.append([0]*8+z[i]+[-v for v in y[i]])
    for i in range(8): k.append([-v for v in z[i]]+[0]*8+x[i])
    for i in range(8): k.append(y[i]+[-v for v in x[i]]+[0]*8)
    return k
ns=list(range(524288,524348,2))
raw={n:block(n) for n in ns}
sets={'single':ns[:1],'adjacent':ns[:2],'step6':[ns[0],ns[3]],'whole':ns}
for m in [3,15]:
    for r in range(m):sets[f'mod{m}={r}']=[n for n in ns if n%m==r]
out=json.loads(Path("exact_batch6.json").read_text(encoding="utf-8"))
assert sets.keys()==out.keys()
I=range(24)
for name,s in out.items():
    assert s['n']==sets[name]
    a=s['scale'];U=s['test'];N=len(s['n']);assert a>0
    lhs=[[0]*24 for _ in I];rhs=[[0]*24 for _ in I];mean=[[0]*24 for _ in I]
    F=G=0
    for n in s['n']:
        M=raw[n]
        for i in I:
            v=[sum(U[i][k]*M[k][j] for k in I) for j in I]
            F+=v[i];G+=sum(x*x for x in v)
            for j in I:
                mean[i][j]+=v[j]
                lhs[i][j]+=sum(v[k]*M[j][k] for k in I)
                rhs[i][j]+=a*M[j][i]
    norm=sum(v*v for row in mean for v in row)
    assert lhs==rhs and G==a*F and F==s['trace_sum'] and G==s['squares']
    assert F*s['best_denominator']==s['best_numerator']*a*N
    assert s['threshold']==22 and s['pass_possible']==(F>22*a*N)==(name=='single')
    assert s['variance']==N*G-norm and s['excessive_variance']==(22*(N*G-norm)>=2*norm)==(name!='single')
print(len(out),'groups, trial division, reconstructed layers, normal equations, variance and score verified')
