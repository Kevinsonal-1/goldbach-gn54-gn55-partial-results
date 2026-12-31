from math import isqrt
from collections import defaultdict
from csv import DictReader
n=70368752988420;k=46;m=k**3;z=524288;p=524309
def prime(x):
 return x>=2 and all(x%j for j in range(2,isqrt(x)+1))
def sieve(B):
 a=bytearray(b'\x01')*(B+1);a[0]=a[1]=0
 for j in range(2,isqrt(B)+1):
  if a[j]:a[j*j::j]=bytes(1+(B-j*j)//j)
 return a
small=sieve(isqrt(n))
P=[i for i in range(3,1262232,2) if small[i]]
assert len(P)==m
L=P[-1];lo=n-L
good=bytearray(b'\x01')*(L+1)
for j in range(2,len(small)):
 if j==z+1:allowed=good[:]
 if small[j]:
  a=(-lo)%j
  if a<=L:good[a::j]=bytes(1+(L-a)//j)
G=defaultdict(list);wins=[];H=set()
for i,row in enumerate(open('twinsteps.txt'),1):
 nn,kk,c,a,b,x,y=map(int,row.split())
 assert nn==n and kk==k and c==i and P[a]==x and P[b]==y
 if allowed[L-x] and allowed[L-y]:
  G[a].append((b,c));G[b].append((a,c))
  if good[L-x] and good[L-y]:wins.append(c)
assert i==m and len(wins)==1377
assert prime(p) and p>z and p+1023<isqrt(n-2238729-1)+1
seen=set();trees=bad=0;B=set();J=set();pairs=set()
with open('twincert.tsv','w') as out:
 print('n p tree vertex label q vertices steps',file=out)
 for start in sorted(G):
  if start in seen:continue
  queue=[start];seen.add(start);steps=set()
  for a in queue:
   for b,c in G[a]:
    steps.add(c)
    if b not in seen:queue.append(b);seen.add(b)
  if len(steps)+1!=len(queue):continue
  trees+=1
  if not all(good[L-P[v]] for v in queue):bad+=1
  for v in queue:
   u=n-P[v]
   if u%p:continue
   assert prime(u//p) and p<=u//p
   H.add(start)
   print(n,p,start,v,P[v],u//p,','.join(map(str,sorted(queue))),','.join(map(str,sorted(steps))),file=out)
assert H=={652,53766} and trees==1755 and bad==859
print('checked',n,'M',m,'T',trees,'damaged',bad,'intact',trees-bad,'W',len(wins),'H',sorted(H))
