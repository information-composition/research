"""Independent exact arithmetic, not a proof of the limiting theorem. Python stdlib."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F
from math import prod
from random import Random
R=Random(5513889); c=Counter()
def check(tag,p):
    assert p,tag
    c[tag]+=1
def T(x=0,y=0): return x,y
def add(z,w): return z[0]+w[0],z[1]+w[1]
def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def neg(z): return -z[0],-z[1]
def conj(z): return z[0],-z[1]
def ab2(z): return z[0]**2+z[1]**2
def gs(v):
    ans=T()
    for x in v:ans=add(ans,x)
    return ans
def gm():
    return T(R.randrange(-5,6),R.randrange(-5,6))
# Exact shared-A contraction and spectral (not Hilbert-Schmidt) inequality.
# B=C=2. For M^*M, largest eigenvalue (tr+sqrt(discriminant))/2.
for A,D in product(range(1,6),range(1,4)):
  for rep in range(15):
    U=[[gm() for b in range(2)] for a in range(A)]
    V=[[gm() for k in range(2)] for a in range(A)]
    Y=[[gm() for d in range(D)] for k in range(2)]
    W=[[gm() for d in range(D)] for b in range(2)]
    pair=gs(mul(conj(mul(U[a][b],Y[k][d])),mul(V[a][k],W[b][d])) for a,b,k,d in product(range(A),range(2),range(2),range(D)))
    M=[[gs(mul(conj(U[a][b]),V[a][k]) for a in range(A)) for k in range(2)] for b in range(2)]
    con=gs(mul(M[b][k],mul(conj(Y[k][d]),W[b][d])) for b,k,d in product(range(2),range(2),range(D)))
    check("conjugated tensor pairing",pair==con)
    tr=sum(ab2(z) for row in M for z in row)
    det=add(mul(M[0][0],M[1][1]),neg(mul(M[0][1],M[1][0])))
    disc=tr*tr-4*ab2(det)
    p=sum(ab2(z) for row in Y for z in row)*sum(ab2(z) for row in W for z in row)
    delta=2*ab2(pair)-p*tr
    check("spectral norm bound after contracting A",disc>=0 and (delta<=0 or delta*delta<=p*p*disc))
# Every union of exactly q/2 of iid q colors induces exactly uniform cut bits.
for q in (2,4,6):
  for n in range(1,6):
    Fset=set(range(q//2))
    maskhist=Counter(sum((v in Fset)<<i for i,v in enumerate(colors)) for colors in product(range(q),repeat=n))
    for b in range(1<<n):
      check("balanced color union is iid fair",maskhist[b]==(q//2)**n)
# Crossing pair explicitly reconstructs every group S; balanced cuts never imply
# rank r on intersections. The right local count is r^2 in general.
for q in range(2,13,2):
  for k in range(q//2+1):
    for s in combinations(range(q),k):
      S=set(s); rem=sorted(set(range(q))-S); y=q//2-k
      U=S|set(rem[:y]); V=S|set(rem[y:2*y])
      check("two balanced unions intersect in prescribed S",len(U)==len(V)==q//2 and U&V==S)
# Exact sharpness r_A=r_AB*r_AC for two EPR pairs sharing a composite A and
# orthogonal dust. The cut column vectors are orthogonal (or diagonal) in
# appropriate grouped basis. Compute their squared singular values directly.
def gram(rows):
    return [[sum(a*b for a,b in zip(u,v)) for v in rows] for u in rows]
def rows_by(data,cols):
    rc=[i for i in range(4) if i not in cols]; row_ids=sorted({tuple(t[i] for i in rc) for t in data}); col_ids=sorted({tuple(t[i] for i in cols) for t in data});
    return [[sum(k for t,k in data.items() if tuple(t[i] for i in rc)==a and tuple(t[i] for i in cols)==b) for b in col_ids] for a in row_ids]
for r in (2,3,4):
  for dust in range(0,5):
    for scale in (3,7,29):
      data={(r*u+v,u,v,0):scale for u,v in product(range(r),repeat=2)}
      for j in range(dust):data[r*r+j,r+j,r+j,j+1]=1
      for sides,nb,mult in [((0,),r*r,1),((0,1),r,r),((0,2),r,r)]:
        M=rows_by(data,sides)
        # use rank-efficient side of the cut; for A its own rows are orthogonal
        G=gram(list(zip(*M)) if len(sides)==1 else M)
        check("disjoint EPR plus dust cut Gram is diagonal",all(G[a][b]==0 for a in range(len(G)) for b in range(a)))
        vals=sorted((G[i][i] for i in range(len(G))),reverse=True)
        check("crossed-rank sharpness and noisy local tail",vals==[scale*scale*mult]*nb+[1]*dust)
        check("normalized tail squared matches physical dust",sum(vals[nb:])*F(1,sum(vals))==F(dust,r*r*scale*scale+dust))
# Conditional bound cannot discard the 2^h loss. Arbitrary deterministic
# loss fixture; not claimed to be a physical Schmidt-rank tail.
for n in range(2,11):
    for h in range(n+1):
        mask=(1<<h)-1
        for target in set((0,mask,mask//3)):
            scores=[int((u&mask)==target) for u in range(1<<n)]
            unconditional=F(sum(scores),len(scores))
            for specified in set((0,mask,target)):
                conditioned=[x for u,x in enumerate(scores) if u&mask==specified]
                cond=F(sum(conditioned),len(conditioned))
                check("rare named assignment conditional mean bound",cond<=2**h*unconditional)
                if specified==target:check("conditioning loss actually sharp",cond==2**h*unconditional)
# Common witness good + data good existence does not assume independence.
for n in range(4,11):
   for _ in range(20):
      U=list(range(4*n))
      a=set(R.sample(U,3*n));b=set(R.sample(U,3*n))
      check("positive intersection of correlated good events",len(a&b)>=2*n)
for key,num in sorted(c.items()):print(key,num)
print("PASS",sum(c.values()),"independent exact checks")
