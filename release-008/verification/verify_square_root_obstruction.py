"""Exact author controls for square-root exact cut-rank obstruction."""
from fractions import Fraction as Q
from itertools import product,combinations
import sympy as sp
checks=0
def ck(v):
    global checks
    assert bool(v)
    checks+=1
def rank_flat(x,dims,A):
    B=[i for i in range(4) if i not in A]
    indA=list(product(*(range(dims[i]) for i in A)))
    indB=list(product(*(range(dims[i]) for i in B)))
    def key(a,b):
        K=[0]*4
        for i,j in zip(A,a):K[i]=j
        for i,j in zip(B,b):K[i]=j
        return tuple(K)
    return sp.Matrix([[x.get(key(a,b),0) for b in indB] for a in indA]).rank()
L=sp.symbols("L")
for r in (3,4,5,8):
    I=sp.eye(r);Z=sp.zeros(r);X=sp.zeros(r);Y=sp.zeros(r)
    X[0,1]=1;Y[1,0]=1
    ck(sum(a*a for a in X*Y-Y*X)==2)
    dims=(r,2,2,r)
    for t in (Q(1),Q(1,2),Q(1,10),Q(1,1000)):
        F=I.row_join(t*Y).col_join((t*X).row_join(Z))
        G=I.row_join(t*X).col_join((t*Y).row_join(Z))
        poly=L**(r-1)*(L-1)**(r-1)*(L**2-L-t*t)
        for M in (F,G):
            ck(M==M.T)
            ck(sp.expand(M.charpoly(L).as_expr()-poly)==0)
            ck(M.rank()==r+1)
        F1=I.row_join(t*Y).col_join((t*X).row_join(t*t*X*Y))
        F2=I.row_join(t*X).col_join((t*Y).row_join(t*t*Y*X))
        ck(F1.rank()==F2.rank()==r)
        ck(sum(a*a for a in F-F1)==t**4)
        ck(sum(a*a for a in G-F2)==t**4)
        x={(i,0,0,i):Q(1) for i in range(r)}
        x[(0,1,0,1)]=t;x[(1,0,1,0)]=t
        ck(sum(v*v for v in x.values())==r+2*t*t)
        positive_cuts=0
        for k in range(1,3):
            for A in combinations(range(4),k):
                rank=rank_flat(x,dims,A)
                if k==1:ck(rank<=r)
                elif set(A) in ({0,3},{1,2}):ck(rank==3)
                else:
                    ck(rank==r+1);positive_cuts+=1
        ck(positive_cuts==4)
        # Common exact repair dropping only Y slice costs t.
        xx=dict(x);del xx[(1,0,1,0)]
        for k in range(1,3):
            for A in combinations(range(4),k):ck(rank_flat(xx,dims,A)<=r)
        ck(sum((x.get(k,0)-xx.get(k,0))**2 for k in x.keys()|xx.keys())==t*t)
# exact constant estimate for arbitrary nearby complex approximants
c=Q(1,16);pinv=Q(16,15);iderr=Q(1,15)
term=c*pinv*(1+c)+iderr*(1+c)+c
ck(term==Q(49,240) and 2*term<1)
print(f"PASS: {checks} exact controls")