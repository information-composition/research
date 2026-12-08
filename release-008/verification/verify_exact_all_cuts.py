"""Exact controls for the exact all-cut theorem (Python 3 + SymPy).
All matrix ranks, interpolation weights and coefficient comparisons are exact.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from random import Random
from sympy import Matrix, eye, zeros, Rational
from sympy.polys.matrices import DomainMatrix

rng=Random(4082026)
keys=("cut-ranks","full-Schur","site-products","cross-commutators","same-site-exceptions",
      "necessity-of-large-core","quartic-jet-weights","different-site-products","ordered-chain")
ncheck=dict.fromkeys(keys,0)

def tuples(ds):
    return list(product(*(range(d) for d in ds)))
def subsets(ls):
    return [tuple(ls[i] for i in range(len(ls)) if bits>>i&1) for bits in range(2**len(ls))]
def flat_rank(T,ds,A):
    A=tuple(A); B=tuple(i for i in range(len(ds)) if i not in A)
    row={q:i for i,q in enumerate(tuples([ds[j] for j in A]))}
    col={q:i for i,q in enumerate(tuples([ds[j] for j in B]))}
    m=[[0]*len(col) for _ in row]
    for idx,v in T.items():
        m[row[tuple(idx[i] for i in A)]][col[tuple(idx[i] for i in B)]]=v
    return DomainMatrix.from_list_sympy(len(row),len(col),m).rank()
def aff(vs,ds):
    return tuple(vs[i] if i in vs else (1,)+(0,)*(ds[i]-1) for i in range(len(ds)))
def e_ij(r,i,j):
    m=zeros(r);m[i,j]=1;return m

def verify(T,ds,I,J,base,observed_r,expected_bad):
    # True max computed; include all bipartitions up to complements.
    N=len(ds)
    allr=[flat_rank(T,ds,X) for X in subsets(tuple(range(1,N))) if X]
    ncheck["cut-ranks"]+=len(allr)
    assert max(allr)==observed_r
    H=tuple(i for i in range(N) if i not in I+J)
    row={q:i for i,q in enumerate(tuples([ds[j] for j in I]))}
    col={q:i for i,q in enumerate(tuples([ds[j] for j in J]))}
    def full(x):
        arr=[[0]*len(col) for _ in row]
        for idx,coeff in T.items():
            v=coeff
            for i in H:
                v*=x[i][idx[i]]
            arr[row[tuple(idx[i] for i in I)]][col[tuple(idx[i] for i in J)]]+=v
        return Matrix(arr)
    m0=full(base)
    C=tuple(m0.rref()[1])
    R=tuple(m0[:,C].T.rref()[1])
    assert len(R)==len(C)==observed_r
    m=m0.extract(R,C); mi=m.inv()
    bdict={i:base[i] for i in H}
    qrow=m0[:,C]*mi; qcol=mi*m0[R,:]
    def X(x):
        return full(x).extract(R,C)*mi
    mats={}
    for i in H:
        mats[i]=[]
        for a in range(ds[i]):
            z=list(base)
            z[i]=tuple(int(j==a) for j in range(ds[i]))
            mats[i].append(X(z))
    bad=[]
    for i in H:
        non=any(A*B!=B*A for a,A in enumerate(mats[i]) for B in mats[i][a+1:])
        if non:
            bad.append(i)
        for j in H:
            if i>=j:continue
            for A in mats[i]:
                for B in mats[j]:
                    assert A*B==B*A
                    ncheck["cross-commutators"]+=1
    assert set(bad)==set(expected_bad)
    ncheck["same-site-exceptions"]+=len(bad)
    if bad:
        # Nonzero rank-one covector simultaneously detects every bad-site pair.
        pairs=[]
        for i in bad:
            pairs.append(next((A,B) for a,A in enumerate(mats[i]) for B in mats[i][a+1:] if A*B!=B*A))
        rr=len(R)
        for j in range(100):
            v=Matrix([rng.randint(1,15) for _ in range(rr)])
            lam=Matrix([[rng.randint(1,15) for _ in range(rr)]])
            if all((lam*(A*B-B*A)*v)[0]!=0 for A,B in pairs):break
        else:raise AssertionError("degenerate probes")
        Zs=[M for P in pairs for M in P]
        omega=Matrix([[(lam*(A*B-B*A)*v)[0] for B in Zs] for A in Zs])
        assert omega.rank()==2*len(bad)<=2*rr-2
    for it in range(4):
        y=tuple(tuple(rng.randint(-3,4) for _ in range(d)) for d in ds)
        fy=full(y)
        assert fy==qrow*X(y)*m*qcol
        for P in subsets(H):
            zp=tuple(y[i] if i in P else base[i] for i in range(N))
            zq=tuple(y[i] if i in H and i not in P else base[i] for i in range(N))
            assert fy==full(zp)[:,C]*mi*full(zq)[R,:]
            ncheck["full-Schur"]+=1
        perm=list(H)
        for j in range(3):
            rng.shuffle(perm)
            a=eye(len(R))
            for i in perm:
                a=a*sum((v*M for v,M in zip(y[i],mats[i])),zeros(len(R)))
            assert a==X(y)
            ncheck["site-products"]+=1
    return len(T),len(H),observed_r,len(bad)

res={}
# Binary GHZ and nonsemisimple W, genuinely many residual modes.
for typ in ("GHZ","W"):
    d=7; ds=(2,)*d
    t={q:1 for q in tuples(ds) if (sum(q) in (0,d) if typ=="GHZ" else sum(q)==1)}
    base=tuple((1,1) if typ=="GHZ" else (1,0) for _ in ds)
    res[typ]=verify(t,ds,(0,),(1,),base,2,())

# Full pivots with two genuinely noncommutative sites and two further commuting
# nilpotent sites. Across any cut with both endpoints on one side, products
# on the other side span at most 6 dimensions; all cuts checked de novo.
r=6
xs=[[eye(r),e_ij(r,0,1),e_ij(r,1,5)],
    [eye(r),e_ij(r,0,2),e_ij(r,2,5)],
    [eye(r),e_ij(r,3,4)],[eye(r),e_ij(r,3,4)]]
p,q=eye(r),eye(r)
p[5,1]=2;p[1,2]=-3;q[0,4]=3;q[3,5]=1
ds=(r,r)+tuple(map(len,xs)); T={}
for ids in tuples(ds[2:]):
    M=p
    for a,bs in zip(ids,xs):M=M*bs[a]
    M=M*q
    for i in range(r):
        for j in range(r):
            if M[i,j]:T[(i,j)+ids]=int(M[i,j])
base=aff({},ds)
res["two bad sites"]=verify(T,ds,(0,),(1,),base,r,(2,3))

# Core-size lower control: S|S^c coefficient tensor of 1+sum_i x_i y_i.
r=4;k=r-1;ds=(2,)*(2*k)
T={(0,)*(2*k):1}
for i in range(k):
    z=[0]*(2*k);z[i]=z[k+i]=1;T[tuple(z)]=1
res["large cores"]=verify(T,ds,tuple(range(k)),tuple(range(k,2*k)),aff({},ds),r,())
# At a generic product basepoint all smaller subsets of a single core have
# exactly 1+|A| independent partially evaluated functions among 1,x_1,...,x_k.
for A in subsets(tuple(range(k))):
    M=[]
    for z in tuples([2]*len(A)):
        vals=[(i+2) if i not in A else z[A.index(i)] for i in range(k)]
        M.append([1]+vals)
    assert Matrix(M).rank()==1+len(A)
    ncheck["necessity-of-large-core"]+=1

# One chain ordering alone is not enough: four disjoint Bell pairs.
ds=(2,)*8
T={q:1 for q in tuples(ds) if all(q[2*i]==q[2*i+1] for i in range(4))}
rr=[flat_rank(T,ds,tuple(range(k))) for k in range(1,8)]
assert max(rr)==2 and flat_rank(T,ds,(0,2,4,6))==16
ncheck["ordered-chain"]+=8

# Lower-set interpolation and Laurent dual weights: a true filtered, non-graded
# algebra with x*y=0, y^2=x^3, x^4=0. Its basis is 1,x,y,x^2,x^3.
L=4;mons=[(i,j) for i in range(L+1) for j in range(L+1-i)]
D=len(mons)
V=Matrix([[(x**i)*(y**j) for i,j in mons] for x,y in mons])
inv=V.T.inv(); lam=[2,-4,3,1,5]
def read(i,j):
    if i and j:return 0
    if j:return 3 if j==1 else 5 if j==2 else 0
    return {0:2,1:-4,2:1,3:5}.get(i,0)
ft=Matrix([read(i,j) for i,j in mons])
def weight(t):
    rhs=Matrix([Rational(c,t**(i+j)) for (i,j),c in zip(mons,ft)])
    return tuple(inv*rhs)
for t in (1,-1,2,3):
    w=weight(t)
    for (i,j),c in zip(mons,ft):
        assert sum(v*(t*x)**i*(t*y)**j for v,(x,y) in zip(w,mons))==c
        ncheck["quartic-jet-weights"]+=1
basis=((0,0),(1,0),(0,1),(2,0),(3,0))
def pv(p,x,y):
    return sum(a*x**i*y**j for (i,j),a in zip(basis,p))
def actual(ps):
    data={(0,0):1}
    for p in ps:
        add={}
        for (i,j),v in data.items():
            for (k,l),c in zip(basis,p):
                if i+j+k+l<=L and c:
                    key=(i+k,j+l);add[key]=add.get(key,0)+v*c
        data=add
    return sum(v*read(i,j) for (i,j),v in data.items())
for h in (1,2,3,5):
    K=h*L
    ww=[weight(t) for t in range(1,K+2)]
    ls=[[[rng.randint(-2,3) for _ in basis] for _ in range(2)] for i in range(h)]
    for ids in tuples([2]*h):
        ps=[p[a] for p,a in zip(ls,ids)]
        vals=[]
        for t,w in enumerate(ww,1):
            val=0
            for link,(x,y) in zip(w,mons):
                z=link
                for p in ps:z*=pv(p,t*x,t*y)
                val+=z
            vals.append(val)
        const=sum((-1)**(t-1)*comb(K+1,t)*v for t,v in enumerate(vals,1))
        assert const==actual(ps)
        ncheck["different-site-products"]+=1

print("PASS",res)
print(ncheck)
