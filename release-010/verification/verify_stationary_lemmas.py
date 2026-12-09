"""Fresh stationary-tree and common-support controls for the integrated proof."""
from sympy import Matrix, Rational as R, Integer, zeros, eye, ones, expand, cancel, diff, Symbol, kronecker_product, I, diag
from itertools import product
from collections import Counter
from math import comb
import random
C=Counter()
def ok(x,cat):
    assert bool(x),cat;C[cat]+=1
def eq(A,B,cat):
    if isinstance(A,Matrix):
        for x in A-B:ok(cancel(x)==0,cat)
    else:ok(cancel(A-B)==0,cat)
rng=random.Random(9022026)
t=Symbol('t')
def arborescences(n,root):
    others=[i for i in range(n) if i!=root]
    for targets in product(range(n),repeat=n-1):
        successors=dict(zip(others,targets))
        if any(i==j for i,j in successors.items()):continue
        good=True
        for s in others:
            v=s; seen=set()
            while v!=root and v not in seen:
                seen.add(v);v=successors[v]
            if v!=root:good=False;break
        if good:yield list(successors.items())
for X in (2,3,4):
    # Positive row affine line stays at least 1/(2X) on [0,1].
    pstar=[R(1,X)]*X; v=[R(1,3*X),-R(1,3*X)]+[Integer(0)]*(X-2)
    p=[pstar[i]+t*v[i] for i in range(X)];al=R(1,2*X)
    for n in (1,2,3,4,5):
        for eps in [R(1),R(1,10**15)]:
            T=[];A=[]
            for x in range(X):
                M=Matrix(n,n,lambda i,j:eps*R(rng.randint(1,7),10*n) if i!=j else 0)
                for j in range(n):M[j,j]=1-sum(M[:,j])
                ok(all(z>0 for z in M),"positive input endpoints")
                plus=Matrix(n,n,lambda i,j:M[i,j]*R(rng.randint(1,9),10))
                T.append(M); A.append(plus)
            TT=sum((p[x]*T[x] for x in range(X)),zeros(n));AA=sum((p[x]*A[x] for x in range(X)),zeros(n))
            UU=zeros(n,1)
            for root in range(n):
                tr=list(arborescences(n,root))
                # Cayley count incl singleton tree.
                ok(len(tr)==(1 if n==1 else n**(n-2)),"all directed rooted trees")
                val=0
                for edges in tr:
                    term=1
                    for a,b in edges:term*=TT[b,a]
                    val+=term
                UU[root]=expand(val)
            DD=expand(sum(UU))
            NP=expand((ones(1,n)*AA*UU)[0]);NM=expand(DD-NP)
            eq(TT*UU,UU,"actual symbolic stationary tree")
            B=n*max(abs(x) for x in v)/al
            for ti in (R(0),R(1,7),R(2,3),R(1)):
                dv=[DD.diff(t,j).subs(t,ti) for j in range(4)]
                nv=[NP.diff(t,j).subs(t,ti) for j in range(4)]
                mv=[NM.diff(t,j).subs(t,ti) for j in range(4)]
                ok(dv[0]>0 and nv[0]>0 and mv[0]>0,"real positive tree denominator")
                q=[nv[0]/dv[0]]
                for j in range(1,4):
                    for arr in [dv,nv,mv]:ok(abs(arr[j])<=B**j*arr[0],"uniform positive polynomial derivatives")
                    q.append((nv[j]-sum(comb(j,k)*q[k]*dv[j-k] for k in range(j)))/dv[0])
                    ok(abs(q[j])<=[1,2,6,26][j]*B**j,"uniform quotient derivative recurrence")
                for j in range(4):
                    eq(nv[j]+mv[j],dv[j],"complementary positive numerators")
                w=UU.subs(t,ti)/dv[0]
                eq(TT.subs(t,ti)*w,w,"stationary distribution")
                eq((ones(1,n)*AA.subs(t,ti)*w)[0],q[0],"actual emitted probability")
# Reducible graph, actual trace-only false positive.
T0=diag(R(1,2),R(2,3),R(1,3),R(4,5),0)
T1=diag(R(3,5),R(3,4),R(2,5),R(3,8),0)
for T in (T0,T1):
    for i,j in [(0,1),(1,0),(2,3),(3,2)]:T[i,j]=1-T[j,j]
    T[0,4]=R(1,2);T[2,4]=R(1,2)
for ti in (R(1,5),R(2,3),R(9,10)):
    T=(1-ti)*T0+ti*T1
    B=T[:2,:2];b=Matrix([B[0,1],B[1,0]]);b/=sum(b)
    D=T[2:4,2:4];d=Matrix([D[0,1],D[1,0]]);d/=sum(d)
    R0=Matrix([*b,0,0,0]);R1=Matrix([0,0,*d,0])
    S=R(2,5)*R0+R(3,5)*R1
    eq(T*S,S,"two closed classes plus transient")
    Ap=T*diag(R(1,4),R(1,4),R(3,4),R(3,4),R(1,2))
    q=(ones(1,5)*Ap*S)[0]
    ok(Ap*S!=q*S,"scalar trace match does not imply product return")
    eq((Ap*R0)[:2,:],R(1,4)*b,"class 0 exact restricted law")
    eq((Ap*R1)[2:4,:],R(3,4)*d,"class 1 exact restricted law")
# Nonorthogonal singular quantum supports. Multiplicity identity, internal reset.
# T_x=Id_{mult} tensor Reset(sigma_x) on two qubits.
def reset_local(A,sg):
    out=zeros(4)
    for i,j in product(range(2),repeat=2):
        block=A[2*i:2*i+2,2*j:2*j+2]
        out[2*i:2*i+2,2*j:2*j+2]=block.trace()*sg
    return out
sig0=Matrix([[R(3,5),I/10],[-I/10,R(2,5)]])
sig1=Matrix([[R(2,5),R(1,9)],[R(1,9),R(3,5)]])
lines=[Matrix([1,0]),Matrix([1,1]),Matrix([1,I])]
P=[l*l.conjugate().T/(l.conjugate().T*l)[0] for l in lines]
ts=[R(1,5),R(4,9),R(7,10)]
Hs=[kronecker_product(p,(1-ti)*sig0+ti*sig1) for p,ti in zip(P,ts)]
for i,j in [(0,1),(1,2),(0,2)]:ok((P[i]*P[j]).trace()>0,"overlapping nonorthogonal original supports")
for H,ti in zip(Hs,ts):
    ok(H.rank()==2,"singular original witness")
    eq((1-ti)*reset_local(H,sig0)+ti*reset_local(H,sig1),H,"singular stationary supports")
    q=(1-ti)*R(1,3)+ti*R(2,3)
    A=(1-ti)*R(1,3)*reset_local(H,sig0)+ti*R(2,3)*reset_local(H,sig1)
    # This naive scalar-emission weighting is NOT generally a returned product.
    # Use a common outcome-independent internal reset per averaged row, e.g.
    # branch scalar fixed 2/5 at both physical inputs.
    A=R(2,5)*((1-ti)*reset_local(H,sig0)+ti*reset_local(H,sig1))
    eq(A,R(2,5)*H,"actual product witness on singular supports")
    for j in range(2):
        block=H[2*j:2*j+2,2*j:2*j+2]
        if block.trace()>0:
            b=block/block.trace()
            eq((1-ti)*sig0+ti*sig1,b,"reducing sector compression")
pstar=R(2,5);avg=(1-pstar)*sig0+pstar*sig1
G=sum((kronecker_product(p,avg) for p in P),zeros(4))/len(P)
ok(G.rank()==4,"common-reference sum is faithful despite singular nonorthogonal supports")
eq((1-pstar)*reset_local(G,sig0)+pstar*reset_local(G,sig1),G,"faithful reference stationary")
print("TOTAL",sum(C.values()),"fresh exact stationary lemma assertions")
for key,val in sorted(C.items()):print(key,val)
