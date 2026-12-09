#!/usr/bin/env python3
"""Exact d=2 fixture; Python 3 with SymPy.  No numerical eigensolver or floats."""
import sympy as S
from sympy import Matrix as M, Rational as R, I, eye, zeros

t = S.symbols("t", real=True)
d, s, k = 2, 4, 5
ts = [R(j+1,k+1) for j in range(k)]
eta = R(1,32)
assert sum(ts) == R(5,2)

def vec(A): return M(list(A))
def col_basis(H): return M.hstack(*[vec(h) for h in H])
def Dnorm(H):
    """Depolarizer + shift; interpolate Hermiticity-preserving or real outcome pencils."""
    B=col_basis(H)
    dep=zeros(s); dep[0,0]=1
    N=zeros(s)
    for j in range(s-1): N[j+1,j]=1
    D=[B*dep*B.inv(),B*(dep+eta*N)*B.inv()]
    c=[S.expand(sum((eta**j)*h[j]*t**j for j in range(s))) for h in zip(*[vec(A) for A in H])]
    v=M(c)
    hats=[]
    for i,T in enumerate(ts):
        l=S.Integer(1)
        for h,U in enumerate(ts):
            if i!=h: l *= (t-U)/(T-U)
        hats.append(S.expand(l))
    Bs=[]
    for y in range(k):
        W=zeros(s,1)
        for i,T in enumerate(ts):
            W+=(int(y==i)-R(1,k))*hats[i]*v.subs(t,T)
        W=W.applyfunc(S.expand)
        Wcoef=[W.applyfunc(lambda p:p.coeff(t,j)) for j in range(k)]
        B0=M.hstack(*[Wcoef[j]/eta**j for j in range(s)])*B.inv()
        L=M.hstack(*[zeros(s,1) for _ in range(s-1)],Wcoef[s]/eta**(s-1))*B.inv()
        Bs.append([B0.applyfunc(S.expand),(B0+L).applyfunc(S.expand)])
    for x in range(2):
        assert sum((b[x] for b in Bs),zeros(s))==zeros(s)
    for T in ts:
        assert (((1-T)*D[0]+T*D[1])*v.subs(t,T)-v.subs(t,T)).applyfunc(S.expand)==zeros(s,1)
    return D,Bs,v

X=M([[0,1],[1,0]]);Y=M([[0,-I],[I,0]]);Z=M([[1,0],[0,-1]])
Hq=[eye(2)/2,X,Y,Z]
Hc=[M([R(1,s)]*s)]+[eye(s)[:,j]-eye(s)[:,s-1] for j in range(s-1)]
Dq,Bq,vq=Dnorm(Hq);Dc,Bc,vc=Dnorm(Hc)

def choi(F):
    # J(F)_{(i,a),(j,b)}=F(E_ij)_{a,b}; row-major vec.
    return M(4,4,lambda i,j:F[(i%2)*2+j%2,(i//2)*2+j//2])
def abs_bound(z): return abs(S.re(z))+abs(S.im(z))
def pd_diag(A):
    return A==A.H and all(A[i,i]>sum(abs_bound(A[i,j]) for j in range(A.cols) if j!=i) for i in range(A.rows))
for x in range(2):
    assert pd_diag(choi(Dq[x])); assert min(Dc[x])>0
    assert M([[1,0,0,1]])*Dq[x]==M([[1,0,0,1]])
    assert M([[1]*s])*Dc[x]==M([[1]*s])
for T in ts:
    V=vq.subs(t,T).reshape(2,2); assert V.trace()==1 and pd_diag(V)
    U=vc.subs(t,T); assert sum(U)==1 and min(U)>0

def instrument(D,B,e):
    return [[D[x]/k+e*b[x] for x in range(2)] for b in B]
for exp in range(2,121):
    e=R(1,2**exp)
    Fq=instrument(Dq,Bq,e);Fc=instrument(Dc,Bc,e)
    if all(pd_diag(choi(Fq[y][x])) and min(Fc[y][x])>0 for x in range(2) for y in range(k)): break
else: raise AssertionError("no margin")
assert exp==27 and e==R(1,2**27)
assert vq.subs(t,ts[0]).reshape(2,2)*vq.subs(t,ts[1]).reshape(2,2)!=vq.subs(t,ts[1]).reshape(2,2)*vq.subs(t,ts[0]).reshape(2,2)
Q=M(k,k,lambda i,y:R(1,k)+e*(int(i==y)-R(1,k)))
assert Q.det()==e**(k-1) and Q.rank()==k and min(Q)>0
for x in range(2):
    for F,D in [(Fq,Dq),(Fc,Dc)]:
        assert sum((F[y][x] for y in range(k)),zeros(s))==D[x]
for i,T in enumerate(ts):
    for y in range(k):
        for F,v in [(Fq,vq),(Fc,vc)]:
            V=v.subs(t,T); assert (((1-T)*F[y][0]+T*F[y][1])*V-Q[i,y]*V).applyfunc(S.expand)==zeros(s,1)
# Three-letter, disjoint-pair singular classical helper. Verify that each
# physical-input stochastic converter is valid at both endpoints.
for a,b in [(0,1),(2,3),(4,4)]:
    if a==b: p0=p1=Q[a,:]
    else:
        slope=(Q[b,:]-Q[a,:])/(ts[b]-ts[a]); p0=Q[a,:]-ts[a]*slope; p1=p0+slope
    assert min(p0)>0 and min(p1)>0 and sum(p0)==1 and sum(p1)==1
    for i in (a,b): assert (1-ts[i])*p0+ts[i]*p1==Q[i,:]
# Exact rank constraints from theorem in accompanying manuscript:
# m arbitrary classical labels ⇒ rank(Q) ≤ 2m, m faithful ⇒ rank(Q) ≤ m+1.
assert Q.rank()>2*2 and Q.rank()>3+1
# Perturbing a single coefficient breaks product return (known bad fixture).
bad=Fq[0][0]+eye(4)*e
assert ((1-ts[0])*bad+ts[0]*Fq[0][1])*vq.subs(t,ts[0])!=Q[0,0]*vq.subs(t,ts[0])
print("PASS: exact d=2, s=4, k=5; eta =",eta,", eps = 2^-",exp,sep="")
print("10 Choi blocks positive definite; 10 classical outcome blocks positive;")
print("25 quantum + 25 classical exact product-return identities; 3-label grouping verified.")
print("rank(Q)=5: dim_quantum=2, m_classical_unrestricted=3, m_classical_faithful=4.")
