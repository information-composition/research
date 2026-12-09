#!/usr/bin/env python3
"""Exact finite certificates for fixed-qubit/unrestricted-classical separation.
No floats. Requires SymPy. Default replays function independence, Choi positivity
and exact product output. The uniform-in-m argument is in the accompanying proof.
"""
import sympy as S
from sympy import Matrix as M, Rational as R, I, eye, zeros
from itertools import combinations_with_replacement
from functools import lru_cache
T=M([[6,3,0,0],[0,6,4,0],[5,5,0,0],[6,2,1,0]])
b=R(1,12); phi=R(5,12); gamma=R(1,1024)
P=[eye(2),M([[0,1],[1,0]]),M([[0,-I],[I,0]]),M([[1,0],[0,-1]])]
sigma=(P[0]+R(5,9)*P[3])/2
assert sigma.eigenvals()=={R(7,9):1,R(2,9):1}

def clean(A):return A.applyfunc(S.expand)
def dat(z,delta):
    z=M(z); hfac=(1-delta**2)/(1+delta**2)
    al=1+8*b*hfac;be=4*phi*hfac
    u=z*be/al;w=M([0,0,R(5,9)/al])
    r=(w+u.cross(w)+u.dot(w)*u)/(1+u.dot(u))
    assert (al*r-be*z.cross(r))==M([0,0,R(5,9)])
    a,*bb=list(T*M([1,*r]));B=M(bb)
    h=(a-B.dot(r))/(1-r.dot(r));c=h*r-B
    assert a+c.dot(r)==h and B+c==h*r
    return r,h,c

Z=[(1,1,j) for j in range(1,7)]+[(1,2,j) for j in range(1,7)]+[(1,3,j) for j in range(1,7)]+[(1,4,j) for j in range(1,5)]+[(2,1,j) for j in range(1,6)]+[(2,2,1),(3,1,1)]
def aug(z):
    _,h,c=dat(z,R(0));f=[1,*z,*c]
    return [S.Rational(x*y) for x,y in combinations_with_replacement(f,2)]+[h]
p=1000003
assert S.isprime(p)
M29=M([aug(z) for z in Z])
AM=M29.applyfunc(lambda q:int(q.p)*pow(int(q.q),-1,p)%p)
det=AM.det(method='domain-ge')%p
assert det==672593
print("29 independent rational functions: nonzero modular determinant",det,"mod",p)

def B0(Z):
    co=T*M([(pa*Z).trace() for pa in P])
    return clean(sum((co[j]*P[j]/2 for j in range(4)),zeros(2)))
def J(a,Z):return (P[a+1]*Z+Z*P[a+1])/2
def choi(fn):
    return clean(M.vstack(*[M.hstack(*[fn(eye(2)[:,i]*eye(2)[j,:]) for j in range(2)]) for i in range(2)]))
Ch=choi(B0)
norm=max(sum(abs(S.re(x))+abs(S.im(x)) for x in Ch[i,:]) for i in range(4))
assert norm==19 and 19*gamma+gamma**2 < R(1,18)
delta=R(1,2048)
tags=[(typ,a,pm) for typ in ("H","C") for a in range(3) for pm in (-1,1)]
def total(tag,Z):
    typ,a,pm=tag
    if typ=="H":
        U=P[0]-I*pm*delta*P[a+1]
        UZU=U*Z*U.H/(1+delta**2)
    else:UZU=Z
    return clean((1-delta**2)*UZU+delta**2*sigma*Z.trace())
def branch(tag,side,Z):
    typ,a,pm=tag
    ret=total(tag,Z)/2+side*gamma*delta**2*B0(Z)
    if typ=="C":ret+=side*pm*gamma*delta*J(a,Z)/2
    return clean(ret)
for tag in tags:
    for side in (-1,1):
        A=choi(lambda Z:branch(tag,side,Z))
        assert A==A.H
        for j in range(4):
            pivot=A[0,0];assert pivot.is_Rational and pivot>0
            A=clean(A[1:,1:]-A[1:,:1]*A[:1,1:]/pivot)
for z in Z + [(R(1,2),R(1,2)**15,R(1,2)**225)]:
    r,h,c=dat(z,delta);rho=(eye(2)+sum((r[a]*P[a+1] for a in range(3)),zeros(2)))/2
    assert rho.trace()==1 and rho.det().expand()>0
    prob=[b+delta*pm*(phi*z[a] if typ=="H" else c[a]) for typ,a,pm in tags]
    assert sum(prob)==1 and min(prob)>0
    for side in (-1,1):
        out=sum((p0*branch(tag,side,rho) for p0,tag in zip(prob,tags)),zeros(2))
        q=R(1,2)+side*gamma*delta**2*h
        assert 0<q<1 and clean(out-q*rho)==zeros(2)
print("Exact qubit fixture: 24 positive-definite Choi blocks, 60 product-return equations, all rows positive.")
print("PASS; the diverging classical cost uses the generic / explicit-node third-derivative argument.")
