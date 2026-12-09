"""Hereditary charge filtration and nonordinary singular ternary controls: exact rationals only."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
import sympy as S
from sympy import Matrix as Mat
R=S.Rational;n=0
def ck(v):
    global n
    assert bool(v)
    n+=1
def eq(a,b):
    for v in a-b:ck(v==0)
def norm(v):return [R(a)/sum(v) for a in v]
def scale(K):return K/K.trace()
def kron(*a):return S.kronecker_product(*a)
def e(i,k):return S.eye(k)[:,i]
def meet(A,B):
    z=A.row_join(-B).nullspace()
    return Mat.hstack(*(A*w[:A.cols,:] for w in z)) if z else S.zeros(A.rows,0)
def hlp(P,Q):
    """Exact bistochastic source-to-target map by rational T transforms."""
    n=len(P);p=list(P);q=list(Q);src=[(p[i],list(S.eye(n)[:,i])) for i in range(n)]
    target=sorted(range(n),key=lambda j:-q[j]);rows={}
    for y in target:
        src=sorted(src,key=lambda z:-z[0]);v=q[y]
        if any(a==v for a,c in src):
            ind=next(i for i,(a,c) in enumerate(src) if a==v);_,rows[y]=src.pop(ind);continue
        h=next(i for i in range(len(src)-1) if src[i][0]>v>src[i+1][0])
        a,va=src[h];b,vb=src[h+1];t=(v-b)/(a-b)
        rows[y]=[t*x+(1-t)*u for x,u in zip(va,vb)]
        rem=[(1-t)*x+t*u for x,u in zip(va,vb)]
        src=src[:h]+[(a+b-v,rem)]+src[h+2:]
    T=Mat([rows[y] for y in range(n)]).T
    ck(T*Mat.ones(n,1)==Mat.ones(n,1) and T.T*Mat.ones(n,1)==Mat.ones(n,1) and min(T)>=0)
    eq(T.T*Mat(P),Mat(Q));return T
