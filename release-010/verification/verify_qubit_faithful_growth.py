"""Exact controls for minimal-dimensional faithful/nerve-preserving catalyst size divergence.

Uses an actual two-outcome qubit instrument on two inputs. No floats, convex
optimization, or asserted empirical universal lower bound.
"""
import sympy as S
from itertools import product
from math import gcd
R=S.Rational; I=S.I
p=[S.eye(2),S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
M=S.Matrix([[-R(161,32),0,R(53,8),R(161,8)],
            [0,0,0,0],
            [-R(19,24),0,R(1,2),R(19,6)],
            [-R(1,8),0,-R(3,2),R(1,2)]])
V=(R(5,3)*p[0]+R(1,8)*p[2]+R(1,24)*p[3])/2
kappa=R(1,2048)
checks=0
def assert_(cond):
    global checks
    assert bool(cond);checks+=1
def eq(a,b):
    if isinstance(a,S.MatrixBase):
        for i,j in product(range(a.rows),range(a.cols)):
            assert_(S.expand(a[i,j]-b[i,j])==0)
    else: assert_(S.expand(a-b)==0)
def coeff(Z):
    return S.Matrix([S.trace(P*Z).expand() for P in p])
def mat(v): return sum((v[i]*P for i,P in enumerate(p)),S.zeros(2))/2
def B(Z):return mat(M*coeff(Z)).applyfunc(S.expand)
def J(Z):return (V*Z+Z*V).applyfunc(S.expand)
def unit(k,l):
    E=S.zeros(2);E[k,l]=1;return E
def choi(f):
    return sum((S.kronecker_product(unit(k,l),f(unit(k,l))) for k,l in product(range(2),range(2))),S.zeros(4)).applyfunc(S.expand)
def pd(A):
    eq(A,A.adjoint())
    for r in range(1,A.rows+1):
        det=S.expand(A[:r,:r].det());assert_(det.is_real and det>0)
delta_samples=[R(1,12),R(1,19),R(1,256),R(1,2**48),R(1,2**128)]
states=[mat(S.Matrix([1,0,R(j,4*(1+j*j)),R(1,4*(1+j*j))])) for j in range(4)]
# Direct exact product pencil, independent of δ.
for j,T in enumerate(states):
    eq(S.trace(T),1);pd(T)
    eq(B(T)+j*J(T),int(j==3)*T)
    eq(T.T.conjugate(),T)
    assert_(S.expand((T-R(3,8)*p[0]).det())>=0)
assert_(sum(abs(x) for x in M)/2<20)
assert_(S.trace(V.adjoint()*V)<4)
eq(choi(J),sum((S.Matrix([W[r,c] for c in range(2) for r in range(2)])*S.Matrix([Y[r,c] for c in range(2) for r in range(2)]).adjoint() for W,Y in ((V,p[0]),(p[0],V))),S.zeros(4)))
assert_(kappa*28+32*kappa**2 < R(1,32))
for delta in delta_samples:
    Delta=delta*(3-delta**2)/(4*(1-delta**2))
    assert_(delta/2<Delta<=delta)
    sigma=(p[0]+((3-delta**2)/(4*(1+delta**2)))*p[3])/2
    pd(sigma-R(1,8)*p[0])
    U=[p[0]-I*delta*p[1],p[0]+I*delta*p[1]]
    def T(x,Z):return (((1-delta**2)/(1+delta**2))*U[x]*Z*U[x].adjoint()+delta**2*S.trace(Z)*sigma).applyfunc(S.expand)
    def A(s,x,Z):return (T(x,Z)/2+s*kappa*delta**2*(B(Z)+(2*x-1)*J(Z)/(2*Delta))).applyfunc(S.expand)
    for x in [0,1]:
        eq(U[x].adjoint()*U[x],(1+delta**2)*p[0])
        for E in (unit(k,l) for k,l in product(range(2),range(2))):
            eq(A(1,x,E)+A(-1,x,E),T(x,E));eq(S.trace(T(x,E)),S.trace(E))
        for s in [1,-1]:
            C=choi(lambda Z:A(s,x,Z))
            pd(C)
            # Strict Choi margin proved in paper; verify actual stronger fixture.
            pd(C-(delta**2/32)*S.eye(4))
    probs=[]
    for j,rho in enumerate(states):
        t=R(1,2)+j*Delta
        assert_(R(1,4)<=t<=R(3,4))
        eq((1-t)*T(0,rho)+t*T(1,rho),rho)
        q=R(1,2)+kappa*delta**2*int(j==3)
        probs.append(q)
        for s in [1,-1]:
            eq((1-t)*A(s,0,rho)+t*A(s,1,rho),(q if s==1 else 1-q)*rho)
    eq(probs[3]-3*probs[2]+3*probs[1]-probs[0],kappa*delta**2)
    # Rational lower bound: m^3>=1/(2048*1664*δ), conservatively using Δ<=δ.
    limit=kappa/(1664*delta)
    lo,hi=0,1
    while hi**3<limit:hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**3>=limit:hi=mid
        else:lo=mid
    assert_((hi-1)**3<limit<=hi**3)
    print('delta',delta,'faithful (or full-nerve-preserving) m >=',hi)
print('PASS:',checks,'exact assertions; four fixed uniformly faithful qubits, five rational deltas, full product-return and Choi margins.')
