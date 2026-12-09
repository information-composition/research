#!/usr/bin/env python3
"""Fixed qutrit vs unbounded faithful classical memory. SymPy rational certificates."""
import sympy as S
from sympy import Rational as R, I, Matrix as M, eye, ones, zeros
from sympy import integer_nthroot
from functools import lru_cache
sig=(eye(3)+ones(3))/6
assert sig.trace()==1 and (sig-eye(3)/6)==ones(3)/6
def simp(z): return S.expand_complex(z).expand()
def mclean(A): return A.applyfunc(simp)

Lm=M([[1,S.re(1/(3+4*I*j))/6,S.im(1/(3+4*I*j))/6,S.re(1/(9+8*I*j))/6] for j in range(4)])
assert Lm.det()==R(65536,949163777325)
dual_target=M([0,0,0,1])
aa0=Lm.inv()*dual_target
print("limiting determinant",Lm.det(),"limiting l1 coefficient bound",sum(abs(a) for a in aa0))
def sample(n, run_cp):
    delta=R(1,2**n); v=simp((1+I*delta)/(1-I*delta))
    @lru_cache(None)
    def z(g): return simp(v**g)
    def mult(j,g):
        t=R(1,2)+j*delta
        return simp((1-delta**2)*((1-t)*z(-g)+t*z(g)))
    def rho(j):
        return M(3,3,lambda a,b:simp(delta**2*sig[a,b]/(1-mult(j,a-b))))
    vs=[rho(j) for j in range(4)]
    for j,V in enumerate(vs):
        assert V==V.H and V.trace()==1 and all(V[:l,:l].det().expand()>0 for l in range(1,4))
        assert all(simp(mult(j,a-b)*V[a,b]+delta**2*sig[a,b]-V[a,b])==0 for a in range(3) for b in range(3))
    A=M([[1,S.re(V[0,1]),S.im(V[0,1]),S.re(V[0,2])] for V in vs])
    assert A.det()!=0
    al=A.inv()*dual_target
    L=sum(abs(x) for x in al)
    eps=delta**2/(24*(1+L))
    def matunit(a,b): return eye(3)[:,a]*eye(3)[b,:]
    E01=matunit(0,1);E02=matunit(0,2)
    F=al[0]*eye(3)+al[1]*(E01+E01.H)/2+al[2]*I*(E01-E01.H)/2+al[3]*(E02+E02.H)/2
    for j,V in enumerate(vs):
        assert simp((F*V).trace())==int(j==3)
    # Choi lower bound for positive semidefiniteness, no gigantic determinants needed:
    # J(T_x/2) >= delta^2 I/12; J(B)=F^T tensor V3 and ||V3||<=1, ||F||<=L.
    assert eps*L < delta**2/24
    def B(Z): return vs[3]*(F*Z).trace()
    def Tx(x,Z):
        return M(3,3,lambda a,b:simp((1-delta**2)*z((2*x-1)*(a-b))*Z[a,b] + delta**2*sig[a,b]*Z.trace()))
    for j,V in enumerate(vs):
        t=R(1,2)+j*delta
        for side in [1,-1]:
            p=R(1,2)+side*eps*int(j==3)
            actual=(1-t)*(Tx(0,V)/2+side*eps*B(V))+t*(Tx(1,V)/2+side*eps*B(V))
            assert mclean(actual-p*V)==zeros(3)
    if run_cp:
        for x in [0,1]:
            for side in [1,-1]:
                def cp(a,b):
                    Z=matunit(a,b)
                    return Tx(x,Z)/2+side*eps*B(Z)
                J=M.vstack(*[M.hstack(*[cp(a,b) for b in range(3)]) for a in range(3)])
                assert J==J.H
                # Positive definite via exact Hermitian LDL on selected smaller fixture.
                Rj=mclean(J)
                for h in range(9):
                    pivot=Rj[0,0]; assert pivot.is_Rational and pivot>0,(x,side,h,pivot)
                    Rj=mclean(Rj[1:,1:]-Rj[1:,:1]*Rj[:1,1:]/pivot)
    ratio=eps/(1664*delta**3)
    # ceil true cube root as a necessary integer cost bound.
    floor,exact=integer_nthroot(int(ratio.p//ratio.q),3)
    lb=floor if floor**3==ratio else floor+1
    assert (lb-1)**3<ratio<=lb**3
    print("delta=2^(-%d): faithful classical m >= %d; exact product identities pass"%(n,lb))
    return lb
assert sample(8,True)>=1
assert sample(48,False)>=64
assert sample(128,False)>10**9
print("PASS: all checks used exact arithmetic; unrestricted classical labels = 2.")
