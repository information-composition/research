#!/usr/bin/env python3
"""Independent exact audit of the fixed-qubit flagship. No candidate code imported.
Run: python -I -B independent_qubit_audit.py  (requires sympy).
"""
import itertools as it
from random import Random
import sympy as s
Q=s.Rational; I=s.I; G=Q(1,1024); E=s.eye(2); Z=s.zeros(2)
S=[E,s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
sigma=(E+Q(5,9)*S[3])/2
A=s.Matrix([[6,3,0,0],[0,6,4,0],[5,5,0,0],[6,2,1,0]])
assert sum(abs(k) for k in A)==38 # Gives the global Choi norm bound 19 by Pauli tensor norm.
B=Q(1,12); phi=Q(5,12)
symbols=list(it.product([0,1],range(3),[-1,1]))   # H or C, axis, sign
count=0
def check(ok):
    global count
    assert bool(ok)
    count+=1
def inp(a,b):
    M=s.zeros(2); M[a,b]=1; return M
def bloch(T): return s.Matrix([(a*T).trace().expand() for a in S])
def mat(v): return (sum((n*k for n,k in zip(v,S)),Z)/2).applyfunc(s.expand)
def cpblock(F): return s.Matrix.vstack(*[s.Matrix.hstack(*[F(inp(i,j)) for j in range(2)]) for i in range(2)])
def posdef(M):
    check(M==M.H)
    for n in range(1,M.rows+1): check(M[:n,:n].det(method='domain-ge')>0)
def total(x,d,R):
    typ,j,h=x
    U=E-I*d*h*S[j+1]
    unit=R if typ else (U*R*U.H)/(1+d*d)
    return ((1-d*d)*unit+d*d*sigma*R.trace()).applyfunc(s.expand)
def extra(x,d,R):
    typ,j,h=x
    Y=d*d*mat(A*bloch(R))
    if typ: Y+=h*d*(S[j+1]*R+R*S[j+1])/4
    return (G*Y).applyfunc(s.expand)
def emit(x,sign,d,R): return (total(x,d,R)/2+sign*extra(x,d,R)).applyfunc(s.expand)
def control(r):
    t=A*s.Matrix([1,*r]); U=s.eye(4); U[0,1:]=-r.T; U[1:,0]=r; U[1:,1:]=-s.eye(3)
    # unknowns h,c solve h-r.c=a, rh-c=b
    v=U.inv()*t
    return v[0],v[1:,:]
def limit(z):
    x,y,Z=z
    # solve the limiting normalized traceless fixed-point equations, not the closed-form vector
    L=s.Matrix([[1,Z,-y],[-Z,1,x],[y,-x,1]])
    r=L.inv()*s.Matrix([0,0,Q(1,3)])
    h,c=control(r)
    nodes=(1,x,y,Z,*c)
    return [nodes[i]*nodes[j] for i,j in it.combinations_with_replacement(range(7),2)]+[h]
def moddet(rows,p):
    A=[[int(s.numer(s.sympify(v)))%p*pow(int(s.denom(s.sympify(v)))%p,-1,p)%p for v in row] for row in rows]
    n=len(A); d=1
    for j in range(n):
        for i in range(j,n):
            if A[i][j]: break
        else: return 0
        if i!=j: A[j],A[i]=A[i],A[j]; d=-d
        v=A[j][j]; d=d*v%p; u=pow(v,-1,p)
        for i in range(j+1,n):
            f=A[i][j]*u%p
            for l in range(j+1,n): A[i][l]=(A[i][l]-f*A[j][l])%p
    return d%p
orig=[(1,i,j) for i in [1,2,3] for j in range(1,7)]+[(1,4,j) for j in range(1,5)]+[(2,1,j) for j in range(1,6)]+[(2,2,1),(3,1,1)]
Rng=Random(743); fresh=[tuple(Q(Rng.randint(-15,15),13) for _ in range(3)) for _ in range(29)]
first=[limit(z) for z in orig]; second=[limit(z) for z in fresh]
d1=moddet(first,1000003); d2=moddet(second,2147483647)
check(d1==672593); check(d2!=0)
# Negative fixture: silently replacing the last column with a quadratic destroys rank.
check(moddet([r[:-1]+[r[0]+2*r[12]-3*r[4]] for r in second],2147483647)==0)
print("Published-node determinant mod 1000003:",d1)
print("Fresh nodes determinant mod 2147483647:",d2)
# Directly make each Choi from E_ij and check Sylvester & TP, not using a transfer-matrix Choi.
for d in (Q(1,2),Q(1,7),Q(1,251)):
    for x in symbols:
        for sign in (1,-1): posdef(cpblock(lambda M:emit(x,sign,d,M)))
        for i,j in it.product(range(2),repeat=2):
            M=inp(i,j); check((emit(x,1,d,M)+emit(x,-1,d,M)).trace()==M.trace())
print("72 endpoint branch Choi matrices are strictly positive at three deltas; sums TP.")
# One nontrivial parameter value: solve the stationary linear equations from the 12 physical
# maps in matrix form, then solve for controls, then test the full operator equations.
d=Q(1,251)
trans={x:s.Matrix.hstack(*[bloch(total(x,d,T/2)) for T in S]) for x in symbols}
negative=False
for z in orig+fresh[:6]+[(0,0,0)]:
    p0={x:B+(0 if x[0] else x[2]*d*phi*z[x[1]]) for x in symbols}
    T=sum((p0[x]*trans[x] for x in symbols),s.zeros(4))
    r=(s.eye(3)-T[1:,1:]).inv()*T[1:,0]; rho=mat([1,*r]); posdef(rho)
    check(r.dot(r)<=Q(25,81))
    h,c=control(r)
    p={x:p0[x]+(x[2]*d*c[x[1]] if x[0] else 0) for x in symbols}
    check(sum(p.values())==1 and min(p.values())>0)
    for sign in [-1,1]:
        q=Q(1,2)+sign*G*d*d*h
        check(0<q<1)
        target=q*rho
        o=sum((p[x]*emit(x,sign,d,rho) for x in symbols),Z)
        check((o-target).applyfunc(s.expand)==Z)
        # A blunder with a transposed Pauli-Y/branch label is observable in actual product law.
        if (o-target.T).applyfunc(s.expand)!=Z: negative=True
check(negative)
print("36 stationary rational qubits, independent-product identities for all 72 outputs.")
# Class-splitting negative control: mixing class output laws can fit a mean, but does
# not give exact independent product return. Transient state has no stationary weight.
K=s.Matrix([[Q(1,4),Q(1,4),0,0,1],[Q(3,4),Q(3,4),0,0,0],[0,0,Q(2,3),Q(2,3),0],[0,0,Q(1,3),Q(1,3),0],[0,0,0,0,0]])
R=s.Matrix([Q(1,8),Q(3,8),Q(1,3),Q(1,6),0]); check(K*R==R)
Kp=K*s.diag(Q(1,3),Q(1,3),Q(2,3),Q(2,3),Q(1,2)); chk=Kp*R; check(sum(chk)==Q(1,2)); check(chk!=Q(1,2)*R)
print("Mixture-of-class loophole negative control passed.")
print("PASS",count,"exact assertions.")
