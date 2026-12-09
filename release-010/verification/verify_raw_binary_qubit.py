"""Exact controls for raw binary-input, single-successful-output qubit catalyst size.

Includes the irreducible cubic eliminant identity, rational nodes, CP capacity
and uniform spectral floor controls, and a nontrivial raw reducible-class trap.
"""
from itertools import product
import sympy as S
Q=S.Rational; I=S.I
eye=S.eye(2); X=S.Matrix([[0,1],[1,0]])
phase=(3+4*I)/5
U=S.diag(1,phase)
sigma=(eye+X/2)/2
checks=0
def ck(x):
 global checks
 assert bool(x);checks+=1
def eq(a,b):
 if isinstance(a,S.MatrixBase):
  for i,j in product(range(a.rows),range(a.cols)): ck(S.cancel(S.expand(a[i,j]-b[i,j]))==0)
 else: ck(S.cancel(S.expand(a-b))==0)
def E(i,j):
 m=S.zeros(2);m[i,j]=1;return m
def choi(A):return sum((S.kronecker_product(E(i,j),A(E(i,j))) for i,j in product(range(2),range(2))),S.zeros(4)).applyfunc(S.expand)
def op(A):return S.Matrix.hstack(*[S.Matrix([A(E(i,j))[a,b] for a,b in product(range(2),range(2))]) for i,j in product(range(2),range(2))]).applyfunc(S.expand)
def psd(M):
 eq(M,M.adjoint())
 for n in range(1,M.rows+1):
  from itertools import combinations
  for ix in combinations(range(M.rows),n):
   d=S.simplify(M.extract(ix,ix).det());ck(d.is_real and d>=0)
x,w,v,t=S.symbols('x w v t', real=True)
eq(U.adjoint()*U,eye);psd(sigma-eye/4)
# Algebraic integer obstruction: z+z^-1 rational, nonintegral.
eq(phase+1/phase,Q(6,5));ck(not (phase+1/phase).is_integer)
for eps in [Q(1,2),Q(1,20),Q(1,10**5),Q(2,3)]:
 a=1-eps; e=1-eps/2; nu=eps/4; c=nu/4; effect=e*eye+nu*X
 def A0(Z):return (a*U*Z*U.adjoint()).applyfunc(S.expand)
 def A1(Z):return (S.trace(effect*Z)*sigma).applyfunc(S.expand)
 psd(effect-a*eye);psd(eye-effect);psd(choi(A0));psd(choi(A1))
 eq(op(A0).trace(),a*(2+Q(6,5)))
 quad=w**2-6*a*w/5+a*a
 p0=(w-a)*quad
 p1=e*quad+c*(w-a)*(2*w-6*a/5)
 # gcd=1 over C via the roots of p0 (direct evaluations of its three distinct linear factors).
 for z in (a,a*phase,a*S.conjugate(phase)):
  ck(S.cancel(p1.subs(w,z))!=0)
 eq(S.gcd(S.Poly(p0,w),S.Poly(p1,w)).as_expr(),1)
 # x-variable raw total char, with the fourth eigenvalue a(1-t).
 P=S.cancel((1-t)**3*(p0-(t/(1-t))*p1).subs(w,x/(1-t)))
 P=S.Poly(P,x,t).as_expr(); ck(S.Poly(P,x).degree()==3); ck(S.Poly(P,x,t).total_degree()==3)
 eq(((x* S.eye(4)-((1-t)*op(A0)+t*op(A1))).det(method='domain-ge')).expand(),((x-a*(1-t))*P).expand())
 for z in [a,a*phase,a*S.conjugate(phase)]:eq(P.subs({x:z,t:0}),0)
 nodes=[]
 for n in range(1,14):
  u=a+Q(n,15)
  V=S.cancel((p0/p1).subs(w,u));tt=S.cancel(V/(1+V));ll=S.cancel((1-tt)*u)
  ck(V>0 and 0<tt<1);ck(a<=ll<1);ck(tt not in nodes);nodes.append(tt)
  H=S.Matrix([[Q(1,2),(u-a)/(4*(u-a*S.conjugate(phase)))],[(u-a)/(4*(u-a*phase)),Q(1,2)]]).applyfunc(S.simplify)
  psd(H-eye/4);eq(S.trace(H),1)
  eq(S.trace(effect*H),(u-a)*(p1/p0).subs(w,u))
  eq((1-tt)*A0(H)+tt*A1(H),ll*H)
  eq(P.subs({x:ll,t:tt}),0)
  eq((1-tt)*a+tt*S.trace(effect*H),ll)
 ck(all(nodes[j]<nodes[j+1] for j in range(len(nodes)-1)))
 print('epsilon',eps,'13 rational hypotheses: exact success product, Choi, cubic factor, spectrum at endpoint.')
# In raw comparison a positive eigenvector need not be supported on closed classes.
# Here state 0 is active source SCC and feeds state 1; restricting to the active
# source gives eigenvalue 1/2, but the sink's diagonal block has radius 1/4.
B=S.Matrix([[Q(1,2),0],[Q(1,8),Q(1,4)]])
r=S.Matrix([Q(2,3),Q(1,3)])
eq(B*r,r/2);ck(B[1,0]>0);ck(B[0,1]==0)
ck(sum(B[:,0])<=1 and sum(B[:,1])<=1)
ck(B[0,0]==Q(1,2) and B[1,1]!=Q(1,2))
print('PASS:',checks,'exact controls.')
