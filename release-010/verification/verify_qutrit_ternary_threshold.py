"""Exact qutrit ternary-input size-divergence instrument and pole obstruction."""
from itertools import product
import sympy as S
R=S.Rational; I=S.I
d=3; eye=S.eye(d); D=S.diag(-1,0,1); sigma=(eye+S.ones(d))/6
F=S.Matrix([[0,-6*I,-12*I],[6*I,0,0],[12*I,0,0]])
lam=R(1,64); kappa=R(1,4096)
checks=0
def chk(cond):
 global checks
 assert bool(cond); checks+=1
def eq(a,b):
 if isinstance(a,S.MatrixBase):
  for i,j in product(range(a.rows),range(a.cols)): chk(S.expand(a[i,j]-b[i,j])==0)
 else:chk(S.expand(a-b)==0)
def L(Z):return (-I*(D*Z-Z*D)).applyfunc(S.expand)
def B(Z):return (S.trace(F*Z)*sigma-4*L(Z)).applyfunc(S.expand)
def c(t):return 2/(1+t*t)+2/(1+4*t*t)
def h(t):return -2*t/(1+t*t)-8*t/(1+4*t*t)
def H(t):return S.Matrix(d,d,lambda a,b:S.cancel(sigma[a,b]/(1+I*(a-b)*t))).applyfunc(S.expand_complex)
def E(a,b):
 M=S.zeros(d);M[a,b]=1;return M
def choi(g):
 return sum((S.kronecker_product(E(a,b),g(E(a,b))) for a,b in product(range(d),repeat=2)),S.zeros(d*d)).applyfunc(S.expand)
def pd(A):
 eq(A,A.adjoint())
 for m in range(1,A.rows+1):
  p=S.expand(A[:m,:m].det(method='bareiss')); chk(p.is_real and p>0)
# all universal scalar identities in a rational function field
t=S.symbols('t', real=True)
Hr=H(t)
chk(S.simplify(c(t)-4-t*h(t))==0)
for a,b in product(range(d),repeat=2):
 chk(S.simplify((Hr-t*L(Hr)-sigma)[a,b])==0)
 chk(S.simplify((B(Hr)+c(t)*L(Hr)-h(t)*Hr)[a,b])==0)
# Pole test: exact coefficient rank of 7 rational functions over denominator squared.
q=1+5*t*t+4*t**4
poly=[S.Poly(S.cancel(f*q*q),t) for f in [1,t,c(t),t*t,t*c(t),c(t)**2,h(t)]]
chk(max(f.degree() for f in poly)<=10)
C=S.Matrix([[f.nth(i) for f in poly] for i in range(11)])
chk(C.rank()==7)
# Explicit 11 rational nodes certificate; independently eliminate all possible quadratic evaluation.
pts=[R(i,12) for i in range(1,12)]
M=S.Matrix([[1,x,c(x),x*x,x*c(x),c(x)**2,h(x)] for x in pts])
chk(M[:,:6].rank()==6);chk(M.rank()==7)
chk(max(sum(abs(x) for x in row) for row in F.tolist())==18)
chk(S.trace(D**2)==2)
chk(16*R(1,64)**2+36*kappa<R(1,24))
# CP actual instruments at finite deltas; test every branch, not only averages.
for delta in [R(1,216),R(1,4096),R(1,2**32)]:
 ss=[lam,-lam,S.S.Zero]; ee=[R(1,6),R(1,6),-R(1,3)]
 def T(x,Z):return ((1-delta**2)*Z+delta**2*S.trace(Z)*sigma+delta*ss[x]*L(Z)).applyfunc(S.expand)
 def A(s,x,Z):return (T(x,Z)/2+s*kappa*delta**2*B(Z)+s*kappa*delta*ee[x]*L(Z)).applyfunc(S.expand)
 for x in range(3):
  for a,b in product(range(d),repeat=2):
   Q=E(a,b)
   eq(A(1,x,Q)+A(-1,x,Q),T(x,Q));eq(S.trace(T(x,Q)),S.trace(Q))
  for s in (-1,1):
   C=choi(lambda Z:A(s,x,Z)); pd(C-delta**2*S.eye(9)/24)
 for tt in pts+[R(0),R(1),R(7,23),R(-3,17)]:
  ww=H(tt);pd(ww)
  for a in range(d):chk(S.re(ww[a,a])==R(1,3))
  eq(S.trace(ww),1);eq(S.trace(F*ww),h(tt))
  pp=[R(1,3)+delta*(tt/(2*lam)+c(tt)),R(1,3)+delta*(-tt/(2*lam)+c(tt)),R(1,3)-2*delta*c(tt)]
  chk(min(pp)>=R(1,6));eq(sum(pp),1)
  eq(sum((pp[x]*T(x,ww) for x in range(3)),S.zeros(d)),ww)
  eq(B(ww)+c(tt)*L(ww),h(tt)*ww)
  for s in (-1,1):
   prob=R(1,2)+s*kappa*delta**2*h(tt);chk(0<prob<1)
   eq(sum((pp[x]*A(s,x,ww) for x in range(3)),S.zeros(d)),prob*ww)
 print('delta',delta,'actual Choi and matrix product controls pass')
print('PASS:',checks,'exact assertions.')
