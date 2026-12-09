"""Independent exact arithmetic qubit size construction: no SymPy,
no producer imports. Gaussian Fraction Choi/LDL and actual Markov trees."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb
from collections import Counter
rng=Random(160241);ct=0;stats=Counter()
def ck(x,msg=""):
 global ct
 ct+=1;assert x,msg
def g(a=0,b=0):return(F(a),F(b))
O=g();I=g(0,1);ONE=g(1)
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def neg(a):return(-a[0],-a[1])
def sub(a,b):return add(a,neg(b))
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return(a[0],-a[1])
def div(a,b):
 z=b[0]**2+b[1]**2;v=mul(a,conj(b));return(v[0]/z,v[1]/z)
def sm(v):
 z=O
 for a in v:z=add(z,a)
 return z
def eye(n):return [[g(i==j)for j in range(n)]for i in range(n)]
def unit(n,i,j):return [[g(a==i and b==j)for b in range(n)]for a in range(n)]
def madd(A,B):return [[add(a,b)for a,b in zip(x,y)]for x,y in zip(A,B)]
def msub(A,B):return [[sub(a,b)for a,b in zip(x,y)]for x,y in zip(A,B)]
def msc(A,z):return [[mul(a,z)for a in row]for row in A]
def mm(A,B):return [[sm(mul(a,b)for a,b in zip(row,col))for col in zip(*B)]for row in A]
def adj(A):return [[conj(a)for a in row]for row in zip(*A)]
def tr(A):return sm(A[i][i]for i in range(len(A)))
def lin(A,co):
 z=[[O for a in A[0][0]]for row in A[0]]
 for M,c in zip(A,co):z=madd(z,msc(M,c))
 return z
def eq(A,B,msg=""):
 for x,y in zip(A,B):
  for a,b in zip(x,y):ck(a==b,msg)
def spd(A):
 eq(A,adj(A));M=[list(r)for r in A];n=len(A)
 for i in range(n):
  p=M[i][i];ck(p[1]==0 and p[0]>0,"exact strict LDL pivot")
  for j in range(i+1,n):
   for k in range(i+1,n):M[j][k]=sub(M[j][k],div(mul(M[j][i],M[i][k]),p))
def choi(f):
 C=[[O for j in range(4)]for i in range(4)]
 for i,j in product(range(2),repeat=2):
  M=f(unit(2,i,j))
  for a,b in product(range(2),repeat=2):C[2*i+a][2*j+b]=M[a][b]
 return C
def outer(v,w):return [[mul(a,conj(b))for b in w]for a in v]
def vec(A):return [A[i][j]for j in range(len(A))for i in range(len(A))]
pa=[eye(2),[[O,ONE],[ONE,O]],[[O,neg(I)],[I,O]],[[ONE,O],[O,g(-1)]]]
M=[[F(-161,32),0,F(53,8),F(161,8)],[0,0,0,0],[F(-19,24),0,F(1,2),F(19,6)],[F(-1,8),0,F(-3,2),F(1,2)]]
V=lin(pa,[g(F(5,6)),O,g(F(1,16)),g(F(1,48))]);kap=F(1,2048)
def mat(v):return lin(pa,[div(x,g(2))for x in v])
def coeff(A):return [tr(mm(s,A))for s in pa]
def B0(A):
 v=coeff(A);return mat([sm(mul(g(a),b)for a,b in zip(row,v))for row in M])
def J(A):return madd(mm(V,A),mm(A,adj(V)))
states=[mat([ONE,O,g(F(j,4*(1+j*j))),g(F(1,4*(1+j*j)))])for j in range(4)]
for j,H in enumerate(states):
 ck(tr(H)==ONE);eq(H,adj(H));spd(H)
 eq(madd(B0(H),msc(J(H),g(j))),msc(H,g(j==3)),"full four-node pencil")
 # Uniform eigenvalue bound directly by exact 2x2 principal minors.
 for C in (msub(H,msc(eye(2),g(F(3,8)))),msub(msc(eye(2),g(F(5,8))),H)):
  ck(C[0][0][0]>=0 and C[1][1][0]>=0)
  det=sub(mul(C[0][0],C[1][1]),mul(C[0][1],C[1][0]));ck(det[1]==0 and det[0]>=0)
eq(choi(J),madd(outer(vec(V),vec(eye(2))),outer(vec(eye(2)),vec(V))))
ck(sum(abs(a)for row in M for a in row)/2<20)
ck(tr(mm(adj(V),V))[0]<4)
ck(28*kap+32*kap**2<F(1,32))
def ceilcube(x):
 lo,hi=0,1
 while hi**3<x:hi*=2
 while lo+1<hi:
  mid=(lo+hi)//2
  if mid**3>=x:hi=mid
  else:lo=mid
 ck((hi-1)**3<x<=hi**3);return hi
for d in (F(1,12),F(2,25),F(1,17),F(5,113),F(3,911),F(1,2**16),F(1,2**48),F(1,2**96),F(1,2**128),F(1,2**256)):
 D=d*(3-d*d)/(4*(1-d*d));ck(d/2<D<=d)
 sig=mat([ONE,O,O,g((3-d*d)/(4*(1+d*d)))])
 spd(msub(sig,msc(eye(2),g(F(1,8)))))
 def T(x,A):
  U=madd(eye(2),msc(pa[1],g(0,(2*x-1)*d)))
  ck(tr(mm(adj(U),U))==g(2*(1+d*d)))
  return madd(msc(mm(mm(U,A),adj(U)),g((1-d*d)/(1+d*d))),msc(sig,mul(g(d*d),tr(A))))
 def A(s,x,H):return madd(msc(T(x,H),g(F(1,2))),msc(madd(B0(H),msc(J(H),g(F(2*x-1,1)/(2*D)))),g(s*kap*d*d)))
 for x in (0,1):
  for i,j in product(range(2),repeat=2):
   E=unit(2,i,j);eq(madd(A(1,x,E),A(-1,x,E)),T(x,E));ck(tr(T(x,E))==tr(E))
  for s in (-1,1):
   C=choi(lambda Z:A(s,x,Z));spd(msub(C,msc(eye(4),g(d*d/32))))
   stats["strict exact Choi margins"]+=1
 qs=[]
 for j,H in enumerate(states):
  t=F(1,2)+j*D;ck(F(1,4)<=t<=F(3,4))
  eq(madd(msc(T(0,H),g(1-t)),msc(T(1,H),g(t))),H,"actual stationary return")
  q=F(1,2)+kap*d*d*(j==3);qs.append(q);ck(0<q<1)
  for s in (-1,1):
   eq(madd(msc(A(s,0,H),g(1-t)),msc(A(s,1,H),g(t))),msc(H,g(q if s==1 else 1-q)),"individual exact outcome")
   stats["actual individual product outputs"]+=1
 ck(qs[3]-3*qs[2]+3*qs[1]-qs[0]==kap*d*d)
 old=ceilcube(kap/(1664*d));sharp=ceilcube(47*kap/(1600*d))
 if d in (F(1,2**48),F(1,2**128)):print("delta",d,"original lower",old,"new stronger uniform lower",sharp,flush=True)
 stats["rational delta samples"]+=1
# Actual directed spanning-tree polynomials, with both positive outcomes.
def pplus(A,B):
 C=dict(A)
 for k,v in B.items():C[k]=C.get(k,F(0))+v
 return {k:v for k,v in C.items()if v}
def paddfactor(A,a,b):
 C={}
 for (i,j),v in A.items():
  C[i+1,j]=C.get((i+1,j),F(0))+a*v
  C[i,j+1]=C.get((i,j+1),F(0))+b*v
 return {k:v for k,v in C.items()if v}
def fall(n,k):
 z=1
 for i in range(k):z*=n-i
 return z
def deriv(A,t,q):
 z=F(0)
 for (i,j),v in A.items():
  for a in range(q+1):
   b=q-a
   if a<=i and b<=j:z+=v*comb(q,a)*fall(i,a)*fall(j,b)*(-1)**b*t**(i-a)*(1-t)**(j-b)
 return z
def columnstoch(n):
 rows=[[F(0)for j in range(n)]for i in range(n)]
 for j in range(n):
  z=[rng.randrange(1,8)for i in range(n)]
  for i in range(n):rows[i][j]=F(z[i],sum(z))
 return rows
for n in range(1,6):
 for rep in range(4):
  T0,T1=columnstoch(n),columnstoch(n);U=[]
  for root in range(n):
   non=[j for j in range(n)if j!=root];poly={}
   for par in product(*(tuple(i for i in range(n)if i!=j)for j in non)):
    E=dict(zip(non,par));valid=True
    for j in non:
     seen=set()
     while j!=root:
      if j in seen:valid=False;break
      seen.add(j);j=E[j]
    if not valid:continue
    z={(0,0):F(1)}
    for j,i in E.items():z=paddfactor(z,T1[i][j],T0[i][j])
    poly=pplus(poly,z);stats["actual rooted trees"]+=1
   U.append(poly)
  D={};N={};Nm={}
  for j,z in enumerate(U):
   D=pplus(D,z);a,b=F(rng.randrange(11),10),F(rng.randrange(11),10)
   N=pplus(N,paddfactor(z,a,b));Nm=pplus(Nm,paddfactor(z,1-a,1-b))
  for t in (F(1,4),F(2,5),F(1,2),F(11,17),F(3,4)):
   u=[deriv(p,t,0)for p in U];dv=deriv(D,t,0);ck(dv==sum(u)>0)
   ck(all(sum(((1-t)*T0[i][j]+t*T1[i][j])*u[j]for j in range(n))==u[i]for i in range(n)))
   nd=[deriv(N,t,q)for q in range(4)];md=[deriv(Nm,t,q)for q in range(4)];dd=[deriv(D,t,q)for q in range(4)]
   ck(all(nd[q]+md[q]==dd[q]for q in range(4)))
   f=[]
   for q in range(4):f.append((nd[q]-sum(comb(q,j)*f[j]*dd[q-j]for j in range(q)))/dv)
   ck(0<=f[0]<=1 and all(abs(f[q])<=C*(4*n)**q for q,C in enumerate((1,2,6,26))))
   ck(abs((nd[3]-md[3])/2)<=32*n**3*dv)
   stats["positive tree derivative controls"]+=1
# Exact actual common recurrent class, including partial support outside it.
# Two closed 2-state doubly-stochastic blocks + inactive transient into C1.
T0=[[F(2,3),F(1,3),0,0,1],[F(1,3),F(2,3),0,0,0],[0,0,F(3,5),F(2,5),0],[0,0,F(2,5),F(3,5),0],[0,0,0,0,0]]
T1=[[F(1,5),F(4,5),0,0,0],[F(4,5),F(1,5),0,0,1],[0,0,F(4,7),F(3,7),0],[0,0,F(3,7),F(4,7),0],[0,0,0,0,0]]
for j,w in enumerate((F(1),F(1,2),F(1,3),F(1,7))):
 r=[w/2,w/2,(1-w)/2,(1-w)/2,0];t=F(1,2)+j*F(1,17)
 q=(1-t)*F(1,3)+t*F(3,5)
 for plus in (True,False):
  a,b=(F(1,3),F(3,5))if plus else(F(2,3),F(2,5));o=q if plus else 1-q
  ck(all(sum(((1-t)*a*T0[i][k]+t*b*T1[i][k])*r[k]for k in range(5))==o*r[i]for i in range(5)))
  ck(all(sum(((1-t)*a*T0[i][k]+t*b*T1[i][k])*r[k]/w for k in range(2))==o*r[i]/w for i in range(2)))
 stats["common active class rows"]+=1
ck(F(1,144)<=F(1600*2048,8_000_000*47))
ck(F(1,1)-F(12,200)==F(47,50))
ck(F(32)*F(50,47)==F(1600,47))
print(f"PASS: {ct:,} exact assertions; {dict(stats)}")
