"""Independent raw binary and normalized ternary exact catalysis replay.
Gaussian Fractions, direct Choi matrices, polynomial char/det and pole ranks."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations,permutations
from math import factorial
from random import Random
from collections import Counter
# Use only basic matrix helpers, no old tests.
exec(Path(__file__).with_name("verify_qubit_faithful_independent.py").read_text(encoding="utf-8").split("pa=[")[0])
rng=Random(662956);ct=0;stats=Counter()
def choig(f,n):
 C=[[O for j in range(n*n)]for i in range(n*n)]
 for i,j in product(range(n),repeat=2):
  M=f(unit(n,i,j))
  for a,b in product(range(n),repeat=2):C[n*i+a][n*j+b]=M[a][b]
 return C
def psd(A):
 eq(A,adj(A));R=[list(r)for r in A];n=len(R)
 for k in range(n):
  p=R[k][k];ck(p[1]==0 and p[0]>=0)
  if p[0]==0:ck(all(R[k][j]==O for j in range(k+1,n)));continue
  for i,j in product(range(k+1,n),repeat=2):R[i][j]=sub(R[i][j],div(mul(R[i][k],R[k][j]),p))
def charpoly(A):
 n=len(A);T=eye(n);traces=[];co=[ONE]
 for j in range(1,n+1):
  T=mm(T,A);traces.append(tr(T))
  co.append(neg(div(sm(mul(co[j-i],traces[i-1])for i in range(1,j+1)),g(j))))
 return co # descending coefficients
def sop(f,n):
 cols=[]
 for i,j in product(range(n),repeat=2):cols.append([x for row in f(unit(n,i,j))for x in row])
 return list(zip(*cols))
def padd(A,B):
 n=max(len(A),len(B));return [(A[i]if i<len(A)else F(0))+(B[i]if i<len(B)else F(0))for i in range(n)]
def pscale(A,z):return[x*z for x in A]
def pmul(A,B):
 z=[F(0)]*(len(A)+len(B)-1)
 for i,x in enumerate(A):
  for j,y in enumerate(B):z[i+j]+=x*y
 return z
def peval(A,z):
 v=O
 for a in reversed(A):v=add(mul(v,z),g(a))
 return v
def deg(A):return max((i for i,a in enumerate(A)if a),default=-1)
def detpoly(A):
 n=len(A);out=[F(0)]
 for perm in permutations(range(n)):
  v=[F((-1)**sum(perm[i]>perm[j]for i in range(n)for j in range(i+1,n)))]
  for i,j in enumerate(perm):v=pmul(v,A[i][j])
  out=padd(out,v)
 return out
def rational_stoch(n):
 A=[[F(0)for j in range(n)]for i in range(n)]
 for j in range(n):
  z=[rng.randrange(0,10)for i in range(n)];q=sum(z)+5
  for i in range(n):A[i][j]=F(z[i],q)
 return A
zeta=g(F(3,5),F(4,5))
ck(mul(zeta,conj(zeta))==ONE and add(zeta,conj(zeta))==g(F(6,5)))
ck(F(6,5).denominator>1)
for eps in (F(1,2),F(9,10),F(1,37),F(1,100000),F(1,2**80)):
 a=1-eps;e=1-eps/2;nu=eps/4;c0=nu/4
 X=[[O,ONE],[ONE,O]];U=[[ONE,O],[O,zeta]]
 E=madd(msc(eye(2),g(e)),msc(X,g(nu)));sigma=madd(msc(eye(2),g(F(1,2))),msc(X,g(F(1,4))))
 psd(msub(E,msc(eye(2),g(a))));spd(msub(eye(2),E));psd(msub(sigma,msc(eye(2),g(F(1,4)))))
 def A0(Z):return msc(mm(mm(U,Z),adj(U)),g(a))
 def A1(Z):return msc(sigma,tr(mm(E,Z)))
 eq(choig(A0,2),msc(outer(vec(U),vec(U)),g(a)));spd(choig(A1,2))
 for i,j in product(range(2),repeat=2):
  Q=unit(2,i,j);ck(tr(A0(Q))==mul(g(a),tr(Q)));ck(tr(A1(Q))==tr(mm(E,Q)))
 p0=pmul([-a,F(1)],[a*a,-F(6,5)*a,F(1)])
 p1=padd(pscale([a*a,-F(6,5)*a,F(1)],e),pscale(pmul([-a,F(1)],[-F(6,5)*a,F(2)]),c0))
 for r in (g(a),mul(g(a),zeta),mul(g(a),conj(zeta))):
  ck(peval(p0,r)==O and peval(p1,r)!=O,"absolute coprime spectral factor")
 for t in (F(0),F(1,17),F(3,8),F(1,2),F(8,9),F(1)):
  def A(Z):return madd(msc(A0(Z),g(1-t)),msc(A1(Z),g(t)))
  # P(x,t): coefficient of x^j.
  P0=[p0[j]*(1-t)**(3-j)-(t*(1-t)**(2-j)*p1[j]if j<=2 else 0)for j in range(4)]
  want=pmul([-(1-t)*a,F(1)],P0)
  ck(charpoly(sop(A,2))==[g(x)for x in reversed(want)],"actual full affine char identity")
 prev=F(0)
 for i in range(1,17):
  u=a+F(i*i,257)
  H=[[g(F(1,2)),div(g((u-a)/4),sub(g(u),mul(g(a),conj(zeta))))],
     [O,g(F(1,2))]]
  H[1][0]=conj(H[0][1])
  ck(tr(H)==ONE);psd(msub(H,msc(eye(2),g(F(1,4)))))
  f=div(tr(mm(E,H)),g(u-a));ck(f[1]==0 and f[0]>0)
  v=1/f[0];t=v/(1+v);lam=u/(1+v)
  ck(prev<t<1 and a<=lam<1);prev=t
  eq(madd(msc(A0(H),g(1-t)),msc(A1(H),g(t))),msc(H,g(lam)),"actual raw product return")
  ck(peval(p0,g(u))==mul(g(v),peval(p1,g(u))))
  stats["raw exact nodes"]+=1
 for n in range(1,5):
  B0,B1=rational_stoch(n),rational_stoch(n)
  # cleared det on rational parameter, degree<=3b
  V=[[padd(pscale(pmul([0,1],p1),int(i==j)),padd(pscale(p1,-B0[i][j]),pscale(p0,-B1[i][j])))for j in range(n)]for i in range(n)]
  d=detpoly(V);ck(0<=deg(d)<=3*n,"literal polynomial degree")
  for u in (a+F(1,13),a+1,a+F(3,2)):
   l0=peval(p0,g(u))[0];l1=peval(p1,g(u))[0];t=l0/(l0+l1);x=u*l1/(l0+l1)
   C=[[g((1-t)*B0[i][j]+t*B1[i][j])for j in range(n)]for i in range(n)]
   q=list(reversed(charpoly(C)));val=O
   for z in reversed(q):val=add(mul(val,g(x)),z)
   ck(peval(d,g(u))==mul(g((l0+l1)**n),val))
  stats["raw polynomial intersection controls"]+=1
# Genuine active source SCC feeds lower sink under raw substochastic maps.
for t in (F(1,8),F(2,5),F(3,4)):
 lam=F(2,3)+F(1,12)*t;mu=F(1,4)+F(1,20)*t;c0=F(1,10)
 B=[[lam,0],[c0,mu]];r=[F(1),c0/(lam-mu)];r=[x/sum(r)for x in r]
 ck(all(sum(row[j]*r[j]for j in range(2))==lam*r[i]for i,row in enumerate(B)))
 ck(all(sum(B[i][j]for i in range(2))<=1 for j in range(2)))
 ck(r[0]>0 and r[1]>0 and B[1][0]>0 and B[1][1]!=lam)
 stats["raw nonclosed sources"]+=1
# Ternary fixed qutrit, literal rational spectral poles.
sig=[[g(F(1,3)if i==j else F(1,6))for j in range(3)]for i in range(3)]
Fop=[[O,g(0,-6),g(0,-12)],[g(0,6),O,O],[g(0,12),O,O]]
Dmat=[[g(i-1 if i==j else 0)for j in range(3)]for i in range(3)]
V=msc(Dmat,neg(I));kap=F(1,4096);la=F(1,64)
def L(Z):return msc(msub(mm(Dmat,Z),mm(Z,Dmat)),neg(I))
def B0(Z):return msub(msc(sig,tr(mm(Fop,Z))),msc(L(Z),g(4)))
eq(choig(L,3),madd(outer(vec(V),vec(eye(3))),outer(vec(eye(3)),vec(V))))
def ch(t):return F(2)/(1+t*t)+F(2)/(1+4*t*t)
def hh(t):return -2*t/(1+t*t)-8*t/(1+4*t*t)
nodes=[F(0),F(1),F(1,7),F(2,7),F(3,7),F(5,7),F(6,19),F(7,32),F(15,32),F(27,32)]
for delta in (F(1,216),F(1,1024),F(1,2**48),F(1,2**128)):
 sx=[la,-la,F(0)];ex=[F(1,6),F(1,6),F(-1,3)]
 def T(x,Z):return madd(madd(msc(Z,g(1-delta*delta)),msc(sig,mul(g(delta*delta),tr(Z)))),msc(L(Z),g(delta*sx[x])))
 def A(y,x,Z):return madd(msc(T(x,Z),g(F(1,2))),madd(msc(B0(Z),g(y*kap*delta*delta)),msc(L(Z),g(y*kap*delta*ex[x]))))
 for x in range(3):
  for y in (-1,1):
   C=choig(lambda Z:A(y,x,Z),3);spd(msub(C,msc(eye(9),g(delta*delta/24))))
   stats["ternary strict Choi margins"]+=1
  for i,j in product(range(3),repeat=2):
   E=unit(3,i,j);eq(madd(A(1,x,E),A(-1,x,E)),T(x,E));ck(tr(T(x,E))==tr(E))
 for t in nodes:
  c0=ch(t);h0=hh(t)
  H=[[div(sig[i][j],g(1,(i-j)*t))for j in range(3)]for i in range(3)]
  ck(tr(H)==ONE);psd(msub(H,msc(eye(3),g(F(1,6)))))
  eq(msub(H,msc(L(H),g(t))),sig)
  ck(tr(mm(Fop,H))==g(h0)and c0-4==t*h0)
  eq(madd(B0(H),msc(L(H),g(c0))),msc(H,g(h0)))
  p=[F(1,3)+delta*(32*t+c0),F(1,3)+delta*(-32*t+c0),F(1,3)-2*delta*c0]
  ck(sum(p)==1 and min(p)>=F(1,6))
  eq(lin([T(x,H)for x in range(3)],[g(q)for q in p]),H)
  for y in (-1,1):
   q=F(1,2)+y*kap*delta*delta*h0;ck(0<q<1)
   eq(lin([A(y,x,H)for x in range(3)],[g(q0)for q0 in p]),msc(H,g(q)))
   stats["ternary individual product outputs"]+=1
# Independent rational function polynomial rank after D0^2 clearing.
den=pmul([1,0,1],[1,0,4]);cn=[4,0,10];hn=[0,-10,0,-16];ds=pmul(den,den)
polys=[ds,pmul(ds,[0,1]),pmul(cn,den),pmul(ds,[0,0,1]),pmul(pmul(cn,den),[0,1]),pmul(cn,cn),pmul(hn,den)]
def rank(X):
 R=[list(map(F,row))for row in X];n=len(R);m=len(R[0]);d=0
 for j in range(m):
  i=next((i for i in range(d,n)if R[i][j]),None)
  if i is None:continue
  R[d],R[i]=R[i],R[d];q=R[d][j];R[d]=[x/q for x in R[d]]
  for i in range(d+1,n):
   q=R[i][j]
   if q:R[i]=[x-q*y for x,y in zip(R[i],R[d])]
  d+=1
  if d==n:break
 return d
ck(max(map(deg,polys))==10 and rank([f+[0]*(11-len(f))for f in polys])==7)
def det(A):
 R=[list(map(F,row))for row in A];n=len(R);out=F(1)
 for j in range(n):
  i=next((i for i in range(j,n)if R[i][j]),None)
  if i is None:return F(0)
  if i!=j:R[j],R[i]=R[i],R[j];out=-out
  q=R[j][j];out*=q;R[j]=[x/q for x in R[j]]
  for i in range(j+1,n):
   q=R[i][j]
   if q:R[i]=[x-q*y for x,y in zip(R[i],R[j])]
 return out
for m in (1,2,3,5,8):
 k=10*m+1;N=k+1
 bound=(100*N**10)**7*7*factorial(6)*16**6
 for _ in range(12):
  ts=[F(i,N)for i in rng.sample(range(1,k+1),11)]
  A=[[F(1),t,ch(t),t*t,t*ch(t),ch(t)**2,hh(t)]for t in ts]
  ck(rank(A)==7)
  for t,row in zip(ts,A):
   L0=N**10*(1+t*t)**2*(1+4*t*t)**2;ck(L0<=100*N**10 and all((L0*z).denominator==1 for z in row))
  A7=next(B for idx in combinations(range(11),7) if det(B:=[A[i]for i in idx]))
  d=det(A7);ck(abs(d)>=F(1,(100*N**10)**7))
  y=[(-1)**(i+6)*det([row[:6]for j,row in enumerate(A7)if j!=i])for i in range(7)]
  ck(all(sum(y[i]*A7[i][j]for i in range(7))==0 for j in range(6)))
  ck(sum(y[i]*A7[i][6]for i in range(7))==d)
  ck(abs(d)/sum(map(abs,y))>=F(1,bound))
  C=F(26,6)*(216*m)**3;delta=min(F(1,216),kap/(2*C*bound));ck(C*delta/kap<F(1,bound))
  stats["explicit rational threshold subsets"]+=1
print(f"PASS: {ct:,} exact assertions; {dict(stats)}")
