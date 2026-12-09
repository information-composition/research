"""Fresh exact reconstruction from the staged TeX, no author checker imports.

SymPy rational/Gaussian-rational arithmetic. The analytic gate is in AUDIT.md;
this script independently checks the vulnerable construction and finite-degree
seams, not the universal quantifiers by sampling.
"""
from collections import Counter
from itertools import product, combinations
from math import factorial
from sympy import (
    Matrix, eye, zeros, ones, diag, I, Rational as R, Integer, S, Symbol,
    expand, cancel, simplify, Poly, gcd, lcm, kronecker_product, re, im
)
import random
C=Counter()
def check(condition, category):
    assert bool(condition), category
    C[category]+=1
def clean(A):
    return A.applyfunc(cancel)
def same(A,B,category):
    if isinstance(A,Matrix):
        assert A.shape==B.shape
        for entry in A-B: check(cancel(entry)==0,category)
    else: check(cancel(A-B)==0,category)
def pos(A,category):
    # Exact Schur complements, no float eigenvalue estimates.
    A=clean(A)
    check(A==A.conjugate().T,category)
    while A.rows:
        a=cancel(A[0,0]); check(a.is_Rational and a>0,category)
        A=clean(A[1:,1:]-A[1:,0]*A[0,1:]/a)
def units(d):
    for i in range(d):
        for j in range(d):
            E=zeros(d); E[i,j]=1; yield E
def rowvec(A):
    return Matrix(list(A))
def unvec(v,d):
    return Matrix(d,d,list(v))
def choi(f,d):
    result=zeros(d*d)
    for E in units(d): result+=kronecker_product(E,f(E))
    return clean(result)
def hp_coordinates(F,basis):
    d=basis[0].rows
    B=Matrix.hstack(*[rowvec(x) for x in basis]); inv=B.inv()
    op=B*F*inv
    def f(A): return unvec(op*rowvec(A),d)
    return f

# A: raw binary threshold, fully recompute from a different Pauli frame.
SIG=[eye(2),Matrix([[0,1],[1,0]]),Matrix([[0,-I],[I,0]]),diag(1,-1)]
Id,X,Y,Z=SIG
def coeff(A): return Matrix([cancel((s*A).trace()) for s in SIG])
def fromcoeff(v): return sum((v[i]*SIG[i]/2 for i in range(4)),zeros(2))
def pauli_map(M): return lambda A: clean(fromcoeff(M*coeff(A)))
u,v,a,e,nu=Symbol('u'),Symbol('v'),Symbol('a'),Symbol('e'),Symbol('nu')
# A0 on coordinates (trace, X, Y), U=diag(1,(3+4i)/5).
U=diag(1,R(3,5)+I*R(4,5))
sig=(Id+X/2)/2; E=e*Id+nu*X
Hframe=[Id/2,X/2,Y/2]
A0=Matrix.hstack(*[coeff(a*U*h*U.conjugate().T)[:3,0] for h in Hframe])
A1=Matrix.hstack(*[coeff((E*h).trace()*sig)[:3,0] for h in Hframe])
P=Poly(expand((u*eye(3)-A0-v*A1).det()),u,v)
p0=(u-a)*(u**2-R(6,5)*a*u+a*a)
p1=e*(u**2-R(6,5)*a*u+a*a)+nu/4*(u-a)*(2*u-R(6,5)*a)
same(P.as_expr(),p0-v*p1,"A: spectral polynomial, alternative real frame")
for root in [a,a*(R(3,5)+I*R(4,5)),a*(R(3,5)-I*R(4,5))]:
    same(p0.subs(u,root),0,"A: endpoint roots")
    check(cancel(p1.subs(u,root))!=0,"A: no common root for positive parameters")
for epsilon in [R(7,8),R(2,5),R(1,97),R(1,2**35)]:
    aa=1-epsilon; ee=1-epsilon/2; nn=epsilon/4
    EE=ee*Id+nn*X
    pos(EE-aa*Id,"A: success effect lower");pos(Id-EE,"A: success effect upper")
    A0n=clean(A0.subs(a,aa));A1n=clean(A1.subs({e:ee,nu:nn}))
    for du in [R(1,31),R(1,2**29),R(3,20),R(5),R(108,7),R(10**5)]:
        uu=aa+du
        rr=(uu*eye(3)-A0n).inv()*Matrix([1,R(1,2),0])
        phi=cancel((EE*fromcoeff(Matrix([*rr,0]))).trace())
        vv=1/phi; t=vv/(1+vv); lam=uu/(1+vv)
        H=clean(fromcoeff(Matrix([*(du*rr),0])))
        same(H.trace(),1,"A: trace")
        pos(H,"A: density")
        check(H[0,0]==R(1,2) and cancel(H[0,1]*H[1,0])<=R(1,16),"A: uniform faithfulness")
        check(t>0 and t<1 and aa<lam<1,"A: raw success bounds")
        same((1-t)*aa*U*H*U.conjugate().T+t*(EE*H).trace()*sig,lam*H,"A: exact raw matrix return")
        same((p0-v*p1).subs({u:uu,v:vv,a:aa,e:ee,nu:nn}),0,"A: each rational sample on cubic")
    check(gcd(Poly(p0.subs(a,aa),u),Poly(p1.subs({a:aa,e:ee,nu:nn}),u)).degree()==0,"A: coprime exact specialization")
# A nonclosed source SCC is required; a recurrent-class shortcut is false in raw model.
M=Matrix([[R(3,5),0],[R(1,7),R(1,5)]])
rr=Matrix([R(2,5),R(1,7)]);rr/=sum(rr)
same(M*rr,R(3,5)*rr,"A: active raw source transient control")
check(M[1,0]>0 and M[1,1]!=R(3,5),"A: closed class cannot witness lambda")
# Characteristic numerator degree <=3b for arbitrary genuine nonnegative pairs.
rng=random.Random(20261209)
aa=R(5,7);ee=R(6,7);nn=R(1,14)
P0=p0.subs(a,aa);P1=p1.subs({a:aa,e:ee,nu:nn})
for b in (1,2,3,4):
    for trial in range(3):
        Bs=[Matrix(b,b,[R(rng.randrange(10),100*b) for _ in range(b*b)]) for _ in range(2)]
        G=Poly(expand((u*P1*eye(b)-P1*Bs[0]-P0*Bs[1]).det(method='domain-ge')),u)
        check(not G.is_zero and G.degree()<=3*b,"A: finite intersection degree")

# B: independent sharp quantum and classical actual instrument reconstruction.
def hermitian_basis(d):
    hb=[eye(d)/d]
    for j in range(d-1):
        E=zeros(d);E[j,j]=1;E[d-1,d-1]=-1;hb.append(E)
    for i in range(d):
        for j in range(i+1,d):
            E=zeros(d);E[i,j]=E[j,i]=1;hb.append(E)
            E=zeros(d);E[i,j]=-I;E[j,i]=I;hb.append(E)
    return hb
def absolute_rational_bound(x):
    return abs(re(x))+abs(im(x))
def rowbound(A):
    return max(sum(absolute_rational_bound(A[i,j]) for j in range(A.cols)) for i in range(A.rows))
def interpolating_component_maps(s,eta):
    k=s+1;nodes=[R(i,k+1) for i in range(1,k+1)]
    V=Matrix(k,k,lambda i,j:nodes[i]**j)
    IV=V.inv()
    values=Matrix(k,s,lambda i,j:(eta*nodes[i])**j)
    ends=[]
    for y in range(k):
        W=IV*diag(*[(int(i==y)-R(1,k)) for i in range(k)])*values
        B=Matrix(s,s,lambda i,j:W[j,i]/eta**j)
        L=zeros(s); L[:,s-1]=W[s,:].T/eta**(s-1)
        ends.append((B,B+L))
        for i,t in enumerate(nodes):
            same(((1-t)*ends[-1][0]+t*ends[-1][1])*values[i,:].T,
                 (int(y==i)-R(1,k))*values[i,:].T,"B: independent vector interpolation")
    for x in (0,1):same(sum((end[x] for end in ends),zeros(s)),zeros(s),"B: perturbation sums")
    return nodes,values,ends
def shift_depol(s):
    D=zeros(s);D[0,0]=1
    Shift=zeros(s)
    for j in range(s-1):Shift[j+1,j]=1
    return D,Shift
for d in [2,3]:
    s=d*d;k=s+1; hb=hermitian_basis(d)
    D,Shift=shift_depol(s)
    ChS=choi(hp_coordinates(Shift,hb),d)
    eta=1/(R(8*d)*(1+rowbound(ChS)+max(rowbound(h) for h in hb[1:])))
    M0=D;M1=D+eta*Shift
    T=[hp_coordinates(M0,hb),hp_coordinates(M1,hb)]
    for Tx in T:pos(choi(Tx,d)-eye(s)/(2*d),"B: quantum endpoint CP")
    nodes,values,ends=interpolating_component_maps(s,eta)
    Bs=[[hp_coordinates(ends[y][x],hb) for x in (0,1)] for y in range(k)]
    bbound=max(rowbound(choi(Bs[y][x],d)) for y,x in product(range(k),(0,1)))
    # Independently build classical s-label reset/shift in a different ordering.
    cb=[ones(s,1)/s]+[eye(s)[:,j]-eye(s)[:,s-1] for j in range(s-1)]
    Cb=Matrix.hstack(*cb); Ci=Cb.inv()
    ec=1/(R(8*s)*(1+rowbound(Cb*Shift*Ci)))
    TM=[Cb*D*Ci,Cb*(D+ec*Shift)*Ci]
    for Mx in TM:check(all(z>R(1,2*s) for z in Mx),"B: classical endpoint positivity")
    nodesc,valuesc,endc=interpolating_component_maps(s,ec)
    CS=[[(Cb*M*Ci) for M in ends_] for ends_ in endc]
    cbound=max(rowbound(CS[y][x]) for y,x in product(range(k),(0,1)))
    # One output perturbation (not copied author choices) works for both.
    etaout=min(R(1,2),1/(8*d*k*(1+bbound)),1/(8*s*k*(1+cbound)))
    AQ=[[(lambda A,Tx=T[x],Bx=Bs[y][x]: clean(Tx(A)/k+etaout*Bx(A))) for x in (0,1)] for y in range(k)]
    AC=[[TM[x]/k+etaout*CS[y][x] for x in (0,1)] for y in range(k)]
    for y,x in product(range(k),(0,1)):
        pos(choi(AQ[y][x],d)-eye(s)/(4*d*k),"B: quantum branch CP margin")
        check(all(z>0 for z in AC[y][x]),"B: classical actual branch positivity")
    Q=Matrix(k,k,lambda i,y:R(1,k)+etaout*(int(i==y)-R(1,k)))
    check(Q.det()==etaout**(k-1),"B: exact full target rank")
    same(Q*ones(k,1),ones(k,1),"B: target row normalization")
    for x in (0,1):
        same(sum((AC[y][x] for y in range(k)),zeros(s)),TM[x],"B: classical branch sums")
        same(ones(1,s)*TM[x],ones(1,s),"B: classical endpoint TP")
        for Eij in units(d):
            same(sum((AQ[y][x](Eij) for y in range(k)),zeros(d)),T[x](Eij),"B: quantum branch sums")
            same(T[x](Eij).trace(),Eij.trace(),"B: endpoint trace")
    for i,t in enumerate(nodes):
        H=sum((values[i,j]*hb[j] for j in range(s)),zeros(d)); pos(H-eye(d)/(2*d),"B: state margin")
        cstate=Cb*valuesc[i,:].T;check(all(z>0 for z in cstate),"B: faithful classical state")
        same((1-t)*T[0](H)+t*T[1](H),H,"B: stationary quantum state")
        same(((1-t)*TM[0]+t*TM[1])*cstate,cstate,"B: stationary classical state")
        for y in range(k):
            same((1-t)*AQ[y][0](H)+t*AQ[y][1](H),Q[i,y]*H,"B: full quantum product identities")
            same(((1-t)*AC[y][0]+t*AC[y][1])*cstate,Q[i,y]*cstate,"B: full classical product identities")
    # Explicit unrestricted simulator on ceil(k/2) groups: two-row interpolation.
    for i in range(0,k,2):
        if i+1==k:continue
        t,tp=nodes[i:i+2]
        G=Matrix([[1-t,t],[1-tp,tp]]).inv()*Q[i:i+2,:]
        check(all(z>=0 for z in G),"B: ordinary paired converter nonnegative")
        same(G*ones(k,1),ones(2,1),"B: paired converter normalized")
    print("B sharp",d,"quantum dimensions,",k,"hypotheses, faithful",s,flush=True)
# Exact finite-node rigidity linear constraints; prove edge case not rank guess.
for r in range(1,10):
    for n in (r+1,r+2,r+4):
        ts=[R(i*i+1,3*n*n+1) for i in range(n)]
        V=Matrix(n,r+1,lambda i,j:ts[i]**j)
        L=Matrix.vstack(*(v.T for v in V.T.nullspace())) if n>r+1 else zeros(0,n)
        A=Matrix.vstack(*(L*diag(*[x**j for x in ts]) for j in range(r)))
        check(A.rank()==(0 if n==r+1 else n-2),"B: exact sampled affine rigidity rank")
        if n>r+1:
            same(A*ones(n,1),zeros(A.rows,1),"B: constant allowed")
            same(A*Matrix(ts),zeros(A.rows,1),"B: affine allowed")
F=lambda d:(d*d+2)//2
for a in range(1,101):
    for b in range(1,101):check(F(a)+F(b)<=F(a+b),"B: sector superadditivity")
for d in range(1,101):check(F(d+1)>F(d),"B: strict dimension monotonicity")
print("B algebraic controls done",flush=True)

# C: reconstructed qutrit generator in matrix units, exact branch positivity.
D3=diag(-1,0,1); sig3=(eye(3)+ones(3))/6
def gen(A): return -I*(D3*A-A*D3)
F3=Matrix([[0,-6*I,-12*I],[6*I,0,0],[12*I,0,0]])
def qutrit_B(A):return (F3*A).trace()*sig3-4*gen(A)
t=Symbol('t');c=2/(1+t*t)+2/(1+4*t*t);h=-2*t/(1+t*t)-8*t/(1+4*t*t)
same(c-4,t*h,"C: resolvent coefficient")
D0=(1+t*t)*(1+4*t*t)
func=[S.One,t,c,t*t,t*c,c*c,h]
polys=[Poly(cancel(f*D0**2),t) for f in func]
check(max(p.degree() for p in polys)==10,"C: cleared degree")
Pmat=Matrix(11,7,lambda i,j:polys[j].nth(i))
check(Pmat.rank()==7,"C: nonquadratic coefficient independence")
for delta in [R(1,216),R(1,431),R(1,2**40)]:
    kap=R(1,4096);mu=R(1,64)
    ss=[mu,-mu,0];ee=[R(1,6),R(1,6),-R(1,3)]
    Ts=[lambda A,s=s: (1-delta**2)*A+delta**2*sig3*A.trace()+delta*s*gen(A) for s in ss]
    As=[[(lambda A,Tx=Tx,e=e,s0=s0: clean(Tx(A)/2+s0*kap*delta**2*qutrit_B(A)+s0*kap*delta*e*gen(A))) for s0 in (1,-1)] for Tx,e in zip(Ts,ee)]
    for x,y in product(range(3),range(2)):
        pos(choi(As[x][y],3)-delta**2*eye(9)/24,"C: actual Choi margin")
    for ti in [R(0),R(1,12),R(7,24),R(2,3),R(1)]:
        H=Matrix(3,3,lambda i,j:sig3[i,j]/(1+I*(i-j)*ti))
        H=clean(H)
        cp=cancel(c.subs(t,ti));hp=cancel(h.subs(t,ti))
        same(H-ti*gen(H),sig3,"C: stationary interior equation")
        same((F3*H).trace(),hp,"C: real trace signal")
        same(qutrit_B(H)+cp*gen(H),hp*H,"C: returned direction")
        p=[R(1,3)+delta*(32*ti+cp),R(1,3)+delta*(-32*ti+cp),R(1,3)-2*delta*cp]
        check(min(p)>=R(1,6) and sum(p)==1,"C: normalized physical rows")
        for y,s0 in enumerate((1,-1)):
            same(sum((p[x]*As[x][y](H) for x in range(3)),zeros(3)),
                 (R(1,2)+s0*kap*delta**2*hp)*H,"C: full product identity")
# Explicit determinant-distance and tuning on fresh integer subsets.
for m in [1,2,4,7]:
    N=10*m+2
    Lstar=(100*N**10)**7*7*factorial(6)*16**6
    Cm=R(26,6)*(216*m)**3
    delta=min(R(1,216),R(1,4096)/(2*Cm*Lstar))
    check(Cm*delta/(R(1,4096))<=R(1,2*Lstar),"C: explicit tuning")
    allnodes=list(range(1,N))
    for it in range(4):
        nodes=[R(i,N) for i in sorted(rng.sample(allnodes,11))]
        M=Matrix(11,7,lambda i,j:cancel(func[j].subs(t,nodes[i])))
        check(M.rank()==7,"C: arbitrary explicit grid subset")
        rows=M.T.rref()[1][:7];A=M[list(rows),:]
        de=abs(A.det());check(de>=R(1,(100*N**10)**7),"C: integer scaling determinant")
        for i,j in product(range(7),range(7)):
            fact=N**10*D0.subs(t,nodes[rows[i]])**2
            check(cancel(A[i,j]*fact).is_Integer,"C: scaled integer")
        co=Matrix([(-1)**(i+6)*A.minor_submatrix(i,6).det() for i in range(7)])
        same(co.T*A[:,:6],zeros(1,6),"C: cofactor annihilator")
        same(abs((co.T*A[:,6])[0]),de,"C: cofactor separation")
        check(de/sum(abs(x) for x in co)>=R(1,Lstar),"C: exact distance lower")
print("C exact controls done",flush=True)

# D: fixed qubit, independent full map on all matrix units, raw branch proof.
B_D=pauli_map(Matrix([[-R(161,32),0,R(53,8),R(161,8)],[0,0,0,0],[-R(19,24),0,R(1,2),R(19,6)],[-R(1,8),0,-R(3,2),R(1,2)]]))
V_D=((R(5,3))*Id+Y/8+Z/24)/2
def J_D(A):return V_D*A+A*V_D.conjugate().T
def conj_unorm(A,U,den):return U*A*U.conjugate().T/den
fixed=[(Id+(j*Y+Z)/(4*(1+j*j)))/2 for j in map(Integer,range(4))]
for j,H in enumerate(fixed):
    same(B_D(H)+j*J_D(H),(1 if j==3 else 0)*H,"D: four exact constant-state pencil directions")
for delta in [R(1,12),R(1,13),R(1,399),R(1,2**50),R(1,2**90)]:
    DD=delta*(3-delta*delta)/(4*(1-delta*delta));kap=R(1,2048)
    check(delta/2<DD<=delta,"D: spacing")
    sd=(Id+(3-delta*delta)/(4*(1+delta*delta))*Z)/2
    Ts=[lambda A,x=x: clean((1-delta*delta)*conj_unorm(A,Id+I*(2*x-1)*delta*X,1+delta*delta)+delta*delta*sd*A.trace()) for x in (0,1)]
    branch=lambda A,x,s0: Ts[x](A)/2+s0*kap*delta**2*(B_D(A)+R(2*x-1,2)/DD*J_D(A))
    for x,s0 in product((0,1),(-1,1)):
        pos(choi(lambda A: branch(A,x,s0),2)-delta**2*eye(4)/32,"D: direct CP margin")
    for j,H in enumerate(fixed):
        tj=R(1,2)+j*DD
        check(R(1,4)<=tj<=R(3,4),"D: bias interval")
        same((1-tj)*Ts[0](H)+tj*Ts[1](H),H,"D: all four fixed stationary states")
        for s0 in (-1,1):
            same((1-tj)*branch(H,0,s0)+tj*branch(H,1,s0),(R(1,2)+s0*kap*delta**2*int(j==3))*H,"D: whole product identities")
check(R(1,12)**2 < R(1600*2048,47*200**3),"D: large m delta regime")
same(2*R(1,2048)*R(1,2)**3/(R(3,4)**3),16*R(1,2048)/27,"D: limiting constant")
print("D exact controls done",flush=True)

# E: all six physical features first; new rational evaluator and Bareiss determinant.
B_E_values=Matrix([[6,3,0,0],[0,6,4,0],[5,5,0,0],[6,2,1,0]])
B_E=pauli_map(B_E_values)
b=R(1,12);phi=R(5,12);gamma=R(1,1024)
def features(z,delta):
    z=Matrix(z)
    al=1+8*b*(1-delta*delta)/(1+delta*delta)
    be=4*phi*(1-delta*delta)/(1+delta*delta)
    w=Matrix([0,0,R(5,9)/al]);u=be/al*z
    # Independent linear solve, not closed-vector formula.
    cross=Matrix([[0,-u[2],u[1]],[u[2],0,-u[0]],[-u[1],u[0],0]])
    r=clean((eye(3)-cross).inv()*w)
    vector=B_E_values*Matrix([1,*r]); aa=vector[0];bb=vector[1:,0]
    hh=cancel((aa-(bb.T*r)[0])/(1-(r.T*r)[0]))
    cc=clean(hh*r-bb)
    return r,cc,hh
nodes=[(1,j,l) for j in (1,2,3) for l in range(1,7)] + [(1,4,l) for l in range(1,5)]+[(2,1,l) for l in range(1,6)]+[(2,2,1),(3,1,1)]
pairs=[(i,j) for i in range(7) for j in range(i,7)]
def row(z):
    r,c,h=features(list(map(Integer,z)),Integer(0))
    F=[Integer(1),*map(Integer,z),*c]
    return [F[i]*F[j] for i,j in pairs]+[h]
A=Matrix([row(z) for z in nodes])
# Fraction-free integer elimination on independently row-cleared matrix.
scale=[lcm([x.q for x in list(A[i,:])]) for i in range(29)]
IA=diag(*scale)*A
check(all(x.is_Integer for x in IA),"E: rational determinant clear")
dint=IA.det(method="bareiss")
check(dint!=0,"E: full exact rational determinant nonzero")
dd=R(dint,S.One*__import__('math').prod(scale))
prime=1000003
check(dd.q%prime!=0 and (int(dd.p)*pow(int(dd.q),-1,prime))%prime==672593,"E: published modular residue from exact determinant")
print("E exact determinant numerator/denominator digits",len(str(abs(dd.p))),len(str(dd.q)),flush=True)
# Unrelated rational nodes, exact rank via determinant mod second prime.
fresh=[(R(rng.randint(-9,9),7),R(rng.randint(-7,7),5),R(rng.randint(-5,5),4)) for _ in range(29)]
def rational_row(z):
    r,c,h=features(z,Integer(0));F=[Integer(1),*z,*c]
    return [F[i]*F[j] for i,j in pairs]+[h]
p2=2147483647
def detmod(A,p):
    B=[[int(x.p)%p*pow(int(x.q),-1,p)%p for x in row] for row in A]
    de=1
    for i in range(len(B)):
        j=next((j for j in range(i,len(B)) if B[j][i]),None)
        if j is None:return 0
        if i!=j:B[i],B[j]=B[j],B[i];de=-de
        pivot=B[i][i];de=de*pivot%p
        inv=pow(pivot,-1,p)
        for j in range(i+1,len(B)):
            z=B[j][i]*inv%p
            for k in range(i+1,len(B)):B[j][k]=(B[j][k]-z*B[i][k])%p
            B[j][i]=0
    return de%p
freshD=detmod([rational_row(z) for z in fresh],p2)
check(freshD!=0,"E: independent rational nodes determinant")
print("E fresh rational determinant mod",p2,freshD,flush=True)
# Check cleared degree envelope symbolically, and collision-free Kronecker coding.
z1,z2,z3=map(Symbol,('z1','z2','z3'));z=Matrix([z1,z2,z3]);D=1+(z.T*z)[0]
w=Matrix([0,0,R(1,3)]);N=w+z.cross(w)+(w.T*z)[0]*z
E=D**2-(N.T*N)[0]
A0=(B_E_values*Matrix([D,*N]))[0]
B0=(B_E_values*Matrix([D,*N]))[1:,0]
HH=expand(D*A0-(B0.T*N)[0])
CC=clean(HH*N-E*B0)
G=[D*E,z1*D*E,z2*D*E,z3*D*E,*CC]
for i,j in pairs:
    check(Poly(expand(G[i]*G[j]),z1,z2,z3).total_degree()<=14,"E: cleared feature degree")
check(Poly(expand(HH*D*D*E),z1,z2,z3).total_degree()<=14,"E: cleared signal degree")
seen=set()
for i,j,k in product(range(15),repeat=3):
    if i+j+k<=14:
        q=i+15*j+225*k
        check(q not in seen and q<=3150,"E: Kronecker injective degree")
        seen.add(q)
check(len(seen)==680,"E: monomial count")
# Direct positivity of all physical branch maps, not only stationarity.
sigma=(Id+R(5,9)*Z)/2
inputs=[(typ,a,sgn) for typ in ('H','C') for a in range(3) for sgn in (-1,1)]
for delta in [R(1,512),R(1,2048),R(1,2**32)]:
    def total(A,x):
        typ,a,sgn=x
        U=Id-I*sgn*delta*SIG[a+1] if typ=='H' else Id
        denom=1+delta**2 if typ=='H' else 1
        return clean((1-delta*delta)*conj_unorm(A,U,denom)+delta*delta*sigma*A.trace())
    def branch(A,x,s0):
        typ,a,sgn=x
        central=(SIG[a+1]*A+A*SIG[a+1])/2
        return clean(total(A,x)/2+s0*gamma*delta**2*B_E(A)+(s0*sgn*gamma*delta/2*central if typ=='C' else zeros(2)))
    for x,s0 in product(inputs,(-1,1)):
        pos(choi(lambda A:branch(A,x,s0),2)-delta**2*eye(4)/18,"E: actual CP margin")
    for z0 in [(0,0,0),(R(1,11),-R(1,21),R(2,15)),(R(-1,19),R(2,13),R(1,17)),(R(1,7),R(2,9),R(-1,8))]:
        r,c,h=features(z0,delta)
        # These rational tunings are chosen to make all fixture rows physical.
        p=[b+delta*sgn*(phi*z0[a] if typ=='H' else c[a]) for typ,a,sgn in inputs]
        check(min(p)>0,"E: small tuning positivity")
        rho=clean(fromcoeff(Matrix([1,*r])))
        pos(rho,"E: faithfulness")
        check((r.T*r)[0]<=R(25,81),"E: uniform Bloch length")
        check(sum(p)==1,"E: normalized physical input")
        same(sum((p[i]*total(rho,x) for i,x in enumerate(inputs)),zeros(2)),rho,"E: independent linear solve stationary")
        for s0 in (-1,1):
            q=R(1,2)+s0*gamma*delta**2*h
            check(0<q<1,"E: positive output")
            same(sum((p[i]*branch(rho,x,s0) for i,x in enumerate(inputs)),zeros(2)),q*rho,"E: actual product identity")
print("E exact controls done",flush=True)

# F: alternate qutrit, exact limiting determinant and actual dual trace row.
Blim=Matrix([[1,re(1/(3+4*I*j))/6,im(1/(3+4*I*j))/6,re(1/(9+8*I*j))/6] for j in map(Integer,range(4))])
same(Blim.det(),R(65536,949163777325),"F: limiting determinant")
avec=Blim.inv()*Matrix([0,0,0,1])
same(avec,Matrix([-R(30879,4096),R(1674693,512),-R(5913,4),-R(19262583,2048)]),"F: limiting inverse")
same(sum(abs(x) for x in avec),R(58008501,4096),"F: l1 limit")
for delta in [R(1,93),R(1,2**17),R(1,2**70)]:
    phase=(1+I*delta)/(1-I*delta)
    Us=[diag(1,phase**(2*x-1),phase**(2*(2*x-1))) for x in (0,1)]
    T=[lambda A,U=U: clean((1-delta*delta)*U*A*U.conjugate().T+delta*delta*sig3*A.trace()) for U in Us]
    ts=[R(1,2)+j*delta for j in range(4)]
    states=[]
    for t0 in ts:
        H=Matrix(3,3,lambda a,b:delta**2*sig3[a,b]/(1-(1-delta*delta)*((1-t0)*phase**(b-a)+t0*phase**(a-b))))
        H=clean(H);states.append(H)
        pos(H-eye(3)/6,"F: faithful stationary state with strict floor")
        same((1-t0)*T[0](H)+t0*T[1](H),H,"F: true stationarity")
    A=Matrix([[H.trace(),re(H[0,1]),im(H[0,1]),re(H[0,2])] for H in states])
    vv=A.inv()*Matrix([0,0,0,1]);Ll=sum(abs(x) for x in vv)
    Fobs=Matrix([[vv[0],(vv[1]+I*vv[2])/2,vv[3]/2],[(vv[1]-I*vv[2])/2,vv[0],0],[vv[3]/2,0,vv[0]]])
    for j,H in enumerate(states):same((Fobs*H).trace(),int(j==3),"F: dual trace interpolation")
    eta=delta**2/(24*(1+Ll))
    def branch(A,x,s0): return clean(T[x](A)/2+s0*eta*(Fobs*A).trace()*states[-1])
    for x,s0 in product((0,1),(-1,1)):
        pos(choi(lambda A:branch(A,x,s0),3)-delta**2*eye(9)/24,"F: literal Choi margin")
    for j,(t0,H) in enumerate(zip(ts,states)):
        for s0 in (-1,1):
            same((1-t0)*branch(H,0,s0)+t0*branch(H,1,s0),(R(1,2)+s0*eta*int(j==3))*H,"F: outcome eq not trace alone")
    same(R(1664)*24,R(39936),"F: lower bound constant")
print("F exact controls done",flush=True)
print("TOTAL",sum(C.values()),"fresh exact assertions",flush=True)
for k,v in sorted(C.items()):print(k,v)
