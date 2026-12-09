
"""Actual noncommuting singular reversible-pair fixture and finite joint path lift."""
from itertools import product,combinations
from collections import Counter
import sympy as S
R=S.Rational; M=S.Matrix;I=S.eye;Z=S.zeros;n=0
def ck(x):
    global n
    assert bool(x);n+=1
def eq(A,B):
    ck(A.shape==B.shape)
    for v in A-B:ck(v==0)
def col(i,d):return I(d)[:,i]
def pr(v):return v*v.T
def prob(x):return [R(q)/sum(x) for q in x]
def kr(*x):return S.kronecker_product(*x)
a,b,c,d=0,1,2,3;rows=range(4);regs=list(product(range(2),repeat=2))
eReg=[prob([2,1]),prob([1,2]),prob([1,1]),prob([1,1])]
fReg=[prob([1,1]),prob([1,1]),prob([3,1]),prob([1,3])]
pReg=[[eReg[i][x]*fReg[i][y] for x,y in regs] for i in rows]
eV=I(2);fV=M([[R(3,5),-R(4,5)],[R(4,5),R(3,5)]])
inn=[prob([3,2]),prob([1,3]),prob([3,2]),prob([1,4])]
inV=[eV,eV,fV,fV];inH=[inV[i]*S.diag(*inn[i])*inV[i].T for i in rows]
# Distinct larger pair supports with genuinely oblique grade projection of W.
v0=col(0,3);ve=col(1,3);vf=col(2,3)
eM=M.hstack(R(3,5)*v0+R(4,5)*ve,-R(4,5)*v0+R(3,5)*ve)
fM=M.hstack(R(5,13)*v0+R(12,13)*vf,-R(12,13)*v0+R(5,13)*vf)
mark=[prob([5,4]),prob([2,1]),prob([4,3]),prob([2,5])]
markV=[eM,eM,fM,fM];markH=[markV[i]*S.diag(*mark[i])*markV[i].T for i in rows]
HH=[kr(S.diag(*pReg[i]),inH[i],markH[i]) for i in rows]
Ws=kr(I(8),v0);Wpr=Ws*Ws.T
ck([H.rank() for H in HH]==[16,16,16,16]);ck(all(H.trace()==1 for H in HH))
eq(HH[a]*HH[b],HH[b]*HH[a]);eq(HH[c]*HH[d],HH[d]*HH[c])
# Exact full pair e and f relative charge vectors and projectors.
er=[eReg[a][i]/eReg[b][i] for i in range(2)];fr=[fReg[c][j]/fReg[d][j] for j in range(2)]
U=[(er[i],fr[j]) for i,j in regs]
charge={};projs={}
for k,i,j in [('e',a,b),('f',c,d)]:
    dd0={}
    for rr,h,m in product(range(4),range(2),range(2)):
        lam=(pReg[i][rr]/pReg[j][rr])*(inn[i][h]/inn[j][h])*(mark[i][m]/mark[j][m])
        v=kr(col(rr,4),inV[i][:,h],markV[i][:,m]);dd0[lam]=dd0.get(lam,Z(24))+pr(v)
    charge[k]=sorted(dd0);projs[k]=dd0
    support=sum(dd0.values(),Z(24))
    ck(support.rank()==16);eq(support*support,support)
    eq(support*HH[i],HH[i]);eq(support*HH[j],HH[j])
    eq(sum((lam*P0*HH[j]*P0 for lam,P0 in dd0.items()),Z(24)),HH[i])
Pe=projs['e'][max(charge['e'])];Pf=projs['f'][max(charge['f'])]
ck((I(24)-Wpr)*Pe*Wpr!=Z(24));ck((I(24)-Wpr)*Pf*Wpr!=Z(24))
Ce=Ws.T*Pe*Ws;Cf=Ws.T*Pf*Ws
ck(Ce*Cf!=Cf*Ce) # no simultaneous original W charge measurement
# Actual physical full swap maps on two registers, internal/marker untouched.
K={(x,y):kr(col(x,4)*col(y,4).T,I(6)) for x,y in product(range(4),repeat=2)}
for x in range(4):eq(sum((K[x,y].T*K[x,y] for y in range(4)),Z(24)),I(24))
def delta(x,y):return tuple(U[x][k]/U[y][k] for k in (0,1))
def add(g,h):return tuple(x*y for x,y in zip(g,h))
for pair,k in [('e',0),('f',1)]:
    for x,y,lam,m in product(range(4),range(4),charge[pair],charge[pair]):
        if m!=lam*delta(x,y)[k]:
            eq(projs[pair][m]*K[x,y]*projs[pair][lam],Z(24))
# Original full sources underfill by factor1/2, both weak pairs reversible.
p=[[R(1,4)*u for u in pReg[i]] for i in rows]
q=[[R(1,2)*u for u in pReg[i]] for i in rows]
P=[v[:] for v in p];Q=[v[:] for v in q];outside={}
for y,z in product(range(4),[(a,b),(c,d)]):
    out=len(P[0]);outside[out]=y
    for i in rows:P[i].append(p[i][y] if i in z else R(0))
for A in combinations(rows,3):
    y=len(Q[0])
    for i in rows:Q[i].append(R(1,6) if i in A else R(0))
    E=set((a,b)) if {a,b}<=set(A) else {c,d}
    for mask in [E,set(A)-E]:
        out=len(P[0]);outside[out]=y
        for i in rows:P[i].append(R(1,6) if i in mask else R(0))
for i in rows:ck(sum(P[i])==sum(Q[i])==1)
def op(A,x,y):
    if x<4:return K[x,y]*A*K[x,y].T if y<4 else Z(24)
    return A if outside[x]==y else Z(24)
for i,y in product(rows,range(len(Q[0]))):
    eq(sum((P[i][x]*op(HH[i],x,y) for x in range(len(P[0]))),Z(24)),Q[i][y]*HH[i])
for x,A in product(range(len(P[0])),HH+[I(24)]):
    ck(sum(op(A,x,y).trace() for y in range(len(Q[0])))==A.trace())
def shared(T,A):return [x for x in range(len(T[0])) if all(T[i][x]>0 for i in A)]
def dmass(A,i):return sum(Q[i][y] for y in shared(Q,A))-sum(P[i][x] for x in shared(P,A))
ck(shared(P,rows)==shared(Q,rows)==list(range(4)))
for i in rows:ck(dmass(rows,i)==R(1,4))
for A in combinations(rows,3):ck(all(dmass(A,i)>0 for i in A))
for A in combinations(rows,2):
    if A in [(a,b),(c,d)]:
        ck(all(dmass(A,i)==0 for i in A))
        i,j=A;hh=[Counter(),Counter()]
        for T,c0 in zip([P,Q],hh):
            for x in shared(T,A):c0[T[i][x]/T[j][x]]+=T[j][x]
        ck(hh[0]==hh[1])
    else:ck(all(dmass(A,i)>0 for i in A))
# Exact finite reachable shift spaces, nonzero paths telescope actual swaps.
one=(R(1),R(1));reach={one:set(range(4))}
changed=True;iterations=0
while changed:
    changed=False;iterations+=1
    for g,ss0 in [(g,set(s0)) for g,s0 in reach.items()]:
        for y,x in product(ss0,range(4)):
            h=add(g,delta(x,y))
            if h not in reach:reach[h]=set()
            if x not in reach[h]:reach[h].add(x);changed=True
    ck(iterations<30)
ck(len(reach)==9 and reach[one]==set(range(4)))
for k,pair in enumerate(['e','f']):
    diff={lam/m for lam,m in product(charge[pair],repeat=2)}
    ck(all(g[k] in diff for g in reach))
# Some copies overlap strictly (not a hidden common spectral decomposition).
ck(any(s0<reach[one] for g,s0 in reach.items() if g!=one))
ck(any(g!=h and reach[g]&reach[h] for g,h in product(reach,repeat=2)))
WW={g:kr(I(4)[:,sorted(s0)],I(2)) for g,s0 in reach.items()}
kW={(x,y):Ws.T*K[x,y]*Ws for x,y in K}
for x,g in product(range(4),reach):
    B=WW[g];cp=Z(B.cols)
    for y in range(4):
        h=add(g,delta(x,y))
        if h not in reach:eq(kW[x,y]*B,Z(8,B.cols));continue
        A=WW[h].T*kW[x,y]*B
        eq(WW[h]*A,kW[x,y]*B);cp+=A.T*A
    eq(cp,I(B.cols))
def short(A,B):
    return B*(B.T*A.inv()*B).inv()*B.T
C=[]
for i in rows:
    # Marker common-support short is known from pair inverse on its own span.
    V0=kr(I(8),markV[i]);A=V0.T*HH[i]*V0
    D=V0.T*Ws
    C.append((D.T*A.inv()*D).inv())
    ck(C[i].is_positive_definite)
    for y in range(4):
        eq(sum((p[i][x]*kW[x,y]*C[i]*kW[x,y].T for x in range(4)),Z(8)),q[i][y]*C[i]/2)
Cflag={(i,g):short(C[i],WW[g]) for i,g in product((b,d),reach)}
for i,g in Cflag:
    ck((C[i]-Cflag[i,g]).is_positive_semidefinite);ck(Cflag[i,g].rank()==WW[g].cols)
for i,y,h in product((b,d),range(4),reach):
    A=Z(8)
    for x in range(4):
        g=tuple(a0/b0 for a0,b0 in zip(h,delta(x,y)))
        if g in reach:A+=p[i][x]*kW[x,y]*Cflag[i,g]*kW[x,y].T
    ck((q[i][y]*Cflag[i,h]-A).is_positive_semidefinite)
    eq(WW[h]*WW[h].T*A,A)
# Explicit trace-preserving retained flag scalar tables by register trace;
# no common diagonalization of original incompatible internal states.
labels=[(g,h) for g,S0 in reach.items() for h in sorted(S0)]
def raw(i,g,h):
    B=kr(col(h,4),I(2));return (B.T*Cflag[i,g]*B).trace()
J=[None]*4
for i in (b,d):J[i]=prob([raw(i,g,h) for g,h in labels])
J[a]=prob([g[0]*w for (g,h),w in zip(labels,J[b])])
J[c]=prob([g[1]*w for (g,h),w in zip(labels,J[d])])
maps=[]
for x,(g,y) in product(range(4),labels):
    h=add(g,delta(x,y));z=labels.index((g,y));w=labels.index((h,x))
    maps.append((x,z,y,w));ck(add(U[x],g)==add(U[y],h))
    for i,j in [(a,b),(c,d)]:ck(p[i][x]*J[i][z]/(p[j][x]*J[j][z])==q[i][y]*J[i][w]/(q[j][y]*J[j][w]))
debt={}
for y,w in product(range(4),range(len(labels))):
    rr=[q[i][y]*J[i][w]-sum(p[i][x]*J[i][z] for x,z,yy,ww in maps if yy==y and ww==w) for i in rows]
    ck(min(rr)>=0)
    for i,j in [(a,b),(c,d)]:ck(rr[i]*q[j][y]*J[j][w]==rr[j]*q[i][y]*J[i][w])
    debt[y,w]=rr
for i in rows:ck(sum(RR[i] for RR in debt.values())==sum(q[i])-sum(p[i]))
for i,j in [(a,b),(c,d)]:
    for k in [R(1,100),R(1,4),R(1),R(4),R(100)]:
        loss=lambda u,v:min(k*u,v)
        D0=sum(loss(q[i][y]*J[i][w],q[j][y]*J[j][w]) for y,w in debt)-sum(loss(p[i][x]*J[i][z],p[j][x]*J[j][z]) for x,z,_,_ in maps)
        ck(D0==sum(loss(rr[i],rr[j]) for rr in debt.values()))
print(f'PASS {n} exact assertions; actual 24D all-loose, 8D common W and two noncommuting oblique reversible weak pair charge projections; {len(reach)} finite reachable path-shift space copies, {len(labels)} positive joint-grade labels, exact short underfill and simultaneous pair nonlinear debt payments.')
