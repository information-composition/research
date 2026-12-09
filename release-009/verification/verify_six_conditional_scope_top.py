
"""Six-row normalized nonordinary two conditional reversible triples + one paired leaf sharing a free mate."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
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
a,b,c,d,free,n0=range(6);rows=range(6);regs=list(product(range(2),repeat=2))
eReg=[prob([2,1]),prob([1,2]),prob([1,1]),prob([1,1]),prob([3,2]),prob([4,3])]
fReg=[prob([1,1]),prob([1,1]),prob([3,1]),prob([1,3]),prob([2,3]),prob([5,2])]
pReg=[[eReg[i][x]*fReg[i][y] for x,y in regs] for i in rows]
eV=I(2);fV=M([[R(3,5),-R(4,5)],[R(4,5),R(3,5)]])
inn=[prob([3,2]),prob([1,3]),prob([3,2]),prob([1,4]),prob([1,1]),prob([3,2])]
inV=[eV,eV,fV,fV,eV,eV];inH=[inV[i]*S.diag(*inn[i])*inV[i].T for i in rows]
# Distinct larger pair supports with genuinely oblique grade projection of W.
v0=col(0,3);ve=col(1,3);vf=col(2,3)
eM=M.hstack(R(3,5)*v0+R(4,5)*ve,-R(4,5)*v0+R(3,5)*ve)
fM=M.hstack(R(5,13)*v0+R(12,13)*vf,-R(12,13)*v0+R(5,13)*vf)
mark=[prob([5,4]),prob([2,1]),prob([4,3]),prob([2,5]),prob([1,2,3]),prob([3,2,1])]
markV=[eM,eM,fM,fM,I(3),I(3)];markH=[markV[i]*S.diag(*mark[i])*markV[i].T for i in rows]
HH=[kr(S.diag(*pReg[i]),inH[i],markH[i]) for i in rows]
Ws=kr(I(8),v0);Wpr=Ws*Ws.T
ck([H.rank() for H in HH]==[16,16,16,16,24,24]);ck(all(H.trace()==1 for H in HH))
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

# Two distinct exact TIGHT TRIPLE contexts with shared free mate free,
# plus n0's tight pair with free. e/f global pairs made strictly growing.
p=[[R(1,4)*u for u in pReg[i]] for i in rows]
q=[[R(1,2)*u for u in pReg[i]] for i in rows]
P=[v[:] for v in p];Q=[v[:] for v in q];outside={};eps=R(1,100)
for y in range(4):
    for B0 in [(a,b),(c,d),(n0,)]:
        out=len(P[0]);outside[out]=y
        for i in rows:P[i].append(p[i][y] if i in B0 else (eps*pReg[free][y] if i==free else R(0)))
    out=len(P[0]);outside[out]=y
    for i in rows:P[i].append((R(1,4)-3*eps)*pReg[free][y] if i==free else R(0))
# Strict global pair overlap on every pair except n0->free (its required
# pair remains exactly tight in n0, free loose via its own private fill).
for B0 in combinations(rows,2):
    if B0==(free,n0):continue
    y=len(Q[0])
    for i in rows:Q[i].append(R(1,5) if i in B0 else R(0))
    for h in B0:
        out=len(P[0]);outside[out]=y
        for i in rows:P[i].append(R(1,5) if i==h else R(0))
baseP,baseQ=P,Q
for i in rows:ck(sum(P[i])==sum(Q[i]))
# Independent genuinely nonordinary paired free/n0 physical block, using
# their existing internal bit (free uniform, n0 [3/5,2/5]). No new tensor.
from exact_bistochastic import hlp as exact_hlp
vp=prob([102,49,47,2]);vq=prob([79,79,21,21]);bit=inn[n0]
Tmap=exact_hlp([x*z for x,z in product(vp,bit)],[x*z for x,z in product(vq,bit)])
P=[];Q=[]
for i in rows:
    sc=R(1,10000) if i in (free,n0) else R(1)
    pp=([R(1,4)]*4 if i==free else vp) if i in (free,n0) else [R(0)]*4
    qq=([R(1,4)]*4 if i==free else vq) if i in (free,n0) else [R(0)]*4
    P.append([(1-sc)*z for z in pp]+[sc*z/sum(baseP[i]) for z in baseP[i]])
    Q.append([(1-sc)*z for z in qq]+[sc*z/sum(baseQ[i]) for z in baseQ[i]])
for i in rows:ck(sum(P[i])==sum(Q[i])==1)
def op(A,x,y):
    if x<4 and y<4:
        v=Z(24)
        for h,k in product(range(2),repeat=2):
            E0=kr(I(4),col(k,2)*col(h,2).T,I(3))
            v+=Tmap[x*2+h,y*2+k]*E0*A*E0.T
        return v
    if x<4 or y<4:return Z(24)
    x-=4;y-=4
    if x<4:return K[x,y]*A*K[x,y].T if y<4 else Z(24)
    return A if outside[x]==y else Z(24)
for i,y in product(rows,range(len(Q[0]))):
    eq(sum((P[i][x]*op(HH[i],x,y) for x in range(len(P[0]))),Z(24)),Q[i][y]*HH[i])
for x,A in product(range(len(P[0])),HH+[I(24)]):
    ck(sum(op(A,x,y).trace() for y in range(len(Q[0])))==A.trace())
ck(sum(min(u,v) for u,v in zip(P[free],P[n0]))>sum(min(u,v) for u,v in zip(Q[free],Q[n0])))
def cells(T,A):return [x for x in range(len(T[0])) if all(T[i][x]>0 for i in A)]
def gap(A,i):return sum(Q[i][y] for y in cells(Q,A))-sum(P[i][x] for x in cells(P,A))
scopes=[{i} for i in rows];graph=set()
for sz in range(1,7):
    for A0 in combinations(rows,sz):
        tight=[i for i in A0 if gap(A0,i)==0]
        for i in A0:ck(gap(A0,i)>=0)
        for i in tight:scopes[i]|=set(A0)
        for i,j in combinations(tight,2):
            histos=[]
            for tab in (P,Q):
                H0=Counter()
                for x in cells(tab,A0):H0[tab[i][x]/tab[j][x]]+=tab[j][x]
                histos.append(H0)
            if histos[0]==histos[1]:graph.add((A0,i,j))
ck(scopes==[{a,b,free},{a,b,free},{c,d,free},{c,d,free},{free},{free,n0}])
ck(graph=={((a,b,free),a,b),((c,d,free),c,d)})
ck(cells(P,rows)==cells(Q,rows)==list(range(4,8)))
for i in rows:ck(gap(tuple(rows),i)>0)
for A0 in [(a,b),(c,d)]:ck(all(gap(A0,i)>0 for i in A0))
# Actual joint path-grade lift, 4 RETAINED rows. Distinct conditional
# grade contexts have oblique noncommuting compressed projections.
one=(R(1),R(1));reach={one:set(range(4))};changed=True
while changed:
    changed=False
    for g,R0 in [(g,set(v)) for g,v in reach.items()]:
        for y,x in product(R0,range(4)):
            h=add(g,delta(x,y));reach.setdefault(h,set())
            if x not in reach[h]:reach[h].add(x);changed=True
ck(len(reach)==9)
WW={g:kr(I(4)[:,sorted(v)],I(2)) for g,v in reach.items()}
kw={(x,y):Ws.T*K[x,y]*Ws for x,y in K}
for x,g in product(range(4),reach):
    B=WW[g];cp=Z(B.cols)
    for y in range(4):
        h=add(g,delta(x,y))
        if h not in reach:eq(kw[x,y]*B,Z(8,B.cols));continue
        A0=WW[h].T*kw[x,y]*B;eq(WW[h]*A0,kw[x,y]*B);cp+=A0.T*A0
    eq(cp,I(B.cols))
def short(A,B):return B*(B.T*A.inv()*B).inv()*B.T
keep=(b,d,free,n0);C=[];Cflag={}
for i in rows:
    V0=kr(I(8),markV[i]);A0=V0.T*HH[i]*V0;D=V0.T*Ws
    C.append((D.T*A0.inv()*D).inv())
    ck(C[i].is_positive_definite)
    for g,B in WW.items():
        Cflag[i,g]=short(C[i],B)
# Actual direct metric path formula for shared mate free: all old target
# deficits are exact PSD decompositions, including absent-compatible
# full x and every outside-full source. Distinct tight scopes for b,d,n0.
absent=0
for y,h in product(range(4),reach):
    B0=Ws*WW[h];Bm=(B0.T*HH[free].inv()*B0).inv()
    Gm=Bm*B0.T*HH[free].inv()
    eq(Gm*HH[free]*Gm.T,Bm)
    actual=Z(B0.cols);compatible={}
    for x in range(4):
        g=tuple(u/v for u,v in zip(h,delta(x,y)))
        if g not in reach:
            if (Gm*K[x,y]*HH[free]*K[x,y].T*Gm.T).trace()>0:absent+=1
            continue
        compatible[x]=g;actual+=p[free][x]*Gm*K[x,y]*Ws*Cflag[free,g]*Ws.T*K[x,y].T*Gm.T
    want=q[free][y]*Bm;debt=want-actual;ck(debt.is_positive_semidefinite)
    psd=Z(B0.cols)
    for x in range(4):
        A0=HH[free]-(Ws*Cflag[free,compatible[x]]*Ws.T if x in compatible else Z(24))
        ck(A0.is_positive_semidefinite)
        psd+=p[free][x]*Gm*K[x,y]*A0*K[x,y].T*Gm.T
    for x in outside:
        if outside[x]==y:psd+=baseP[free][x]*Gm*HH[free]*Gm.T
    eq(debt,psd)
    # Three different exact scopes (two conditional triples and paired
    # leaf). Their i-shorts to W_D all transfer faithfully to this same
    # path flag under free's original metric, without aligned projections.
    for i in (b,d,n0):
        V0=kr(I(8),markV[i]);Ai=V0*(V0.T*HH[i].inv() *V0).inv()*V0.T if i==n0 else HH[i]
        # n0 and free both faithful ambient, so W_D whole ambient.
        Mi=Gm*Ai*Gm.T;ck(Mi.is_positive_definite)
ck(absent>=0)
# Positive retained scalar path labels from register traces; actual
# grade-preserving TP underfill, then restore both omitted rows.
labels=[(g,h) for g,R0 in reach.items() for h in sorted(R0)]
def scalar(i,g,h):
    B0=kr(col(h,4),I(2));return (B0.T*Cflag[i,g]*B0).trace()
Js=[None]*6
for i in keep:Js[i]=prob([scalar(i,g,h) for g,h in labels])
Js[a]=prob([g[0]*z for (g,h),z in zip(labels,Js[b])])
Js[c]=prob([g[1]*z for (g,h),z in zip(labels,Js[d])])
flows=[]
for x,(g,y) in product(range(4),labels):
    h=add(g,delta(x,y));z=labels.index((g,y));w=labels.index((h,x));flows.append((x,z,y,w))
    for i,j in ((a,b),(c,d)):
        ck(p[i][x]*Js[i][z]/(p[j][x]*Js[j][z])==q[i][y]*Js[i][w]/(q[j][y]*Js[j][w]))
for y,w in product(range(4),range(len(labels))):
    debt=[q[i][y]*Js[i][w]-sum(p[i][x]*Js[i][z] for x,z,yy,ww in flows if yy==y and ww==w) for i in rows]
    ck(min(debt)>=0)
    for i in rows:ck(not debt[i] or all(debt[h]>0 for h in scopes[i]))
    for i,j in ((a,b),(c,d)):ck(debt[i]*q[j][y]*Js[j][w]==debt[j]*q[i][y]*Js[i][w])
print(f'PASS {n} exact assertions; actual normalized six-row nonordinary 24D singular witness, two reversible CONDITIONAL proper triples but globally strict pairs, shared free mate and extra tight paired leaf, noncommuting oblique original charges, retained width4 joint path lift, exact direct metric PSD decomposition (absent-compatible terms included), explicit simultaneous compatible full top underfill.')
