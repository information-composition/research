"""Exact controls for raw TNI literal-nerve extension.
Actual noncommuting singular PSD witnesses, normalized-trash impossibility,
full/absent-full scalar private augmentation, uncovered surplus supports,
zero target/input rows, disjoint maximal faces and exact TNI maps.
"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict
import sympy as S
M,R,I,Z=S.Matrix,S.Rational,S.eye,S.zeros
checks=0
def ck(x):
    global checks
    assert bool(x);checks+=1
def eq(A,B):
    ck(A.shape==B.shape)
    for z in A-B:ck(z==0)
def powerset(A):
    A=tuple(A)
    return [frozenset(B) for n in range(len(A)+1) for B in combinations(A,n)]
def sr(x):return R(x.numerator,x.denominator) if isinstance(x,F) else R(x)
def norm(A):return A/A.trace()
def unit(d,i):return I(d)[:,i]
def masks(V):return frozenset(i for i,v in enumerate(V) if v)
def nerve(J):
    n=len(J);L=len(J[0])
    return {A for A in powerset(range(n)) if A and any(all(J[i][z] for i in A) for z in range(L))}
def quantum_nerve(H):
    n=len(H);dim=H[0].rows
    # intersection of supports is kernel of stacked orthogonal complements.
    Ns=[[v.T for v in h.nullspace()] for h in H]
    out=set()
    for B in powerset(range(n)):
        if not B:continue
        rows=[v for i in B for v in Ns[i]]
        mat=M.vstack(*rows) if rows else Z(0,dim)
        if mat.rank()<dim:out.add(B)
    return out
def verify_scalar(P,Q,J,K,trash=None):
    n=len(P);X=len(P[0]);Y=len(Q[0]);L=len(J[0])
    for i in range(n):ck(sum(J[i])>0 and min(J[i])>=0)
    for x,z in product(range(X),range(L)):
        u=sum(K.get((x,z,y,w),F(0)) for y,w in product(range(Y),range(L)))
        ck(0<=u<=1)
        if trash is not None:ck(u+trash.get((x,z),0)==1)
    for i,y,w in product(range(n),range(Y),range(L)):
        actual=sum(P[i][x]*J[i][z]*K.get((x,z,y,w),F(0)) for x,z in product(range(X),range(L)))
        ck(actual==Q[i][y]*J[i][w])
    if trash is not None:
        for i in range(n):
            actual=sum(P[i][x]*J[i][z]*trash.get((x,z),F(0)) for x,z in product(range(X),range(L)))
            ck(actual==(sum(P[i])-sum(Q[i]))*sum(J[i]))
def loss(forms,v):
    ck(all(z>=0 for z in v))
    return min(sum(a*x for a,x in zip(f,v)) for f in forms)
def forms_for(n,M,seed,restricted):
    # axis-normalized nonnegative forms, plus arbitrary finite action(s).
    out=[]
    for i in range(n):out.append(tuple(F(0) if j==i else F(1+(seed+3*i+5*j)%11,3) for j in range(n)))
    out.append(tuple(F((seed+7*j)%13,5) for j in range(n)))
    if restricted:out.append(tuple(F(0) if j in M else F(1+(seed+j)%5) for j in range(n)))
    return out
def gap(P,Q,J,forms):
    n=len(P);L=len(J[0])
    vp=[tuple(P[i][x]*J[i][z] for i in range(n)) for x,z in product(range(len(P[0])),range(L))]
    vq=[tuple(Q[i][y]*J[i][z] for i in range(n)) for y,z in product(range(len(Q[0])),range(L))]
    return sum(loss(forms,v) for v in vq)-sum(loss(forms,v) for v in vp)

# Full common physical target, genuine mixed raw TNI, noncommuting
# singular helpers with one common ray. Naive TP quantum/ordinary
# completion with a returned helper on trash is actually impossible.
a,b,c=range(3);dim=3
E0=unit(dim,0)*unit(dim,0).T
Eb=unit(dim,1)*unit(dim,1).T;Ec=unit(dim,2)*unit(dim,2).T
Hb=M([[R(1,5),R(1,10),0],[R(1,10),R(4,5),0],[0,0,0]])
Hc=M([[R(1,4),0,R(1,10)],[0,0,0],[R(1,10),0,R(3,4)]])
H=[E0,Hb,Hc]
ck([h.rank() for h in H]==[1,2,2] and all(h.is_positive_semidefinite and h.trace()==1 for h in H))
ck(Hb*Hc!=Hc*Hb)
ck(quantum_nerve(H)==set(powerset(range(3)))-{frozenset()})
P=[[F(1),F(0)],[F(1,4),F(1)],[F(1,4),F(1)]]
Q=[[F(1),F(0),F(0)],[F(1,4),F(1,2),F(0)],[F(1,4),F(0),F(1,2)]]
coef_b=R(1,2)/Hb[1,1];coef_c=R(1,2)/Hc[2,2]
def op(A,x,y):
    if x==0:return A if y==0 else Z(A.rows)
    if y==1:return coef_b*(Eb*A).trace()*Hb
    if y==2:return coef_c*(Ec*A).trace()*Hc
    return Z(A.rows)
for x in (0,1):
    cap=I(dim) if x==0 else coef_b*Eb+coef_c*Ec
    ck((I(dim)-cap).is_positive_semidefinite)
    for h,k in product(range(dim),repeat=2):
        A=unit(dim,h)*unit(dim,k).T
        ck(sum(op(A,x,y).trace() for y in range(3))==(cap*A).trace())
for i,y in product(range(3),range(3)):
    eq(sum((sr(P[i][x])*op(H[i],x,y) for x in (0,1)),Z(dim)),sr(Q[i][y])*H[i])
d=[sum(P[i])-sum(Q[i]) for i in range(3)];ck(d==[0,F(1,2),F(1,2)])
# Both surplus rows active on every physical source; full joint target
# mass after adding conventional physical trash d is strictly too small.
B={b,c}
for i in B:
    mass_source=sum(P[i][x] for x in range(2) if all(P[j][x] for j in B))
    mass_target=sum(Q[i][y] for y in range(3) if all(Q[j][y] for j in B))+d[i]
    ck(mass_source==F(5,4) and mass_target==F(3,4) and mass_source>mass_target)
# Any returned common-helper normalized TP would preserve common-label
# column budget: multiply the strict inequality by positive mass on common
# helper labels. No such normalizing quantum reset/ordinary witness exists.

# Raw common tag gap exactly -2*g(d). Private augmentation L=3 and
# a SINGLE unreturned scalar trash achieve actual ordinary TP.
J0=[[F(1)],[F(1)],[F(1)]]
J=[[F(1),F(0),F(0)],[F(1),F(2),F(0)],[F(1),F(0),F(2)]]
K={}
for z in range(3):K[(0,z,0,z)]=F(1)
K[(1,1,1,0)]=F(1,4);K[(1,1,1,1)]=F(1,2)
K[(1,2,2,0)]=F(1,4);K[(1,2,2,2)]=F(1,2)
trash={(x,z):1-sum(K.get((x,z,y,w),F(0)) for y,w in product(range(3),range(3))) for x,z in product(range(2),range(3))}
verify_scalar(P,Q,J,K,trash)
ck(nerve(J)==quantum_nerve(H))
Jn=[[v/sum(J[i]) for v in J[i]] for i in range(3)]
verify_scalar(P,Q,Jn,K)
for seed in range(40):
    for res in (False,True):
        forms=forms_for(3,{1,2},seed,res)
        gd=loss(forms,d);D=gap(P,Q,J0,forms)
        ck(D==-2*gd)
        ck(gap(P,Q,J,forms)==D)
        ck(D+3*gd>=0)
        if res:ck(gd==0 and D==0)

# No full physical target; two overlapping maximal target masks F/G with
# shared exact pair, UNCOVERED surplus-only source mask; extra zero-target
# surplus row and zero-input row. Noncommuting actual singular witness.
n=6;ee,ff,bb,cc,dd,zz=range(n);dim=4
h0=unit(dim,0)*unit(dim,0).T
def emb(A,inds):
    B=M.hstack(*(unit(dim,i) for i in inds));return B*A*B.T
HB=emb(Hb.extract([0,1],[0,1]),[0,1])
HC=emb(Hc.extract([0,2],[0,2]),[0,2])
HD=R(1,5)*h0+R(4,5)*unit(dim,3)*unit(dim,3).T
HH=[h0,h0,HB,HC,HD,h0]
PP=[[F(1),F(0)],[F(2),F(0)],[F(0),F(1)],[F(0),F(1)],[F(0),F(1)],[0,0]]
QQ=[[F(1,2),F(1,2)],[F(1),F(1)],[F(2,5),0],[0,F(2,5)],[0,0],[0,0]]
PB=unit(dim,1)*unit(dim,1).T;PC=unit(dim,2)*unit(dim,2).T
kb=R(2,5)/HB[1,1];kc=R(2,5)/HC[2,2]
def op2(A,x,y):
    if x==0:return A/2
    return kb*(PB*A).trace()*HB if y==0 else kc*(PC*A).trace()*HC
for x in (0,1):
    cap=I(dim) if x==0 else kb*PB+kc*PC
    ck((I(dim)-cap).is_positive_semidefinite)
    for h,k in product(range(dim),repeat=2):
        A=unit(dim,h)*unit(dim,k).T
        ck(sum(op2(A,x,y).trace() for y in (0,1))==(cap*A).trace())
for i,y in product(range(n),range(2)):
    eq(sum((sr(PP[i][x])*op2(HH[i],x,y) for x in (0,1)),Z(dim)),sr(QQ[i][y])*HH[i])
ck(quantum_nerve(HH)==set(powerset(range(n)))-{frozenset()})
D=[sum(PP[i])-sum(QQ[i]) for i in range(n)]
ck(D==[0,0,F(3,5),F(3,5),1,0])
F0={ee,ff,bb};G0={ee,ff,cc};A0={ee,ff}
SM={bb,cc,dd};ck(not SM<=F0 and not SM<=G0)
# J full + negative intersection-only tag on exact pair; zero-input
# row z assigned positive after local comparison, so ignore in gap tests.
P5=[r for i,r in enumerate(PP) if i!=zz];Q5=[r for i,r in enumerate(QQ) if i!=zz]
Jraw=[[F(1),F(1)],[F(1),F(1)],[F(1),F(0)],[F(1),F(0)],[F(1),F(0)]]
Jbase=[[F(1)] for i in range(5)]
for seed in range(40):
    forms=forms_for(5,{bb,cc,dd},seed,True)
    ck(loss(forms,D[:5])==0)
    for Tab in (P5,Q5):
        for x in range(len(Tab[0])):
            v=tuple(Tab[i][x] for i in range(5))
            def cut(B):return tuple(v[i] if i in B else 0 for i in range(5))
            ck(loss(forms,v)==loss(forms,cut(F0))+loss(forms,cut(G0))-loss(forms,cut(A0)))
    # Restricted local ordinary scalar raw TNI on F/G: x_E splits,
    # x_M one active petal, can send q=.4 and discard. Verify local gap.
    def fg(B):
        vals=[]
        for Tab in (P5,Q5):
            vals.append(sum(loss(forms,tuple(Tab[i][x] if i in B else 0 for i in range(5))) for x in range(len(Tab[0]))))
        return vals[1]-vals[0]
    ck(fg(F0)>=0 and fg(G0)>=0)
    ck(gap(P5,Q5,Jraw,forms)==fg(F0)+fg(G0))
# Actual post-augmentation helper and scalar maps. Label0 common,1 ef
# tag, labels2/3/4 private surplus b,c,d. Row z arbitrary positive.
J2=[[1,1,0,0,0],[1,1,0,0,0],[1,0,2,0,0],[1,0,0,2,0],[1,0,0,0,2],[1,1,1,1,1]]
J2=[list(map(F,row)) for row in J2]
K2={}
for z in (0,1):
    for y in (0,1):K2[(0,z,y,z)]=F(1,2)
for i,z,y in ((bb,2,0),(cc,3,1)):
    K2[(1,z,y,0)]=F(1,5);K2[(1,z,y,z)]=F(2,5)
tr2={(x,z):1-sum(K2.get((x,z,y,w),F(0)) for y,w in product(range(2),range(5))) for x,z in product(range(2),range(5))}
verify_scalar(PP,QQ,J2,K2,tr2)
verify_scalar(PP,QQ,[[v/sum(row) for v in row] for row in J2],K2)
ck(nerve(J2)==quantum_nerve(HH))
for seed in range(40):
    forms=forms_for(5,{bb,cc,dd},seed,False)
    ck(gap(P5,Q5,Jraw,forms)+3*loss(forms,D[:5])>=0)

# Multiple maximal original supports, disjoint face assembly and exact
# nerve, using first full fixture plus one exact row and zero-input row.
HH3=H+[norm(Eb+Ec),Eb]
NN=quantum_nerve(HH3)
faces=[B for B in NN if not any(B<C for C in NN)]
ck(set(faces)=={frozenset((0,1,2)),frozenset((1,3,4)),frozenset((2,3))})
P3=[r+[F(0)] for r in P]+[[0,0,F(1)],[0,0,0]]
Q3=[r+[F(0)] for r in Q]+[[0,0,0,F(1)],[0,0,0,0]]
# Use actual original noncommuting quantum maps on x0/x1; x2 identity
# to y3. Extra rows inactive there except row3.
for i,y in product(range(5),range(4)):
    actual=Z(3)
    if y<3:
        actual+=sum((sr(P3[i][x])*op(HH3[i],x,y) for x in (0,1)),Z(3))
    if y==3:actual+=sr(P3[i][2])*HH3[i]
    eq(actual,sr(Q3[i][y])*HH3[i])
faces=sorted(faces,key=lambda B:tuple(sorted(B)))
# Full abc comparator from above; bf and cf ordinary exact TNI share
# single label (zero-input z on bf extended). Label offsets explicit.
local=[]
for B in faces:
    if B==frozenset((0,1,2)):
        local.append((B,3,{i:Jn[i] for i in B},K))
    else:
        i=1 if 1 in B else 2;y=1 if i==1 else 2
        km={(0,0,0,0):F(1),(1,0,y,0):F(1,2),(2,0,3,0):F(1)}
        local.append((B,1,{h:[F(1)] for h in B},km))
Lsum=sum(k for _,k,_,_ in local)
J3=[[F(0)]*Lsum for _ in range(5)];K3={};off=0
for B,k,law,km in local:
    for i in B:
        w=F(1,sum(i in C for C in faces))
        for z in range(k):J3[i][off+z]=w*law[i][z]
    for (x,z,y,w),p0 in km.items():K3[(x,off+z,y,off+w)]=p0
    off+=k
ck(all(sum(row)==1 for row in J3))
verify_scalar(P3,Q3,J3,K3)
ck(nerve(J3)==NN)
print("PASS exact assertions",checks,"actual singular noncommuting mixed TNI, normalized trash-return obstruction, unsupported surplus masks, raw scalar trash and disjoint maximal nerve faces")
