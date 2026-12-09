"""Exact mixed raw TP-short scopes and restricted Mobius/virtual telescope.
Actual six-row TNI physical map. Two exact rows, four surplus rows; full
target, genuine conditional reversible proper pair, fallback non-tight
singleton, negative all-surplus deficits deliberately excluded.
"""
from fractions import Fraction as F
from itertools import combinations,product
from collections import defaultdict
checks=0
def ck(v):
    global checks
    assert bool(v);checks+=1
def ps(A):
    a=tuple(sorted(A));return [frozenset(B) for r in range(len(a)+1) for B in combinations(a,r)]
n=6;rows=frozenset(range(n));E={0,1};M=rows-E
P=[tuple(map(F,v)) for v in [
    (2,1,2,4,1,1),    # full x; row4 full-tight
    (1,0,1,2,0,0),    # proper row2/3 reversible scope 023
    (3,0,0,0,0,0),    # exact0-only extra
    (0,2,0,0,0,0),    # exact1-only extra
    (0,0,0,0,0,2),    # surplus-only SUCCESS row5: fallback F5={5}
    (0,0,5,7,8,9),    # surplus-only DISCARD; negative all-surplus D
]]
K=[F(1)]*5+[F(0)]
q=tuple(sum(K[x]*P[x][i] for x in range(len(P))) for i in rows)
Q=[q]
d=tuple(sum(v[i] for v in P)-q[i] for i in rows)
ck(set(i for i in rows if not d[i])==E)
ck(all(v>0 for v in q))
ck(all(K[x]==1 for x,v in enumerate(P) if any(v[i] for i in E)))
def X(A):return [v for v in P if all(v[i] for i in A)]
SC=[A for A in ps(rows) if A&E]
def D(A,i):return q[i]-sum(v[i] for v in X(A))
for A in SC:
    for i in A:ck(D(A,i)>=0)
bad=[(A,i) for A in ps(M) if A for i in A if D(A,i)<0]
ck(bad) # raw normalized tight theorem cannot use these subsets
for B,C in product(SC,SC):
    for i in B:
        if D(B,i):continue
        for j in B&C:
            if not D(C,j):ck(D(B|C,i)==0)
def FF(A,i):
    B=[C for C in ps(A) if i in C and C&E and D(C,i)==0]
    return frozenset().union(*B) if B else frozenset({i})
def GG(A):
    edges=set()
    for C in ps(A):
        if not C&E:continue
        for i,j in combinations(C,2):
            if D(C,i) or D(C,j):continue
            if all(v[i]*q[j]==v[j]*q[i] for v in X(C)):edges.add(tuple(sorted((i,j))))
    return edges
def comps(A,ed):
    cc=[{i} for i in A]
    for i,j in ed:
        a=next(C for C in cc if i in C);b=next(C for C in cc if j in C)
        if a is not b:a.update(b);cc.remove(b)
    return cc
FT={A:{i:FF(A,i) for i in A} for A in SC}
GT={A:GG(A) for A in SC}
ck(FT[rows][2]==FT[rows][3]==frozenset({0,2,3}))
ck((2,3) in GT[rows] and FT[rows][4]==rows)
ck(FT[rows][5]==frozenset({5}) and all(D(A,5)>0 for A in SC if 5 in A))
V={}
for A in SC:
    scopes=FT[A];ed=GT[A];cc=comps(A,ed)
    for i in A:
        if len(A)>=2:ck((D(A,i)==0)==(scopes[i]==A))
        for j in scopes[i]:ck(scopes[j]<=scopes[i])
        if D(A,i)>0:ck(all(D(A,j)>0 for j in scopes[i]))
    for B in ps(A):
        if B&E:ck(GT[B]<=ed)
    for i,j in ed:
        ck(scopes[i]==scopes[j])
        for v in X(A):ck(v[i]*q[j]==v[j]*q[i])
    r={i:D(A,i) for i in A}
    active={i for i in A if r[i]>0}
    Flist={scopes[i] for i in active}
    maxF=[F0 for F0 in Flist if not any(F0<G0 for G0 in Flist)]
    real=[tuple(v[i] if i in A else F(0) for i in rows) for v in X(A)]
    virt=real[:]
    for F0 in maxF:
        ck(F0<A and F0<=active and all(scopes[i]<=F0 for i in F0))
        raw=[r[i]/sum(i in G0 for G0 in maxF) if i in F0 else F(0) for i in rows]
        fractions={i:F(j+1,len(cc)+2) for j,C0 in enumerate(cc) for i in C0}
        for side in (0,1):
            vec=tuple(raw[i]*(fractions[i] if side==0 else 1-fractions[i]) if i in A else F(0) for i in rows)
            ck({i for i in rows if vec[i]}==F0)
            for i,j in ed:ck(vec[i]*q[j]==vec[j]*q[i])
            virt.append(vec)
    target=tuple(q[i] if i in A else F(0) for i in rows)
    for i in rows:ck(sum(v[i] for v in virt)==target[i])
    # Actual virtual forward map is TP all input pieces -> single q;
    # f equivalences exactly connected G_A components incl fallback.
    for i,j in combinations(A,2):
        eq=all(v[i]*q[j]==v[j]*q[i] for v in virt)
        ck(eq==any(i in C0 and j in C0 for C0 in cc))
    V[A]=(real,virt,target)

def loss(forms,v):return min(sum(a*b for a,b in zip(f,v)) for f in forms)
def restrict(v,A):return tuple(v[i] if i in A else F(0) for i in rows)
def h(forms,A,v):
    return sum((-1)**(len(A)-len(B))*loss(forms,restrict(v,B)) for B in ps(A))
def form_seed(j):
    fs=[]
    for i in rows:fs.append(tuple(F(0) if k==i else F(1+(k+3*j+i)%13,5) for k in rows))
    fs.append(tuple(F(0) if k in M else F(1+(k+j)%7) for k in rows))
    fs.append(tuple(F((3*k+j)%17,7) for k in rows))
    return fs
def diag(v,w):return tuple(a*b for a,b in zip(v,w))
def telescope2(A):
    real,virt,tgt=V[A]
    # (L' normalized ⊕ N normalized)/2, rows exactly normalized.
    L=[tuple(v[i]/(2*q[i]) if i in A else F(0) for i in rows) for v in virt+[tgt]]
    for i in A:ck(sum(v[i] for v in L)==1)
    return L
nontrivial=0
for A in SC:
    if len(A)<2:continue
    real,virt,tgt=V[A];L=telescope2(A)
    for seed in (0,1,3,5):
        forms=form_seed(seed)
        ck(loss(forms,d)==0)
        w=tuple(F(1+(seed+2*i)%9) for i in rows)
        # Evaluate actual whole raw tag (physical sparse P/Q all slots)
        # and full-support interaction decomposition with same passive L.
        ACTP=[diag(diag(restrict(v,A),l),w) for v,l in product(P,L)]
        ACTQ=[diag(diag(restrict(q,A),l),w) for l in L]
        actual=sum(loss(forms,v) for v in ACTQ)-sum(loss(forms,v) for v in ACTP)
        summa=F(0)
        for B in ps(A):
            hb=sum(h(forms,B,v) for v in ACTQ)-sum(h(forms,B,v) for v in ACTP)
            if B<=M:ck(hb==0 and all(h(forms,B,v)==0 for v in ACTP+ACTQ))
            summa+=hb
        ck(actual==summa and actual>=0)  # actual P->Q raw comparison in this fixture
        # Critical raw virtual telescope identity: added proper pieces
        # have h_A zero regardless raw global deficits or passive masks.
        RR=[diag(diag(v,l),w) for v,l in product(real,L)]
        VV=[diag(diag(v,l),w) for v,l in product(virt,L)]
        NN=[diag(diag(tgt,l),w) for l in L]
        ha=sum(h(forms,A,v) for v in NN)-sum(h(forms,A,v) for v in RR)
        hv=sum(h(forms,A,v) for v in NN)-sum(h(forms,A,v) for v in VV)
        ck(ha==hv)
        if ha:nontrivial+=1
# A protected lower nonzero h_B on exact-meeting reversible triple
# B={0,2,3}, charged only to tight pair. Its raw lower tag scores all
# zero on chosen weights, even with sparse virtual passive labels. Verify
# virtual terminal telescope grade-linear payment exactly.
B=frozenset({0,2,3})
forms=[tuple(F(1) if i==0 else F(0) for i in rows),
       tuple(F(1) if i==2 else F(0) for i in rows),
       tuple(F(1,2) if i==3 else F(0) for i in rows)]
ck(loss(forms,d)==0)
L=telescope2(rows);real,virt,tgt=V[rows]
w=[F(1000)]+[F(1)]*(n-1)
for l in L:
    vv=[diag(diag(v,l),w) for v in P]
    tt=diag(diag(q,l),w)
    ck(h(forms,B,tt)==sum(h(forms,B,v) for v in vv))
    for v in virt:
        z=diag(diag(v,l),w)
        if all(z[i] for i in B):ck(h(forms,B,z)==z[2])
        else:ck(h(forms,B,z)==z[2]==0)
    zz=[diag(diag(v,l),w) for v in virt]
    ck(h(forms,B,tt)==sum(h(forms,B,v) for v in zz))
ck(nontrivial>0)
print("PASS exact assertions",checks,"negative surplus-only deficits",len(bad),"nonzero virtual interaction examples",nontrivial,"actual restricted union/grade scopes, raw Mobius and protected tight lower triple")
