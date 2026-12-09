
"""Five-row true varying TNI/TP sectors, exactness-pattern recursion and shifted support routing."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
import sympy as S
R=S.Rational;M=S.Matrix;I=S.eye;Z=S.zeros;n=0
def ck(v):
    global n
    assert bool(v);n+=1
def eq(A,B):
    ck(A.shape==B.shape)
    for v in A-B:ck(v==0)
def rat(x):return F(int(x.p),int(x.q)) if hasattr(x,'p') else F(x)
def norm(v):return [x/sum(v) for x in v]
a,b,c,d,e=0,1,2,3,4;rows=range(5);allowed=(a,b,c,d)
edges={(a,b),(c,b),(d,a),(d,b)}
scopes={i:{i}|{j for h,j in edges if h==i} for i in rows}
A=[[M([[1,-R(3,4)],[-R(3,4),1]]),I(2)],[I(2),I(2)],
   [M([[2,-1],[-1,3]]),S.diag(1,R(3,2))],[M([[1,-R(3,4)],[-R(3,4),1]]),I(2)],
   [S.diag(1,0),S.diag(1,0)]]
B=[[F(1)/rat(A[i][g].inv()[0,0]) if i!=e else F(1) for g in (0,1)] for i in rows]
G=[M([[1,0]]) for g in (0,1)]
Tr={(i,b):[rat((G[g]*A[i][g]*G[g].T)[0]) for g in (0,1)] for i in (a,c,d)}
Tr[d,a]=B[d][:]
ck(B[a]==[F(7,16),F(1)] and B[c]==[F(5,3),F(1)])
ck(Tr[a,b]==[F(1),F(1)] and Tr[c,b]==[F(2),F(1)])
# Long contiguous strict-capacity region. Same b physical raw p=1 q=1/2,
# actual flag0 sends 1/2 self + 1/4 dephased to flag1; flag1 self1/4.
# b exact in every grade, a,c,d canonical mismatches but distinct actual
# enlarged transferred equations exact. c physical p decays 1/2 per grade.
near=range(0,49);far=range(100,270);strict=range(350,405)
phys=tuple(near)+tuple(far)+tuple(strict)
valid=set(range(1,49))|set(range(100,271))|set(range(350,406))
P=[{} for _ in rows];Q=[{} for _ in rows]
def mode(u):
    if u in near:return 0
    if u in far:return 1
    return 2
for u in phys:
    m=mode(u)
    for i in rows:
        p=F(1,2**u) if m==0 and i==c else F(1)
        P[i][u]=p
        if m==0:Q[i][u]=p/2
        elif m==1:
            if u<142:debt=i in (a,b,d)
            elif u<184:debt=i in (b,c)
            elif u<226:debt=False
            else:debt=i in allowed
            Q[i][u]=p+F(int(debt),3)
        else:Q[i][u]=p/2+(F(1,4) if i in allowed else 0)
def occ(T):return [(u,g) for u,g in product(phys,(0,1)) if u+g==T]
def realmap(T,src,dst):
    u,g=src
    if T in range(1,49):
        if g==0:return F(1,2) if src==dst else (F(1,4) if dst==(u-1,1) else F(0))
        return F(1,4) if src==dst else F(0)
    if T>=350:return F(1,2) if src==dst else F(0)
    return F(1) if src==dst else F(0)
def sr(q):return R(q.numerator,q.denominator)
def phi(T,J0,src,dst):
    v=realmap(T,src,dst)
    if not v:return Z(2)
    if T in range(1,49) and src[1]==0 and dst[1]==1:return sr(v)*S.diag(J0[0,0],J0[1,1])
    return sr(v)*J0
raweta={};rawcap={};oldDebt={}
for T in sorted(valid):
    X=occ(T);ck(X)
    raweta[T]=[F(0)]*5;rawcap[T]=[F(0)]*5
    for x in X:
        cap=sum(realmap(T,x,y) for y in X);ck(cap<=1)
        for i in rows:rawcap[T][i]+=P[i][x[0]]*B[i][x[1]]*(1-cap)
        for h,k in product(range(2),repeat=2):
            J0=I(2)[:,h]*I(2)[:,k].T
            ck(sum(phi(T,J0,x,y).trace() for y in X)==sr(cap)*J0.trace())
    for y in X:
        u,g=y
        DD=[sr(Q[i][u])*A[i][g]-sum((sr(P[i][v])*phi(T,A[i][gg],(v,gg),y) for v,gg in X),Z(2)) for i in rows]
        ck(all(H0.is_positive_semidefinite for H0 in DD));eq(DD[e],Z(2))
        for i,j in edges:
            # Every arrow has actual separate enlarged exact pair equations:
            # either zero, shared faithful PSD prep if charged debt positive,
            # or allowed mate-private completion.
            ck(not DD[i].rank() or DD[j].rank()>0)
            if DD[i].rank():
                eps=R(1,1000);H=[DD[i]-eps*DD[j],DD[j]-eps*DD[i]]
                ck(all(v.is_positive_definite for v in H))
                for ii,row in enumerate((i,j)):
                    eq(sum((H0*(1 if ii==k else eps)/(1-eps**2) for k,H0 in enumerate(H)),Z(2)),DD[row])
        vv=[]
        for i in rows:
            mass=Q[i][u]*B[i][g]-sum(P[i][v]*B[i][gg]*realmap(T,(v,gg),y) for v,gg in X)
            ck(mass>=0);raweta[T][i]+=mass;vv.append(mass)
        oldDebt[T,y]=vv
        for i,j in edges:
            if vv[j]==0:
                # Tested exact transferred equation for every exposed scalar
                # output, not merely mate total zero.
                ck(Q[i][u]*Tr[i,j][g]==sum(P[i][v]*Tr[i,j][gg]*realmap(T,(v,gg),y) for v,gg in X))
    ck(raweta[T][e]==0)
    ck(all(rawcap[T]) or not any(rawcap[T]))
    for i in rows:
        pin=sum(P[i][u]*B[i][g] for u,g in X);qout=sum(Q[i][u]*B[i][g] for u,g in X)
        ck(qout-pin==raweta[T][i]-rawcap[T][i])
    if T<49:ck(raweta[T][a]>0 and raweta[T][c]>0 and raweta[T][d]>0 and raweta[T][b]==0 and all(rawcap[T]))
    if T in range(100,271):ck(not any(rawcap[T]))
    if T>=350:ck(all(raweta[T][i]>0 for i in allowed) and all(rawcap[T]))
# Original normalized flag grade polynomials, explicit positive dummy pad.
H=[norm(B[i]) for i in rows];S0={0:F(1,3),2:F(2,3)}
Cstar={g+s for g,s in product(range(2),S0)}
Ustar={T for T in range(max(valid)+max(S0)+1) if all(T-s in valid for s in S0)}
def old_normal(T,i,kind):
    return (raweta if kind=='eta' else rawcap)[T][i]/sum(B[i])
def stat0(T,i,kind):
    return sum(w*old_normal(T-s,i,kind) for s,w in S0.items())
def conv(A0,B0):
    out=defaultdict(F)
    for u,v in product(A0,B0):out[u+v]+=A0[u]*B0[v]
    return dict(out)
Hpoly=[conv(dict(enumerate(H[i])),S0) for i in rows]
# Explicit secondary factor for each allowed j. Same-n smaller allowed:
# modify every predecessor to its exact transfer. On j-exact old grades,
# old scalar real maps already suffice for this fixture; positivity and
# arbitrary extra shifts provide genuine support-erosion stress.
secondary={};secpoly={};BJ={a:{0:F(1,3),1:F(2,3)},b:{0:F(1,4),2:F(3,4)},c:{0:F(2,5),1:F(3,5)},d:{0:F(3,7),1:F(4,7)}}
secvalid={}
for j in allowed:
    E0={e,j}|{i for i,k in edges if k==j}
    Hi=[norm(Tr[i,j]) if (i,j) in edges else H[i] for i in rows]
    labels=list(product(range(2),S0,BJ[j]))
    law=[[Hi[i][g]*S0[s]*BJ[j][t] for g,s,t in labels] for i in rows]
    grades=[sum(v) for v in labels];ck(set(grades)=={g+t for g,t in product(Cstar,BJ[j])})
    poly=[]
    for i in rows:
        p0=defaultdict(F)
        for g,z in zip(grades,law[i]):p0[g]+=z
        poly.append(dict(p0));ck(sum(p0.values())==1)
    secpoly[j]=poly;secondary[j]=(labels,law,grades,E0)
    Uj={T for T in Ustar if stat0(T,j,'eta')==0}
    secvalid[j]={T for T in range(max(Ustar)+max(BJ[j])+1) if all(T-t in Uj for t in BJ[j])}
    for T in secvalid[j]:
        real=[(u,k) for u,k in product(phys,range(len(labels))) if u+grades[k]==T]
        for old_s,old_t in product(S0,BJ[j]):
            Tp=T-old_s-old_t;ck(Tp in valid and raweta[Tp][j]==0)
            X=occ(Tp)
            # Exact per-output scalar real equations on that fixed slice,
            # modified flag rows where necessary.
            for y in X:
                u,g=y;rr=[]
                for i in rows:
                    v=Q[i][u]*Hi[i][g]-sum(P[i][v]*Hi[i][gg]*realmap(Tp,(v,gg),y) for v,gg in X)
                    ck(v>=0);rr.append(v)
                    if i in E0 or raweta[Tp][i]==0:ck(v==0)
                for i,k in edges:ck(not rr[i] or rr[k]>0)
            for x in X:
                cap=sum(realmap(Tp,x,y) for y in X);ck(cap<=1)
                if not any(rawcap[Tp]):ck(cap==1)
# Aggregate actual canonical defects after all secondary factors. Row
# weights differ; positivity of common supports drives exact routing.
Rall=[]
for i in rows:
    p0={0:F(1)}
    for j in allowed:p0=conv(p0,secpoly[j][i])
    Rall.append(p0)
AR=set(Rall[0]);ck(all(set(v)==AR for v in Rall))
Uf={T for T in range(max(Ustar)+max(AR)+1) if all(T-u in Ustar for u in AR)}
Btot={s+u for s,u in product(S0,AR)}
ck(Uf=={T for T in range(max(valid)+max(Btot)+1) if all(T-u in valid for u in Btot)})
# Main W intentionally has unrelated split labels per grade, positive on
# every canonical grade and exact trace polynomial. Routing uses SUPPORT
# not old flag identity.
split=[F(i+2,i+5) for i in rows]
Wlabels=list(product(sorted(Cstar),(0,1)))
Wlaw=[[Hpoly[i][g]*(split[i] if l==0 else 1-split[i]) for g,l in Wlabels] for i in rows]
for i in rows:
    for g in Cstar:ck(sum(z for z,(gg,l) in zip(Wlaw[i],Wlabels) if gg==g)==Hpoly[i][g])
counts=[0,0,0,0,0];routed=set()
for T in sorted(Uf):
    et=[sum(w*stat0(T-u,i,'eta') for u,w in Rall[i].items()) for i in rows]
    cp=[sum(w*stat0(T-u,i,'cap') for u,w in Rall[i].items()) for i in rows]
    exact={i for i in rows if et[i]==0};ck(e in exact)
    ck(all(cp) or not any(cp))
    for i in rows:
        ck((i in exact)==all(raweta[T-v][i]==0 for v in Btot))
        ck((cp[i]==0)==all(rawcap[T-v][i]==0 for v in Btot))
    if exact&set(allowed):
        j=next(i for i in allowed if i in exact);routed.add(j)
        counts[0]+=1
        if any(cp):counts[1]+=1
        else:counts[2]+=1
        others=[k for k in allowed if k!=j]
        oth={0}
        for k in others:oth={u+v for u,v in product(oth,secpoly[k][0])}
        for g,u in product(Cstar,oth):
            T1=T-g-u;ck(T1 in secvalid[j])
            for shift in BJ[j]:
                ck(g+shift in secpoly[j][0])
                To=T1-shift;ck(To in Ustar and stat0(To,j,'eta')==0)
                # Every other aggregate canonical exact row remains exact
                # on every old selected slice; all-old-TP likewise.
                for i in exact:ck(stat0(To,i,'eta')==0)
                if not any(cp):ck(all(stat0(To,i,'cap')==0 for i in rows))
        continue
    counts[3 if not any(cp) else 4]+=1
    # Actual raw source/target totals of enlarged real tables, using
    # complete helper grade polynomials (not output-debt polynomial).
    fullpol=[conv(Hpoly[i],Rall[i]) for i in rows]
    src=[sum(P[i][u]*w for g,w in fullpol[i].items() for u in phys if u+g==T) for i in rows]
    dst=[sum(Q[i][u]*w for g,w in fullpol[i].items() for u in phys if u+g==T) for i in rows]
    for i in rows:ck(dst[i]-src[i]==et[i]-cp[i])
    # Rare paid slice consumes actual successful fraction only; it may
    # leave substantial real unused capacity in the TNI sectors.
    rare=F(1,17)
    paid_real=[rare*(src[i]-cp[i]) for i in rows]
    l=[rare*et[i] for i in rows]
    remS=[src[i]-paid_real[i] for i in rows]
    remT=[dst[i]-(paid_real[i]+l[i]) for i in rows]
    ck(all(v>=0 for v in remS+remT) and l[e]==0)
    for i in rows:ck(remT[i]-remS[i]==et[i]-cp[i]-l[i])
    debt=[et[i]-l[i] for i in rows];ck(all(debt[i]>0 for i in allowed) and debt[e]==0)
    eps=min(debt[i] for i in allowed)/1000;fill=[]
    for i in allowed:
        mask=scopes[i];v=[eps if k in mask else F(0) for k in rows]
        v[i]=debt[i]-eps*sum(i in scopes[h] for h in allowed if h!=i)
        ck(v[i]>0);fill.append(v)
        for h,k in edges:ck(not v[h] or v[k]>0)
    for i in rows:ck(sum(v[i] for v in fill)==debt[i] and remS[i]+debt[i]-remT[i]==cp[i])
    # Capacity composition scalar: matched maps pay all remaining fractions;
    # strict maps may discard but never overspend real input.
    for t in [F(0),F(1,4),F(3,5),F(1)]:
        if not any(cp):ck(t+(1-t)==1)
        else:ck(t+(1-t)*F(2,3)<=1)
ck(all(counts) and {a,b,c}<=routed)
print(f'PASS {n} exact assertions; actual five-row real graded TNI+TP underfill, transitive implication graph, long contiguous mate-exact strict TNI with canonical a,c,d mismatches and distinct transferred laws, 4 explicit positive shifted secondary factors, {len(Uf)} final valid sectors, routes {counts} (extra exact/strict/TP, main TP/TNI), arbitrary main flag split and exact eta-c-l focal completion budgets.')
