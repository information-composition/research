
"""Exact recursive augmented-height cutoff/shift convolution with retained width four."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
n=0
def ck(v):
    global n
    assert bool(v);n+=1
def sq(x):
    a,b=isqrt(x.numerator),isqrt(x.denominator);ck(a*a==x.numerator and b*b==x.denominator);return F(a,b)
a,b,j,c,d,e=range(6);rows=range(6);keep=(b,c,d,e)
# Actual outer positive physical tables on external-grade blocks. Some
# blocks neutral in all active likelihoods, others have matched high,
# strict medium positive signed head, lower negative target debt.
N=12;X=[(u,k) for u in range(N+1) for k in range(3)]
P={x:[F(0)]*6 for x in X};Q={y:[F(0)]*6 for y in X}
pheight={};qheight={};pcharge={};qcharge={};maps={}
def neutral(u):return u>=7
for u in range(N+1):
    h=[F(15+u),F(4+u%4),F(1,20)]
    kappa=[F(1),F(4),F(9)]
    for k in range(3):
        x=(u,k);pheight[x]=h[k];pcharge[x]=kappa[k]
        P[x][b]=[F(2),F(4),F(3)][k]
        P[x][j]=kappa[k]*P[x][b]
        P[x][a]=h[k]*sq(kappa[k])*P[x][b]
        P[x][c]=F(3+k);P[x][d]=F(1+k);P[x][e]=F(2,3)+k
        if neutral(u) or k!=1:maps[x]={x:F(1)}
        else:maps[x]={(u,1):F(1,2),(u,2):F(1,2)}
    for k in range(3):
        y=(u,k)
        incoming=[sum(P[x][i]*maps[x].get(y,0) for x in X if x[0]==u) for i in rows]
        qv=incoming[:]
        if not neutral(u) and k==2:
            # choose j/b ratio square, strictly lower active height.
            qv[b]=F(100);qv[j]=4*qv[b]
        # Every unresolved spectator debt supported on paired d/e;
        # c is an exact spectator, b and omitted active j/a exact on
        # acquired heights. Actual real maps TP before selecting peaks.
        if k!=2 or u%2:
            qv[d]+=F(1,5);qv[e]+=F(1,7)
        Q[y]=qv
        qcharge[y]=qv[j]/qv[b];qheight[y]=qv[a]/(qv[b]*sq(qcharge[y]))
        ck(all(v>0 for v in qv));ck(all(qv[i]>=incoming[i] for i in rows))
        ck(qv[a]==incoming[a] and qv[c]==incoming[c])
        ck((qv[d]>incoming[d])==(qv[e]>incoming[e]))
# Actual finite original faithful scalar flags, nontrivial external,
# height and charge profiles. Raw scalings harmless; anchor normalized.
C=(0,1);H={b:[F(1,2),F(1,2)],c:[F(1,4),F(3,4)],d:[F(2,5),F(3,5)],e:[F(4,7),F(3,7)]}
mh=[F(1),F(3)];mc=[F(1),F(4)]
H[j]=[mc[g]*H[b][g] for g in C]
H[a]=[mh[g]*sq(mc[g])*H[b][g] for g in C]
for g in C:ck(H[a][g]/sq(H[b][g]*H[j][g])==mh[g])
U=set(range(N+2))
def occurrence(T,labels,external):
    return [(x,z) for x,z in product(X,labels) if x[0]+external(z)==T]
def hist(vals):
    z=defaultdict(F)
    for h,m in vals:z[h]+=m
    return {h:m for h,m in z.items() if m}
delta={};cut={}
for T in U:
    real=occurrence(T,C,lambda g:g)
    for y,g in real:
        vv=[sum(P[x][i]*H[i][g]*maps[x].get(y,0) for x,f in real if f==g) for i in rows]
        ck(all(Q[y][i]*H[i][g]>=vv[i] for i in rows))
        ck(vv[a]==Q[y][a]*H[a][g] and vv[c]==Q[y][c]*H[c][g])
    delta[T]=hist([(pheight[x]*mh[g],P[x][b]*H[b][g]) for x,g in real]+[(qheight[y]*mh[g],-Q[y][b]*H[b][g]) for y,g in real])
    cut[T]=max(delta[T]) if delta[T] else None
    if cut[T] is not None:ck(delta[T][cut[T]]>0 and any(v<0 for v in delta[T].values()))
    # Actual acquired target maps at ALL heights >= cutoff, every charge.
    def selected(ins,x,g):
        h=(pheight if ins else qheight)[x]*mh[g]
        return cut[T] is None or h>=cut[T]
    for y,g in real:
        if not selected(False,y,g):continue
        incoming=[F(0)]*6
        for x,f in real:
            if f!=g or not selected(True,x,f):continue
            if pheight[x]*mh[f]!=qheight[y]*mh[g] or pcharge[x]*mc[f]!=qcharge[y]*mc[g]:continue
            w=maps[x].get(y,0)
            for i in rows:incoming[i]+=P[x][i]*H[i][f]*w
        debt=[Q[y][i]*H[i][g]-incoming[i] for i in rows]
        ck(min(debt)>=0 and all(debt[i]==0 for i in (a,b,j,c)))
        ck((debt[d]>0)==(debt[e]>0))
# Explicit lower selected-grade I(4) output with a nonzero SHIFT in
# all three augmented directions, plus arbitrary row-dependent laws.
shifts=[(0,F(2),F(4)),(1,F(1,2),F(9)),(2,F(3),F(1,4))]
law={b:[F(1,4),F(1,3),F(5,12)],c:[F(1,3),F(1,3),F(1,3)],
     d:[F(2,5),F(1,5),F(2,5)],e:[F(1,6),F(1,2),F(1,3)]}
labels=list(product(C,range(len(shifts))))
ext=lambda z:z[0]+shifts[z[1]][0]
ht=lambda z:mh[z[0]]*shifts[z[1]][1]
ch=lambda z:mc[z[0]]*shifts[z[1]][2]
Jw={i:{z:H[i][z[0]]*law[i][z[1]] for z in labels} for i in keep}
Jw[j]={z:ch(z)*Jw[b][z] for z in labels};Jw[a]={z:ht(z)*sq(ch(z))*Jw[b][z] for z in labels}
# Exact all retained raw grade-mass convolutions, independently of the
# arbitrary local output/support-preparation coordinates of other rows.
for i in keep:
    for g in set(ext(z) for z in labels):
        ck(sum(Jw[i][z] for z in labels if ext(z)==g)==sum(H[i][f]*law[i][s] for f,s in labels if f+shifts[s][0]==g))
V=[T for T in range(N+4) if all(T-v in U for v,h,q in shifts)]
strictN=fullN=0
for T in V:
    real=occurrence(T,labels,ext)
    dnew=hist([(pheight[x]*ht(z),P[x][b]*Jw[b][z]) for x,z in real]+[(qheight[y]*ht(z),-Q[y][b]*Jw[b][z]) for y,z in real])
    dconv=hist([(h*shifts[s][1],v*law[b][s]) for s in range(len(shifts)) for h,v in delta[T-shifts[s][0]].items()])
    ck(dnew==dconv)
    Hmax=max((cut[T-v]*h for v,h,q in shifts if cut[T-v] is not None),default=None)
    ck((max(dnew) if dnew else None)==Hmax)
    if Hmax is not None:ck(dnew[Hmax]>0);strictN+=1
    else:ck(not dnew);fullN+=1
    def active(ins,x,z):
        h=(pheight if ins else qheight)[x]*ht(z)
        return Hmax is None or h>=Hmax
    # At ANY acquired augmented occurrence, all shifts in the erosion
    # test give old valid external/height/charge (empty incidences valid).
    for ins in (False,True):
        for x,z in real:
            if not active(ins,x,z):continue
            h=(pheight if ins else qheight)[x]*ht(z)
            charge=(pcharge if ins else qcharge)[x]*ch(z)
            for vv,hs,cs in shifts:
                To=T-vv;ck(To in U and (cut[To] is None or h/hs>=cut[To]));ck(charge/cs>0)
    used=defaultdict(F);debts={}
    for y,z in real:
        if not active(False,y,z):continue
        incoming=[F(0)]*6
        for x,w in real:
            if w!=z or not active(True,x,w):continue
            if pheight[x]*ht(w)!=qheight[y]*ht(z) or pcharge[x]*ch(w)!=qcharge[y]*ch(z):continue
            beta0=maps[x].get(y,0)
            if beta0:used[x,w]+=beta0
            for i in rows:incoming[i]+=P[x][i]*Jw[i][w]*beta0
        rr=[Q[y][i]*Jw[i][z]-incoming[i] for i in rows]
        ck(min(rr)>=0 and all(rr[i]==0 for i in (a,b,j,c)))
        ck((rr[d]>0)==(rr[e]>0));debts[y,z]=rr
    for x,z in real:ck(0<=used[x,z]<=1)
    if Hmax is not None:
        reserve=sum(P[x][b]*Jw[b][z]*(1-used[x,z]) for x,z in real if pheight[x]*ht(z)==Hmax)
        # ALL targets at and above threshold paid, positive actual
        # REAL anchor reserve at threshold, all unpaid targets below.
        ck(reserve==dnew[Hmax]>0)
        ck(all(qheight[y]*ht(z)<Hmax for y,z in real if (y,z) not in debts))
    else:
        ck(all((y,z) in debts for y,z in real));ck(all(used[x,z]==1 for x,z in real))
ck(strictN>0 and fullN>0)
print(f'PASS {n} exact assertions; actual six-row positive-real TP outer, retained-width-four selected TNI inner, matched/strict active height and charge grades, three nonzero augmented shifts, {strictN} new strict and {fullN} all-neutral full sectors, exact anchor convolution/cutoff, simultaneous virtual spectator-upset debts and real positive capacity reserve.')
