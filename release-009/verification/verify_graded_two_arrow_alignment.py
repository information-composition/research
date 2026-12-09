
"""Two simultaneous charged rows, distinct transferred polynomials, common Newton alignment."""
from itertools import product
import sympy as S
R=S.Rational;I=S.eye;Z=S.zeros;M=S.Matrix;n=0
def ck(v):
    global n
    assert bool(v);n+=1
def eq(A,B):
    ck(A.shape==B.shape)
    for v in A-B:ck(v==0)
def state(A):return A/A.trace()
a,b,c=0,1,2;rows=range(3);w=M([1,0]);Pw=w*w.T
A=[[M([[1,-R(3,4)],[-R(3,4),1]]),I(2)],[I(2),I(2)],[M([[2,-1],[-1,3]]),S.diag(1,R(3,2))]]
B=[[R(1)/(w.T*A[i][g].inv()*w)[0] for g in (0,1)] for i in rows]
G=[B[b][g]*w.T*A[b][g].inv() for g in (0,1)]
Mtr={i:[(G[g]*A[i][g]*G[g].T)[0] for g in (0,1)] for i in (a,c)}
ck(B[a]==[R(7,16),1] and B[b]==[1,1] and B[c]==[R(5,3),1])
ck(Mtr[a]==[1,1] and Mtr[c]==[2,1])
# Two separate actual enlarged pair families a/b and c/b share same
# faithful real W flags, real maps TP. Old mate-tight grades alternate.
left,far,last=5,20,80;phys=tuple(range(left+1))+tuple(range(far,last+1))
valid=set(range(1,left+1))|set(range(far,last+2));P=[{} for _ in rows];Q=[{} for _ in rows]
for u in phys:
    if u<=left:
        d=R(5)**(u//2)
        for i in rows:
            P[i][u]=2*d if u%2 else R(1)
            Q[i][u]=d if u%2 else P[i][u]+d*(2 if i==c else 1)
    else:
        for i in rows:
            P[i][u]=R(i+2,3)
            Q[i][u]=P[i][u]+int((u==far and i in (a,b)) or (u==far+1 and i in (b,c)))
def occ(T):return [(u,g) for u,g in product(phys,(0,1)) if u+g==T]
eta={};tight=[]
for T in sorted(valid):
    X=occ(T);ck(X)
    donor=next(((u,g) for u,g in X if u<=left and u%2),None)
    rec=next(((u,g) for u,g in X if u<=left and not u%2),None)
    def phi(J,src,dst):
        if donor is None:return J if src==dst else Z(2)
        if src==donor:
            if dst==src:return J/2
            if dst==rec:return (S.diag(J[0,0],J[1,1]) if T%2 else J)/2
            return Z(2)
        return J if src==dst else Z(2)
    for src in X:
        for i,j in product(range(2),repeat=2):
            J=I(2)[:,i]*I(2)[:,j].T
            ck(sum(phi(J,src,dst).trace() for dst in X)==J.trace())
        for dst in X:ck((I(2)-Pw)*phi(Pw,src,dst)==Z(2))
    eta[T]=[R(0)]*3;Dreal={}
    for dst in X:
        u,g=dst
        D=[Q[i][u]*A[i][g]-sum((P[i][v]*phi(A[i][gg],(v,gg),dst) for v,gg in X),Z(2)) for i in rows]
        ck(all(z.is_positive_semidefinite for z in D))
        for i in (a,c):
            ck(D[i].rank()==0 or D[b].rank()>0)
            if D[i].rank():
                # True separate shared-support pair preparations on each
                # enlarged i/b family, no need a jointly paid outside cap.
                eps=R(1,1000);H=[D[i]-eps*D[b],D[b]-eps*D[i]]
                ck(all(z.is_positive_definite for z in H))
                for j,ii in enumerate((i,b)):
                    val=sum((Z0.trace()*(1 if k==j else eps)/(1-eps**2)*state(Z0) for k,Z0 in enumerate(H)),Z(2))
                    eq(val,D[ii])
            elif D[b].rank():
                # Allowed known b-private fill in one-way arrow.
                eq(D[b].trace()*state(D[b]),D[b])
        rr=[]
        for i in rows:
            m=Q[i][u]*B[i][g]-sum(P[i][v]*B[i][gg]*(w.T*phi(Pw,(v,gg),dst)*w)[0] for v,gg in X)
            ck(m>=0);rr.append(m);eta[T][i]+=m
        Dreal[dst]=rr
    if eta[T][b]==0:
        tight.append(T)
        for dst in X:
            u,g=dst;ck(not Dreal[dst][b])
            for i in (a,c):
                # Whole-mate-tight exposed equations are exact, with
                # distinct SAME-support positive transferred matrices.
                ck(Q[i][u]*Mtr[i][g]==sum(P[i][v]*Mtr[i][gg]*(w.T*phi(Pw,(v,gg),dst)*w)[0] for v,gg in X))
    if T<=left and T%2:ck(eta[T][a]>0 and eta[T][c]>0 and not eta[T][b])
F=[{u:Q[i][u]-P[i][u] for u in phys if Q[i][u]!=P[i][u]} for i in rows]
def coeff(f,h,T):return sum(v*h[T-u] for u,v in f.items() if T-u in (0,1))
for T in valid:
    for i in rows:ck(coeff(F[i],B[i],T)==eta[T][i])
for T in tight:
    for i in (a,c):ck(coeff(F[i],Mtr[i],T)==0)
supports=[set(F[i]) for i in rows]
for C0 in ((a,b),(b,c),(a,c),tuple(rows)):supports.append(set().union(*(set(F[i]) for i in C0)))
r=max(max(ss)-min(ss)+1 for ss in supports);S0=range(r+1);law=R(1,len(S0))
for ss in supports:
    ck({u+g+d for u,g,d in product(ss,(0,1),S0)}<={v+d for v,d in product({min(ss),max(ss)+1},S0)})
valid0={T for T in range(max(valid)+r+1) if all(T-d in valid for d in S0)};ck(valid0)
counts=[0,0,0]
for T in valid0:
    d0=[sum(law*eta[T-d][i] for d in S0) for i in rows]
    ck(min(d0)>=0 and (bool(d0[b]) or not(d0[a] or d0[c])))
    if not d0[b]:
        counts[0]+=1;ck(all(T-d in valid and not eta[T-d][b] for d in S0))
        for i in (a,c):
            ck(all(coeff(F[i],Mtr[i],T-d)==0 for d in S0))
            ck(not any(u in F[i] for u,g,d in product(phys,(0,1),S0) if u+g+d==T))
    if all(d0):counts[1]+=1
    if d0[b] and bool(d0[a])!=bool(d0[c]):counts[2]+=1
ck(counts[0]>0 and counts[1]>0 and counts[2]>0)
# Passive-factor stability and focal upset completion, independently
# allowing a-only/b or c-only/b coupled debt budgets.
passive={0:[R(1,3),R(2,5),R(3,7)],1:[R(2,3),R(3,5),R(4,7)]}
valid1=[T for T in range(max(valid0)+2) if all(T-d in valid0 for d in passive)]
for T in valid1:
    d0=[sum(passive[u][i]*law*eta[T-u-v][i] for u,v in product(passive,S0)) for i in rows]
    ck(min(d0)>=0 and (bool(d0[b]) or not(d0[a] or d0[c])))
    L={i for i in rows if d0[i]>0};supports0={a:{a,b},c:{c,b},b:{b}}
    if not L:continue
    eps=min(d0[i] for i in L)/1000;fill=[]
    for i in L:
        F0=supports0[i];ck(F0<=L)
        v=[eps if j in F0 else R(0) for j in rows]
        v[i]=d0[i]-eps*sum(i in supports0[h] for h in L if h!=i)
        ck(v[i]>0);fill.append(v)
    for i in rows:ck(sum(v[i] for v in fill)==d0[i])
    for v in fill:ck((not v[a] and not v[c]) or v[b]>0)
print(f'PASS {n} exact assertions; two simultaneous arrows a->b,c->b with actual old CP pair families, distinct transferred trace polynomials [1,1],[2,1], canonical mismatches in the SAME mate-tight sectors, one finite Newton support padding, zero/full/slack-subset grades, focal-upset budgets and passive stability.')
