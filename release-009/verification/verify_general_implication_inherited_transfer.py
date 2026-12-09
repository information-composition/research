"""Inherited exposed transfer through surjective metric congruences and free ordered outside words."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
import sympy as S
R=S.Rational;I=S.eye;Z=S.zeros;M=S.Matrix;n=0
def ck(x):
    global n
    assert bool(x);n+=1
def eq(A,B):
    ck(A.shape==B.shape)
    for v in A-B:ck(v==0)
def e(i,d):return I(d)[:,i]
def state(A):return A/A.trace()
def norm(a):return [R(x)/sum(a) for x in a]
def kr(*a):return S.kronecker_product(*a)
def cols(A,inds):return A[:,list(inds)]
rows=range(4);a,b,c,s=0,1,2,3
# pair U=6, true common W has 3 hidden basis states (marker index 0).
W=M.hstack(e(0,6),e(2,6),e(4,6));V=M.hstack(e(1,6),e(3,6),e(5,6));Pi=W*W.T;Pr=V*V.T
Wt=W[:,:2];Wl=W[:,2:3]
aa=S.diag(1,2,1,3,1,2)
bb=S.diag(M([[1,-R(3,4)],[-R(3,4),1]]),I(2),S.diag(1,2))
HH=[state(aa),state(bb),state(S.diag(2,3,2,5,2,4)),state(Pi)]
C=[state((W.T*HH[i].inv()*W).inv()) if i<3 else W.T*HH[i]*W for i in rows]
G=[(W.T*HH[i].inv()*W).inv()*W.T*HH[i].inv() for i in (0,1,2)]
ck(HH[0]*HH[1]!=HH[1]*HH[0] and G[0]!=G[1]);ck([h.rank() for h in HH]==[6,6,6,3])
# raw pair ratio s/c of physical swap slots equals old hidden sector odds (4/3,2/3).
E=[R(4,3),R(2,3)];r=R(1,4);tiny=R(1,200)
# x=0,1 are true sector swap; x=2 is tied H hard gadget; x=3,4 lower.
p=[[R(1,100),R(1,80),1,2,R(3,2)],
   [R(1,70),R(1,60),1,1,R(1,8)],
   [R(1,80),R(1,90),1,R(3,2),2],
   [R(2,3),R(1,3),1,1,1]]
# y=0,1 swap targets; y=2 hard H; y=3 coherent interference; y=4 lower reset.
q=[[1,1,r,4,20],[1,1,r,R(3,8),20],
   [2,2,r,5,25],
   [R(2,3),R(1,3),r,R(1,3)*R(3,2),R(9,4)]]
# hard H maps both top h0->h0/h1 and lower h2 identity; lower D marker
# projection plus w0/w2 from another x. Nonzero unmarked xB z1->selected yH z1.
hard={(2,2):[(r,S.diag(1,1,0,0,0,0)),(r,e(2,6)*e(0,6).T),(r,S.diag(0,0,0,0,1,1))],
      (3,2):[(tiny,e(3,6)*e(3,6).T)],
      (3,3):[(R(1,2),e(2,6)*(e(0,6)+e(1,6)).T)],
      (4,3):[(R(1,2),e(0,6)*e(0,6).T),(R(1,2),e(4,6)*e(4,6).T)]}
rest={x:I(6)-sum((w*K.T*K for y in (2,3) for w,K in hard.get((x,y),[])),Z(6)) for x in (2,3,4)}
for E0 in rest.values():ck(E0.is_positive_semidefinite)
sectors=[S.diag(1,1,1,1,0,0),S.diag(0,0,0,0,1,1)]
prepared=[state(Wt*Wt.T),state(Wl*Wl.T)]
def op(A,x,y):
    if x<2 and y<2:return (sectors[y]*A).trace()*prepared[x]
    if x>=2 and y==4:return (rest[x]*A).trace()*HH[s]
    return sum((w*K*A*K.T for w,K in hard.get((x,y),[])),Z(6))
for x in range(5):
    for i,j in product(range(6),repeat=2):
        J=e(i,6)*e(j,6).T
        ck(sum(op(J,x,y).trace() for y in range(5))==J.trace())
D=[[q[i][y]*HH[i]-sum((p[i][x]*op(HH[i],x,y) for x in range(5)),Z(6)) for y in range(5)] for i in rows]
for y in range(5):
    eq(D[s][y],Z(6));ck(D[c][y].is_positive_semidefinite)
    ck(all(D[i][y].is_positive_semidefinite for i in (a,b,c)))
    ck(D[a][y].rank()==D[b][y].rank()==D[c][y].rank()==M.hstack(D[a][y],D[b][y],D[c][y]).rank()==(1 if y==2 else 6))
# A genuinely unmatched canonical short deficiency at tied H top, and
# a transferred b state overfills lower coherent D. No metric retraction.
CS=[(W.T*HH[i].inv()*W).inv() if i<2 else W.T*HH[i]*W for i in rows]
Mb=G[a]*HH[b]*G[a].T
def kw(B,x,y):return W.T*op(W*B*W.T,x,y)*W
Ds=[[q[i][y]*CS[i]-sum((p[i][x]*kw(CS[i],x,y) for x in range(5)),Z(3)) for y in range(5)] for i in rows]
for i,y in product(rows,range(5)):ck(Ds[i][y].is_positive_semidefinite)
eq(Ds[a][2],Z(3));ck(Ds[b][2][1,1]>0);eq(Ds[c][2],Z(3));eq(q[b][2]*Mb,sum((p[b][x]*kw(Mb,x,2) for x in range(5)),Z(3)))
bad=q[b][3]*Mb-sum((p[b][x]*kw(Mb,x,3) for x in range(5)),Z(3));ck(bad[1,1]<0)

# Expand actual pair memory by one legitimate loose scalar sector. Old
# hard yH has D_a=0 on original W, new D_a>0 ONLY on added real ray.
W7=M.hstack(M.vstack(W,Z(1,3)),I(7)[:,6]);P7=W7*W7.T
H7=[S.diag(HH[i]/2,R(1,2)) for i in (a,b)]
def extop(A,x,y):
    return S.diag(op(A[:6,:6],x,y),A[6,6] if y==4 else R(0))
for x in range(5):
    for h,k in product(range(7),repeat=2):
        A0=I(7)[:,h]*I(7)[:,k].T
        ck(sum(extop(A0,x,y).trace() for y in range(5))==A0.trace())
D7=[[q[i][y]*H7[i]-sum((p[i][x]*extop(H7[i],x,y) for x in range(5)),Z(7)) for y in range(5)] for i in (a,b)]
for y in range(5):
    ck(all(D7[i][y].is_positive_semidefinite for i in (a,b)))
    ck(D7[a][y].rank()==D7[b][y].rank()==M.hstack(D7[a][y],D7[b][y]).rank())
    eps=R(1,10000);A0=[D7[a][y]-eps*D7[b][y],D7[b][y]-eps*D7[a][y]]
    ck(all(h.is_positive_semidefinite for h in A0))
    for i in (a,b):eq(sum((H0*(1 if i==j else eps)/(1-eps**2) for j,H0 in enumerate(A0)),Z(7)),D7[i][y])
C7=[(W7.T*H7[i].inv()*W7).inv() for i in (a,b)]
G7=[C7[i]*W7.T*H7[i].inv() for i in (a,b)]
Tr=G7[a]*H7[b]*G7[a].T
def kw7(A,x,y):return W7.T*extop(W7*A*W7.T,x,y)*W7
Da=q[a][2]*C7[a]-sum((p[a][x]*kw7(C7[a],x,2) for x in range(5)),Z(4))
Db=q[b][2]*C7[b]-sum((p[b][x]*kw7(C7[b],x,2) for x in range(5)),Z(4))
ck(Da.rank()==1 and Db.rank()>1);eq(Da[:3,:3],Z(3))
# Exact transfer on original exposed old 3D W, despite canonical b gap.
Qold=I(4)[:,:3];dt=q[b][2]*Tr-sum((p[b][x]*kw7(Tr,x,2) for x in range(5)),Z(4))
eq(Qold.T*dt*Qold,Z(3));ck(Db[1,1]>0)
# Nonorthogonal surjective output congruence. Its compact debt's kernel
# pulls back to original exposure, not to a guessed coordinate subspace.
Lin=M.hstack(I(3),Z(3,1));vv=M([R(1,2),R(1,3),R(1,7)]);Lout=M.hstack(I(3),vv)
ck(Lout.rank()==3 and Lout*Lout.T!=I(3))
Pex=I(3)-vv*vv.T/(vv.T*vv)[0]
eq(Pex*Pex,Pex);eq(Pex*Lout*Da*Lout.T,Z(3))
ck(Pex*Lout*Db*Lout.T*Pex!=Z(3))
eq(Da*Lout.T*Pex,Z(4,3))
# Unique-source factorization holds for EVERY actual selected hard
# branch, with original extra input ray annihilated. True K' TNI.
Knew=[]
for x in range(5):
    bs=[]
    for ww,K in hard.get((x,2),[]):
        K4=W7.T*S.diag(K,R(0))*W7
        K3=Lout*K4*Lin.T
        eq(Lout*K4,K3*Lin)
        bs.append((ww,K3))
    cap=sum((w0*K.T*K for w0,K in bs),Z(3));ck((I(3)-cap).is_positive_semidefinite)
    Knew.append(bs)
Cn_in=[Lin*C0*Lin.T for C0 in C7];Cn_out=[Lout*C0*Lout.T for C0 in C7]
for i in (a,b):
    din=q[i][2]*Cn_out[i]-sum((p[i][x]*ww*K*Cn_in[i]*K.T for x in range(5) for ww,K in Knew[x]),Z(3))
    eq(din,Lout*(Da if i==a else Db)*Lout.T)
Mn_in=Lin*Tr*Lin.T;Mn_out=Lout*Tr*Lout.T
ck(Mn_in.is_positive_definite and Mn_out.is_positive_definite)
eq(Pex*(q[b][2]*Mn_out-sum((p[b][x]*ww*K*Mn_in*K.T for x in range(5) for ww,K in Knew[x]),Z(3)))*Pex,Z(3))
# Arbitrary active-denominator outside annihilation on complete relative
# word span, not just maximizing v: explicit noncommuting 3-relatives.
T=[S.diag(M([[2,1,0],[1,3,0],[0,0,2]]),2),
   S.diag(M([[2,0,0],[0,3,1],[0,1,3]]),3),
   S.diag(M([[2,1,0],[1,4,1],[0,1,4]]),4)]
ck(all(A0.is_positive_definite for A0 in T));ck(T[0]*T[1]!=T[1]*T[0])
v=I(4)[:,0];good=I(4)[:,3].T;bad=I(4)[:,2].T
ck((bad*v)[0]==0 and (bad*T[0]*v)[0]==0 and (bad*T[1]*T[0]*v)[0]!=0)
Arel={():v}
for k in range(1,5):
    for w in product(range(3),repeat=k):
        Arel[w]=T[w[0]]*Arel[w[1:]]
Wr=M.hstack(*(Arel[w] for w in Arel if len(w)<=3));ck(Wr.rank()==3)
for A0 in T:ck(M.hstack(Wr,A0*Wr).rank()==3 and (A0*Wr).rank()==3)
for j in range(3):
    for w in Arel:
        ck((good*T[j]*Arel[w])[0]==0 and (good*Arel[w])[0]==0)
    ck(good*Wr==Z(1,Wr.cols))
# Formal free-creation word extraction: coefficient of a fixed degree
# monomial split by all ordered words using auxiliary top word layer.
eps=R(1,4)
def aux(w):
    z={():R(1)}
    for j in reversed(w):
        nn=defaultdict(lambda:R(0))
        for s,c0 in z.items():
            nn[s]+=c0
            if len(s)<4:nn[(j,)+s]+=eps*c0
            if s and s[0]==j:nn[s[1:]]+=eps*c0
        z=dict(nn)
    return z
for deg in range(1,5):
    words=list(product(range(3),repeat=deg))
    for w in words:
        zz=aux(w);top={s:c for s,c in zz.items() if len(s)==deg and c}
        ck(top=={w:eps**deg})
    # Same commutative monomial includes multiple ordered words. Its
    # projected auxiliary coordinates recover every operator order.
    for aa0 in {tuple(w.count(j) for j in range(3)) for w in words}:
        family=[w for w in words if tuple(w.count(j) for j in range(3))==aa0]
        for w0 in family:
            recovered=sum((aux(w).get(w0,R(0))*Arel[w] for w in family),Z(4,1))
            eq(recovered,eps**deg*Arel[w0])
            for j in range(3):ck((good*T[j]*recovered)[0]==0)
print(f'PASS {n} exact assertions; actual 7D enlarged pair, original rank-one partially exposed canonical mate and unmatched debt, surjective nonorthogonal metric output congruence with true branch factorization/TNI and inherited exact transfer on noncoordinate exposure; noncommuting 3-relative ordered free-word annihilation to full invariant span.')
