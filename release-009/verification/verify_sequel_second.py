"""Independent exact stress for the finite support-nerve manuscript.
Uses sympy only in the CP/range fixture. No author checker or saved data imported.
Run: python -B verify_sequel_second.py. Finite checks are not the general proof.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from random import Random

import sympy as s

checks = Counter()
def ck(section, value):
    if not value:
        raise AssertionError(section)
    checks[section] += 1

def powerset(inds, nonempty=False):
    vs=tuple(inds)
    return (frozenset(a) for n in range(int(nonempty),len(vs)+1) for a in combinations(vs,n))

def support(v):
    return frozenset(i for i,x in enumerate(v) if x)

def zvec(v, inds):
    return tuple(x if i in inds else 0 for i,x in enumerate(v))

def mul(u,v):
    return tuple(x*y for x,y in zip(u,v))

def exact_nerve(states):
    faces=set()
    for face in powerset(range(len(states)),True):
        # For Hermitian H, ran(H) is the orthogonal complement of ker(H).
        constraints=[v.T for i in face for v in states[i].nullspace()]
        rank=s.Matrix.vstack(*constraints).rank() if constraints else 0
        if rank<states[0].rows:
            faces.add(face)
    return faces

def class_nerve(J):
    return {a for a in powerset(range(len(J)),True)
              if any(all(J[i][z] for i in a) for z in range(len(J[0])))}

def helly_raw_fixture():
    name="non-Helly raw quantum/classical"
    eye=s.eye(6); I=range(5)
    # Three independent nonorthogonal incidence rays. Pair intersections exist
    # for rows 0/1, 0/2, 1/2, but the three-way intersection is zero.
    ray=(eye[:,0],eye[:,0]+eye[:,1],eye[:,0]+eye[:,1]+eye[:,2])
    pairs=((0,1),(0,2),(1,2))
    B=[s.Matrix.hstack(*(ray[j] for j,pair in enumerate(pairs) if i in pair),eye[:,3+i])
       for i in range(3)]
    B.extend([s.Matrix.hstack(*ray)]*2)
    H=[]
    for i,b in enumerate(B):
        u=s.Matrix([[1,1+i,0],[0,1,1],[0,0,2]])
        h=b*(u*u.T)*b.T
        H.append(h/h.trace())
        ck(name,H[-1].rank()==3 and H[-1].is_positive_semidefinite)
    for i,j in pairs:
        ck(name,H[i]*H[j] != H[j]*H[i])
    faces=exact_nerve(H)
    maxfaces={f for f in faces if not any(f<g for g in faces)}
    ck(name,maxfaces=={frozenset((*p,3,4)) for p in pairs})
    ck(name,all(frozenset(pair) in faces for pair in pairs)
        and frozenset((0,1,2)) not in faces)
    ck(name,all(ray[i].dot(ray[j])>0 for i,j in pairs))

    # Physical sources x01,x02,x12,xM. xM active precisely in all three
    # surplus rows. It is not contained in any target mask. Row 3 is exact;
    # row 4 has raw input and output zero, but nontrivial support incidences.
    P=[[F(1+2*i+x,4+x+i) if i in p or i==3 else F(0)
        for x,p in enumerate(pairs)] + [F(int(i<3))] for i in I]
    # Outcome y_i for i<3 uses E_i=(1/2)|private_i><private_i|
    # and prepares exactly H_i. Rational CP Choi factors; no square roots.
    eff=[eye[:,3+i]*eye[:,3+i].T/2 for i in range(3)]
    alpha=[F((eff[i]*H[i]).trace()) for i in range(3)]
    Q=[P[i][:3]+[alpha[j] if i==j else F(0) for j in range(3)] for i in I]
    ck(name,(eye-sum(eff,s.zeros(6))).is_positive_definite)
    for i in I:
        for y in range(6):
            if y<3:
                out=P[i][y]*H[i]  # identity on x_y
            else:
                j=y-3
                out=P[i][3]*(eff[j]*H[i]).trace()*H[j]
            ck(name,out==s.Rational(Q[i][y])*H[i])
    d=tuple(sum(p)-sum(q) for p,q in zip(P,Q))
    ck(name,all(d[i]>0 for i in range(3)) and d[3]==d[4]==0)
    # No ordinary substochastic converter: no input active only where y_i can
    # occur, yet q_i(y_i)>0. Conventional returned trash on any common i/j
    # label likewise fails: common-input mass under i exceeds common targets
    # by exactly alpha_i, including the newly appended physical trash.
    for i in range(3):
        for x in range(4):
            ck(name,any(P[j][x] and j!=i for j in I))
        for j in range(3):
            if i==j: continue
            before=sum(P[i][x] for x in range(4) if P[i][x] and P[j][x])
            after=sum(Q[i][y] for y in range(6) if Q[i][y] and Q[j][y]) + d[i]
            ck(name,before-after==alpha[i]>0)

    # Helper alphabet: three pair tags + three private tags. All successful
    # outputs receive matching J_i, including at private label generation.
    J=[[F(1,4) if i in p else F(1,3) if i>=3 else F(0) for p in pairs]
        + [F(1,2) if i==j else F(0) for j in range(3)] for i in I]
    ck(name,all(sum(j)==1 for j in J) and class_nerve(J)==faces)
    def K(x,z,y,w):
        if x<3: return F(x==y and z==w)
        if z<3 or y!=z: return F(0)
        j=z-3
        return 2*alpha[j]*J[j][w]
    for x,z in product(range(4),range(6)):
        cap=sum(K(x,z,y,w) for y,w in product(range(6),repeat=2))
        ck(name,0<=cap<=1 and (x==3 or cap==1))
    for i,y,w in product(I,range(6),range(6)):
        out=sum(P[i][x]*J[i][z]*K(x,z,y,w) for x,z in product(range(4),range(6)))
        ck(name,out==Q[i][y]*J[i][w])
    # Check no-full mask inclusion/exclusion on this actual data. For the
    # non-covered xM, unrestricted loss can and does falsify the claimed
    # identity; a restricted loss required in the proof vanishes there.
    fam=[frozenset((*p,3)) for p in pairs]
    coef=Counter()
    for V in powerset(range(3),True):
        C=frozenset.intersection(*(fam[j] for j in V))
        coef[C]+=(-1)**(len(V)+1)
    physical=[tuple(row[x] for row in P) for x in range(4)]
    physical+=[tuple(row[y] for row in Q) for y in range(6)]
    rng=Random(457129)
    for test in range(24):
        # Nonnegative homogeneous concave piecewise-linear, zero on all
        # axes and on surplus subspace. First form has support inside E.
        forms=[(0,0,0,1+test%3,1)]+[tuple(0 if k==i else rng.randrange(1,10)
             for k in I) for i in I]
        def g(v): return min(sum(a*b for a,b in zip(ell,v)) for ell in forms)
        ck(name,g(d)==0)
        for v in physical:
            ck(name,g(v)==sum(c*g(zvec(v,f)) for f,c in coef.items()))
    u=physical[3]
    bad=lambda v:min(v[:3])
    ck(name,bad(u)!=sum(c*bad(zvec(u,f)) for f,c in coef.items()))
    return alpha,sorted(tuple(sorted(f)) for f in maxfaces)

def telescope():
    # A virtual four-row top comparator; rows 0,1 form a tight reversible
    # component, and loose row 2 can incur debt only along with row 3.
    # Actual raw physical extra inputs differ from the virtual repairs.
    name="proper-support telescope"
    Y=((1,2,3,5),(2,1,6,4))
    A=((1,2,2,3),(2,1,6,3))
    U=((0,0,F(1,3),F(4,3)),(0,0,F(2,3),F(2,3)),(0,0,0,1))
    actual=A+((0,0,1,0),(0,0,0,3))
    virtual=A+U
    y_of=(0,1,0,0,1)
    for j,q in enumerate(Y):
        ck(name,all(sum(v[i] for x,v in enumerate(virtual) if y_of[x]==j)==q[i]
                    for i in range(4)))
    n=[sum(q[i] for q in Y) for i in range(4)]
    norm=lambda p:tuple(F(v,n[i]) for i,v in enumerate(p))
    L,N=tuple(map(norm,virtual)),tuple(map(norm,Y))
    orig=tuple(map(norm,actual))
    profiles=[tuple(F(virtual[k][i],Y[j][i]) if y_of[k]==j else F(0)
             for j in range(2) for k in range(5)) for i in range(4)]
    ck(name,profiles[0]==profiles[1] and len(set(profiles))==3)
    # length-two catalyst, disjoint half-N and half-L blocks, and optional
    # sparse B factor. Check raw full interaction equality without assuming
    # h is concave, and get a nontrivial recorded inequality along the way.
    helper=[tuple(F(v,2) for v in col) for col in N+L]
    ck(name,all(sum(c[i] for c in helper)==1 for i in range(4)))
    masks=tuple(powerset(range(4)))
    rng=Random(784889)
    strict=0; signed=0
    for test in range(16):
        w=tuple(F(rng.randrange(1,9),rng.randrange(2,9)) for i in range(4))
        forms=[tuple(0 if i==k else rng.randrange(1,15) for i in range(4)) for k in range(4)]
        @lru_cache(None)
        def g(v):return min(sum(a*b for a,b in zip(z,v)) for z in forms)
        @lru_cache(None)
        def h(v):return sum((-1)**(4-len(m))*g(zvec(v,m)) for m in masks)
        def value(table,fun):return sum(fun(mul(mul(w,k),v)) for k in helper for v in table)
        gap_g=value(N,g)-value(L,g)
        terminal=sum(g(tuple(F(z,2) for z in mul(w,mul(c,d)))) for c,d in product(N,repeat=2))-sum(g(tuple(F(z,2) for z in mul(w,mul(c,d)))) for c,d in product(L,repeat=2))
        ck(name,gap_g==terminal and terminal>=0)
        strict+=terminal>0
        ck(name,value(N,h)-value(orig,h)==value(N,h)-value(L,h))
        for c in list(orig)+list(L)+list(N):
            for k in helper:
                v=mul(w,mul(k,c))
                if len(support(v))<4:ck(name,h(v)==0)
        signed+=value(N,h)-value(L,h)!=0
    ck(name,strict>0 and signed>0)

def exposed_metrics():
    """A partially exposed mate with a valid, strictly non-underfilled transfer.
    Replacing the tested identity by global positivity or using ordinary
    projections in place of the inverse-state metric breaks this fixture.
    """
    name="proper exposed transfer only"
    B=s.eye(4)
    B[:2,2:]=s.Matrix([[2,1],[-1,2]])
    H=B*B.T
    E=s.eye(4)[:,:2]; S=E*E.T; G=S*B.inv()
    ck(name,G*H*G.T==S and G*G==G and G!=G.T and G*E==E)
    A=s.diag(1,s.Rational(1,2),s.Rational(1,3),s.Rational(1,4))
    A[1,2]=s.Rational(1,4)
    ck(name,(s.eye(4)-A*A.T).is_positive_semidefinite)
    K=B*A*B.inv()/8; q=s.Rational(1,64); eye=s.eye(4)
    ck(name,(eye-K.T*K).is_positive_definite)
    C=H*q-K*H*K.T
    ck(name,C.is_positive_semidefinite and C.trace()>0)
    # A positive trace-prepare outside contribution exactly completes mate;
    # E*E^T is the range short (H is unnormalized here, harmless scaling).
    k=E.T*K*E; d=q*s.eye(2)-k*k.T
    Gin=E.T*G
    ck(name,d==Gin*K*(H-S)*K.T*Gin.T + Gin*C*Gin.T and d.rank()==1)
    P=s.diag(1,0)
    ck(name,P*d==s.zeros(2) and P*Gin*K==P*k*Gin)
    ck(name,P*(E.T*K-k*E.T)!=s.zeros(2,4)) # ordinary Euclidean projection fails
    # Different faithful transfers from two independent sources. Raw
    # equality holds after mate exposure although neither matrix is an
    # actual globally PSD-underfilled canonical donor.
    L=s.Matrix([[1,2],[0,1]]); k1=L*k*L.inv()
    v=s.Matrix([1,-2]);P1=v*v.T/(v.T*v)[0]
    d1=L*d*L.T
    ck(name,(s.eye(2)-k1.T*k1).is_positive_definite and P1*d1==s.zeros(2))
    ck(name,L*k==k1*L and P1*L==P1*L*P)
    for M in [s.Matrix([[3,1],[1,2]]),s.Matrix([[2,-1],[-1,4]])]:
        R=q*M-k*M*k.T
        ck(name,M.is_positive_definite and not R.is_positive_semidefinite)
        ck(name,P*R*P==s.zeros(2) and R!=s.zeros(2))
        M1=L*M*L.T
        ck(name,P1*(q*M1-k1*M1*k1.T)*P1==s.zeros(2))
        ck(name,(q*M1-k1*M1*k1.T).det()<0)
    # Even a legal physical TNI K is not typically TNI after unrestricted
    # oblique similarity; a selected factorization/isometry is essential.
    wrong=s.Matrix([[1,100],[0,1]])*k*s.Matrix([[1,-100],[0,1]])
    ck(name,not (s.eye(2)-wrong.T*wrong).is_positive_semidefinite)

def grade_router():
    """Independent scalar CP fixture for switched exact rows and real slack.
    Two preexisting possibly unequal raw flag-grade laws, one reconstructed
    predecessor law, and all collisions of old/passive grades. Weights are
    rational; the secondary comparator below is actually multiplied through.
    """
    name="selected-grade routing and real budget"
    gs=(0,2); bs=(-1,2); rows=range(5); uh=range(-18,19)
    # Internal flag transition matrices are substochastic. m is an exact
    # positive eigenrow for either kind, h2,h3 deliberately are not.
    m=(F(1,3),F(2,3))
    hs=(m,m,(F(1,4),F(3,4)),(F(1,5),F(4,5)),(F(2,7),F(5,7)))
    wg=lambda i,g: (F(i+2,2*i+7) if g==0 else F(i+5,2*i+7))
    # The exact-predecessor secondary has different external masses on the
    # two grades; its label alphabet is shared, not its numerical row laws.
    wr=lambda i,g: (F(5+i,13+i) if g==0 else F(8,13+i)) if i in (2,3) else wg(i,g)
    sb=lambda i,b: F(3+i,8+i) if b==-1 else F(5,8+i)
    sw=lambda i,z: F(i+1,2*i+5) if z==0 else F(i+4,2*i+5)
    def prob(i,u):return F(3+(u+3*i)%7,5+i)
    def kap(u):return F(1) if -4<=u<=4 else F(1,3)
    def mat(u):
        return ((F(1),F(0)),(F(0),F(1))) if kap(u)==1 else ((F(1,3),F(0)),(F(1,3),F(1,6)))
    def ratio(i,u):
        k=kap(u)
        if i==0 or (i in (1,2,3) and u<=4):return k
        if i==4 and u<=-7:return k
        return k+[F(0),F(1,8),F(1,6),F(11,10),F(1,9)][i]
    def out(u,v):return tuple(sum(a*b for a,b in zip(row,v)) for row in mat(u))
    def old(i,u):
        p=prob(i,u);q=p*ratio(i,u); H=hs[i]; AH=out(u,H)
        debts=tuple(q*z-p*y for z,y in zip(H,AH))
        c=p*(1-sum(AH))
        ck(name,min(debts)>=0 and c>=0 and sum(debts)-c==q-p)
        return debts,c
    mismatches=0
    for u in uh:
        for i in rows:old(i,u)
        for i in (2,3):
            Dj,_=old(1,u); Di,_=old(i,u)
            for j in range(2):
                if not Dj[j]:
                    ck(name,ratio(i,u)*m[j]==out(u,m)[j])
            mismatches+=int(sum(Dj)==0 and sum(Di)>0)
    ck(name,mismatches>0)
    # New main labels W(g,z) unrelated to internal old flags: equal grade
    # masses alone; R1 uses M_i(g) in each true active old slice.
    agg=lambda i,u:sum(old(i,u)[0]); cap=lambda i,u:old(i,u)[1]
    saw=set(); missed=0
    for T in range(-22,26):
        tuples=[(u,g,gr,b) for u,g,gr,b in product(uh,gs,gs,bs) if u+g+gr+b==T]
        if not tuples:continue
        def total(i,f):return sum(wg(i,g)*wr(i,gr)*sb(i,b)*f(i,u) for u,g,gr,b in tuples)
        eta=[total(i,agg) for i in rows]; c=[total(i,cap) for i in rows]
        ck(name,(all(x==0 for x in c) or min(c)>0) and eta[0]==0)
        if eta[1]==0:
            saw.add("extra exact")
            for u,g,gr,b in tuples:
                ck(name,ratio(1,u)==kap(u))
                for z,l in product((0,1),repeat=2):
                    # For actual fixed passive W(g,z), active R1(gr,b,l),
                    # compare quantum target vectors to transported masses
                    # componentwise without assuming anything about W labels.
                    for i in rows:
                        scale=wg(i,g)*sw(i,z)*wr(i,gr)*sb(i,b)
                        pin=prob(i,u);q=pin*ratio(i,u)
                        actual=scale*pin*out(u,m)[l]; want=scale*q*m[l]
                        ck(name,actual<=want)
                        if i in (0,1,2,3) or not eta[i]:
                            ck(name,actual==want)
                    if not c[1]:
                        ck(name,sum(mat(u)[k][l] for k in (0,1))==1)
        else:
            if any(not agg(1,u) for u,g,gr,b in tuples):missed+=1
        if not any(c):saw.add("all real TP")
        if all(eta[i]>0 for i in range(1,5)) and min(c)>0:
            e0=[eta[i]-c[i] for i in rows]
            if max(e0)>0>min(e0):saw.add("mixed raw signs")
            # Account for removed real portions R and virtual portions ell.
            # Pay focal source on 2->1 and 3->1; all true augmentation
            # appears on the SOURCE only, never subtracted from real capacity.
            l=[F(0)]+[v/7 for v in eta[1:]]
            budget=[v-z for v,z in zip(eta,l)]
            small=min(budget[1:])/17
            foc=[(0,budget[1]-2*small,0,0,0),(0,small,budget[2],0,0),
                 (0,small,0,budget[3],0),(0,0,0,0,budget[4])]
            for i in rows:
                rest=eta[i]-c[i]-l[i]
                ck(name,sum(mask[i] for mask in foc)-rest==c[i])
            for mask in foc:
                ck(name,(not mask[2] and not mask[3]) or mask[1]>0)
    ck(name,saw=={"extra exact","all real TP","mixed raw signs"} and missed>0)
    return mismatches,missed

if __name__=="__main__":
    alpha,faces=helly_raw_fixture()
    telescope()
    exposed_metrics()
    print("mate-exact/positive-donor cases, mixed old-slice traps",grade_router())
    print("success weights",alpha,"exact maximal quantum and classical faces",faces)
    print("PASS",dict(checks),"(not a proof by enumeration)")
