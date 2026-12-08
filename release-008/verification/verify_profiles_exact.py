"""Independent exact probes for atomic/diffuse and hard-core lifting.

All finite identities are checked over Gaussian rationals or SymPy's exact
algebraic numbers. These are tests of normalization/rank identities only;
the uniform subsequence and density argument is the analytic proof.
"""
from itertools import product
from collections import Counter, defaultdict
from math import factorial, prod
import sympy as s
from sympy.polys.domains import QQ, QQ_I

checks=Counter()
I=s.I
R=s.Rational


def ck(label, yes):
    if not yes:
        raise AssertionError(label)
    checks[label] += 1


def eq(a,b):
    return s.expand(a-b)==0 or s.simplify(a-b)==0


def norm2(v):
    return sum((s.expand(x*s.conjugate(x)) for x in v),s.Integer(0))


def ggram():
    # Complex singular left/right Gram matrices with repeated columns.
    L=s.Matrix([[1,1,0,1+I],[0,0,2-I,1],[1,1,1,2+I]])
    Rt=s.Matrix([[1,0,1,1+I],[0,1,0,2-I]])
    C=s.diag(2+I,-3,1-I,R(1,7))
    GL,GR=L.H*L,Rt.H*Rt
    M=L*C*Rt.T
    A=M*M.H
    B=C*GR.T*C.H*GL
    ck("intended singular Gram",GL.rank()<GL.rows)
    ck("intended singular Gram",GR.rank()<GR.rows)
    for k in range(1,5):
        ck("complex Gram realization singular spectrum moments",
           eq(s.trace(A**k),s.trace(B**k)))
    # Nonzero rank from squared singular values (not naive rank of B if non-Hermitian).
    ev1=[x for x in A.charpoly().all_coeffs()]
    ev2=[x for x in B.charpoly().all_coeffs()]
    t=s.symbols('t')
    ck("same nonzero squared singular values",
       eq(s.Poly.from_list(ev1,t).as_expr()*t**(B.rows-A.rows),
          s.Poly.from_list(ev2,t).as_expr()))


def diffuse_moments():
    # Several heterogeneous local modes repeated m^2 times, collectively O(1)
    # but with a genuinely complex Gram and new linear-combination direction.
    p=[[(1+I,0),(2-I,)],[(2,I),(1+2*I,)],[(0,1-I),(-1+I,)]]
    # p[label][pattern] in its own local dimension.
    for m in (2,4,8,16):
        nn=m*m
        old=[[tuple(a/m for a in map(s.sympify,x)) for x in label] for label in p]
        ws=old+[[tuple(x+(1-I)*y for x,y in zip(old[0][j],old[2][j]))
                 for j in range(2)]]
        for ia,a in enumerate(ws):
            for ib,b in enumerate(ws):
                z=[s.expand(sum(s.conjugate(x)*y for x,y in zip(aa,bb)))
                   for aa,bb in zip(a,b)]
                full=nn*sum(z)
                left=(nn//2)*sum(z)
                ck("realized split Gram exactly half",eq(left,full/2))
                if ia<3 and ib<3:
                    expected=sum(sum(s.conjugate(x)*y for x,y in zip(aa,bb))
                                 for aa,bb in zip(p[ia],p[ib]))
                    ck("complex collective Gram invariant",eq(full,expected))
                # Sum of square errors for log(1+z) is O(m^-2); exact.
                ss=nn*norm2(z)
                expected2=norm2([m*m*x for x in z])
                ck("diffuse square-error scaling",eq(ss*m*m,expected2))
        # Cross-class qubit ray overlap between (1,w) and (v,1).
        a=(1+I)/s.Integer(m)
        b=(2-I)/s.Integer(m)
        overlap2= s.simplify(norm2([b+s.conjugate(a)])/
                              ((1+norm2([a]))*(1+norm2([b]))))
        ck("cross-class normalized deficit positive",0<=overlap2<1)
        # Every half still has m^2/2 such local deficits.
        if m>=8:
            ck("cross-class half collective separation",nn*(1-overlap2)/2>=nn/4)

    # Exact complex Bernoulli variance, not a floating-point random cut.
    z=[R(1,100),R(1,200)*I,-R(1,300)+R(1,400)*I,R(3,250)]
    av=sum(z)/2
    err=sum(norm2([sum(x for x,keep in zip(z,mask) if keep)-av])
            for mask in product((False,True),repeat=len(z)))/2**len(z)
    ck("complex fair-split variance",eq(err,norm2(z)/4))


# Finite-mode polynomial coordinates in the Bargmann realization.
d=2
x=s.symbols('x0:2')
l=s.symbols('l0:2')
r=s.symbols('r0:2')
t=s.symbols('t0:2')
sq2=s.sqrt(2)

def alpha_fact(a):
    return prod(factorial(j) for j in a)


def mon(a, vars):
    return prod(z**k for z,k in zip(vars,a))


def poly_norm2(f,vars):
    P=s.Poly(s.expand(f),*vars)
    return sum(alpha_fact(a)*norm2([c]) for a,c in P.terms())


def split(f):
    return s.expand(f.subs(dict(zip(x,[(a+b)/sq2 for a,b in zip(l,r)])),simultaneous=True))


def gamma(f,variables,projection):
    vals=projection.T*s.Matrix(variables)
    return s.expand(f.subs(dict(zip(variables,vals)),simultaneous=True))


def fock_checks():
    g=2+3*I*x[0]+x[1]**2+(2-I)*x[0]*x[1]+R(1,3)*x[0]**3
    ck("Delta Fock isometry",eq(poly_norm2(g,x),poly_norm2(split(g),l+r)))
    u=s.Matrix([R(3,5),R(4,5)])
    P=u*u.T
    lhs=split(gamma(g,x,P))
    rhs=gamma(gamma(split(g),l,P),r,P)
    ck("Gamma and Delta commute exactly",eq(lhs,rhs))
    # Finite translate dimension equals split polynomial matrix rank.
    for g in (g,1+x[0],x[0]**2+x[0]*x[1],s.Integer(3)):
        P=s.Poly(g,*x)
        deg=P.total_degree()
        mons=[a for a in product(range(deg+1),repeat=d) if sum(a)<=deg]
        deriv=[]
        for a in mons:
            z=g
            for j,k in enumerate(a):
                z=s.diff(z,x[j],k)
            D=s.Poly(z,*x)
            deriv.append([D.coeff_monomial(mon(b,x)) for b in mons])
        C=s.Poly(split(g),*(l+r))
        M=s.Matrix([[C.coeff_monomial(mon(a,l)*mon(b,r)) for b in mons]
                    for a in mons])
        ck("translation/derivative rank agrees with Fock split",
           M.rank()==s.Matrix(deriv).rank())

    # Simultaneous finite-dimensional radical jet coefficients.
    for L in (1,2,3):
        mons=[a for a in product(range(L+1),repeat=2) if sum(a)<=L]
        nodes=mons  # integer simplex lattice, exact unisolvent evaluation matrix
        E=s.Matrix([[prod(z**k for z,k in zip(node,a)) for node in nodes]
                    for a in mons])
        ck("jet evaluation nodes unisolvent",E.det()!=0)
        q=s.symbols('q',nonzero=True)
        desired=[(j+1)*(1+I*(-1)**j) for j in range(len(mons))]
        W=E.inv()*s.Matrix([a_fact*v*q**(-sum(a)) for a,v,a_fact in
                            zip(mons,desired,map(alpha_fact,mons))])
        for a,v in zip(mons,desired):
            coeff=sum(W[j]*prod((q*z)**k for z,k in zip(node,a))
                      for j,node in enumerate(nodes))/alpha_fact(a)
            ck("exact simultaneous desired jet",eq(coeff,v))
        for a in product(range(L+3),repeat=2):
            if L<sum(a)<=L+2:
                coeff=s.expand(sum(W[j]*prod((q*z)**k for z,k in zip(node,a))
                                   for j,node in enumerate(nodes))/alpha_fact(a))
                ck("higher jet powers vanish",s.limit(coeff,q,0)==0)


# Hard-core lift: two true class backgrounds, two named qubits, one unused
# named physical site, and three diffuse sites (one qutrit).
dims=(2,2,2,2,3,2)
named=(0,2)
unused=(1,)
diffuse=(3,4,5)
N=len(dims)
allcoords=list(product(*(range(v) for v in dims)))
# Each named coefficient is a two-variable Fock polynomial; deliberately
# not product in the named tensor nor globally homogeneous in excitation.
FC=[
    {(0,0):1+x[0]+I*x[1],(1,1):1+x[0],(0,1):x[1]**2},
    {(0,1):1+x[1],(1,0):x[0]*x[1]+x[0]**3},
]
V=[]
for c in range(2):
    maps={}
    for j in diffuse:
        B=s.zeros(dims[j],d)
        for i in range(dims[j]):
            if i!=c:  # class-vacuum is basis vector c
                B[i,0]=R(1+j+i+c,41)+I*R(j-i,59)
                B[i,1]=R(2+i,43)-I*R(1+j+c,47)
        maps[j]=B
    V.append(maps)
    ck("full lift one-particle contraction",
       sum(norm2(maps[j]) for j in diffuse)<1)

def lift_polymat(c,sites,alpha,coords,scale=s.Integer(1)):
    # In the exponential E_t, polynomial coordinate z^alpha is the alpha
    # derivative at zero. The physical product analogue is the factorial
    # times the matching coefficient of the local product polynomial.
    f=s.Integer(1)
    for i,j in zip(sites,coords):
        if j==c:
            continue
        f*=scale*sum(V[c][i][j,k]*t[k] for k in range(d))
    return s.expand(s.Poly(s.expand(f),*t).coeff_monomial(mon(alpha,t))
                    *alpha_fact(alpha))

def full_lift(c):
    out={}
    for a in allcoords:
        if a[unused[0]]!=c:
            out[a]=s.Integer(0)
            continue
        f=FC[c].get(tuple(a[i] for i in named),s.Integer(0))
        out[a]=sum(coeff*lift_polymat(c,diffuse,alpha,tuple(a[i] for i in diffuse))
                   for alpha,coeff in s.Poly(f,*x).terms())
        out[a]=s.expand(out[a])
    return out

def split_rank(c,left_named):
    C={}
    for b,f in FC[c].items():
        P=s.Poly(split(f),*(l+r))
        for a,coeff in P.terms():
            key=(tuple(b[j] for j in range(len(named)) if j in left_named)+a[:d],
                 tuple(b[j] for j in range(len(named)) if j not in left_named)+a[d:])
            C[key]=s.expand(C.get(key,0)+coeff)
    rows,cols=sorted({u for u,_ in C}),sorted({v for _,v in C})
    return s.Matrix([[C.get((u,v),0) for v in cols] for u in rows]).rank()

def hard_core():
    full=[full_lift(c) for c in range(2)]
    for c,T in enumerate(full):
        ck("physical full-lift contraction",
           norm2(T.values())<=sum(poly_norm2(f,x) for f in FC[c].values()))
        # All cuts including empty/full sides. The local half maps use
        # sqrt(2) times the restricted mode map, canceling the split scaling.
        for mask in product((False,True),repeat=len(diffuse)):
            L=tuple(i for i,k in zip(diffuse,mask) if k)
            Rr=tuple(i for i,k in zip(diffuse,mask) if not k)
            for ac,pf in FC[c].items():
                spl=s.Poly(split(pf),*(l+r))
                for coords in product(*(range(dims[j]) for j in diffuse)):
                    z=sum(coeff*lift_polymat(c,L,a[:d],
                           tuple(coords[diffuse.index(i)] for i in L),sq2)
                         *lift_polymat(c,Rr,a[d:],
                           tuple(coords[diffuse.index(i)] for i in Rr),sq2)
                         for a,coeff in spl.terms())
                    fullz=sum(coeff*lift_polymat(c,diffuse,a,coords)
                              for a,coeff in s.Poly(pf,*x).terms())
                    ck("hard-core lift factors through Delta on every diffuse cut",eq(z,fullz))

    budgets={}
    for named_mask in product((False,True),repeat=len(named)):
        idx=tuple(j for j,b in enumerate(named_mask) if b)
        budgets[named_mask]=sum(split_rank(c,idx) for c in range(2))
    # Sum of physical class lifts has simultaneous rank bound by the
    # block-diagonal limit rank sum at that named allocation.
    T={a:s.expand(full[0][a]+full[1][a]) for a in allcoords}
    for mask in product((False,True),repeat=N):
        L=tuple(j for j,m in enumerate(mask) if m)
        Rr=tuple(j for j,m in enumerate(mask) if not m)
        entries={(tuple(a[j] for j in L),tuple(a[j] for j in Rr)):v
                 for a,v in T.items()}
        rows,cols=sorted({u for u,_ in entries}),sorted({v for _,v in entries})
        M=s.Matrix([[entries[(u,v)] for v in cols] for u in rows])
        ck("simultaneous rank bound of summed tagged physical lifts",
           M.rank()<=budgets[tuple(mask[j] for j in named)])
    print("named-allocation block rank sums:",budgets)

if __name__=="__main__":
    ggram()
    diffuse_moments()
    fock_checks()
    hard_core()
    for k,v in sorted(checks.items()):
        print(f"{k}: {v}")
    print("PASS:",sum(checks.values()),"exact independent assertions")

