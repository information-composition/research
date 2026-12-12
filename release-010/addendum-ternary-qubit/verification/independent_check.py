# Independent re-derivation of the Theorem 1 construction from its statement (does not reuse the other checkers)
import sympy as sp, numpy as np, itertools, random
t=sp.symbols('t',real=True); a=sp.Rational(1,2)
I2=sp.eye(2); S=[I2,sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.Matrix([[1,0],[0,-1]])]
D=1+t**2; c=t**4/D; h=t**3/D
def herm(v): return sum((v[j]*S[j] for j in range(4)),sp.zeros(2))/2
def coords(Z): return [sp.simplify((S[j]*Z).trace()) for j in range(4)]
K=lambda Z: -(sp.I/2)*(S[3]*Z-Z*S[3])
J1=lambda Z:(S[1]*Z+Z*S[1])/2
B1=lambda Z: Z+a*J1(Z)
def B0(Z):
    v=coords(Z); return herm([-(1+a**2)*v[2]/a,-2*v[2],-a*v[0]+v[1],0])
sigma=(I2+a*S[1])/2; R=lambda Z: sigma*Z.trace()
H=herm([D,a,a*t,0]).applyfunc(lambda e:e/D)
assert sp.simplify(H.trace()-1)==0
assert sp.simplify(H-t*K(H)-sigma)==sp.zeros(2), "stationary"
assert sp.simplify(B0(H)+t*B1(H)+c*K(H)-h*H)==sp.zeros(2), "pencil"
# independence of 7 functions
fs=[1,t,c,t**2,t*c,c**2,h]
polys=[sp.Poly(sp.cancel(f*D**2),t) for f in fs]
Mx=sp.Matrix([[p.coeff_monomial(t**d) for d in range(9)] for p in polys])
print("rank of 7 functions:",Mx.rank())
mu=sp.Rational(1,64); kap=sp.Rational(1,1024)
s=[mu,-mu,0]; e=[sp.Rational(1,6),sp.Rational(1,6),-sp.Rational(1,3)]
E=[[sp.Matrix(2,2,lambda i,j:1 if (i,j)==(r,q) else 0) for q in range(2)] for r in range(2)]
def choi(f):
    C=sp.zeros(4)
    for r in range(2):
        for q in range(2):
            C+=sp.kronecker_product(E[r][q],f(E[r][q]))
    return C
def Abx(b,x,dl):
    return lambda Z:(((1-dl**2)*Z+dl**2*R(Z)+dl*s[x]*K(Z))/2 + b*kap*dl**2*B0(Z) + b*kap*dl*(s[x]*B1(Z)+e[x]*K(Z)))
for dl in [sp.Rational(1,216),sp.Rational(1,5000)]:
    mins=[]
    for x in range(3):
        for b in (1,-1):
            C=np.array(choi(Abx(b,x,dl)).evalf(30).tolist(),dtype=complex)
            mins.append(np.linalg.eigvalsh(C).min()/float(dl**2))
        # TP
        tot=lambda Z: Abx(1,x,dl)(Z)+Abx(-1,x,dl)(Z)
        for r in range(2):
            for q in range(2): assert sp.simplify(tot(E[r][q]).trace()-E[r][q].trace())==0
    print("delta",dl,"min Choi eig / delta^2 over 6 branches:",min(mins))
    # product return + positivity at random rational t
    for tv in [sp.Rational(1,7),sp.Rational(5,9),sp.Rational(1,1),sp.Rational(1,1000)]:
        cv=c.subs(t,tv); p=[sp.Rational(1,3)+dl*(32*tv+cv),sp.Rational(1,3)+dl*(-32*tv+cv),sp.Rational(1,3)-2*dl*cv]
        assert all(pi>0 for pi in p) and sum(p)==1
        Ht=H.subs(t,tv)
        for b in (1,-1):
            out=sum((p[x]*Abx(b,x,dl)(Ht) for x in range(3)),sp.zeros(2))
            q=sp.Rational(1,2)+b*kap*dl**2*h.subs(t,tv)
            assert sp.simplify(out-q*Ht)==sp.zeros(2) and q>0
        assert min(np.linalg.eigvalsh(np.array(Ht.evalf().tolist(),dtype=complex)))>=0.25-1e-12
    print("product return exact, rows positive, H>=I/4 at sample t: OK")
# negative control: drop the t*B1 term -> pencil must fail
assert sp.simplify(B0(H)+c*K(H)-h*H)!=sp.zeros(2); print("negative control (no B1) fails as expected")
