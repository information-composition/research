"""Independent polynomial, CP, robust 2D LP and cluster-capacity checks."""
from itertools import combinations, product
from fractions import Fraction as Q
import sympy as S

def zero(h):
    assert S.expand(S.together(h).as_numer_denom()[0]) == 0
a,b,z = S.symbols("a b z", real=True)
i=S.I
h=S.Rational(1,100)
t=(1+a*b)/(1+a*a)
d=a*(1+b*b)/(b*(1+a*a))
C=2*(a-b)/(1+a*a)
sine=((1-a*a)*(1-b*b)+4*a*b)/((1+a*a)*(1+a*b))
V = S.Matrix([[2+t,-C/2],[-C/2,6-t-25*h]])
X=(1+z*b)/(1+z*z)
Y=(b-z)/(1+z*z)
w=X+i*Y
H=S.Matrix([[1+X,Y],[Y,1-X]])/2
tau=t-i*C/2
Z=S.Matrix([[1+t,-C/2],[-C/2,1-t]])/2
D=S.diag(1,1-5*h)
p1=h*z*(z-b)*(z-a)/(2*t*a)
p2=h*(z-b)*((5-C*a-sine)*z*z+(a*sine-C)*z+5)/(2*b)
p3=1+z*z
q=h*z*(z-b)*(z+a)/(2*a)
u1=(1+i*a)/(1-i*a)
u2=-(1+i*b)/(1-i*b)
def coord(T):
    return T[0,0]-T[1,1]+i*(T[1,0]+T[0,1])
K=2*h*H[1,1]*Z
L=D*H*D+h*H[1,1]*V
zero(t*p1+p3*K.trace()-q)
zero(t*p1*w/u1+p3*coord(K)-q*w)
zero(-((1-t)*p1/u1+p2/u2)*w+p3*coord(L)-(p1+p2+p3-q)*w)
zero((1-5*h)**2+h*V.trace()+2*h-1)
zero(t*t+C*C/4-(1+b*b)/(1+a*a))
R=i*(i-b)*(i+a)
sig=h*R/(2*t*a)
for P,Y0 in [(p1,u1),(p2,d*u2),(q,t),(p1+p2+p3-q,-(1-t+d))]:
    zero(P.subs(z,i)-sig*Y0)
print('Trace, full symmetric products, TP, preparation and four pole identities: PASS')
# Broad intervals in the proof are rational. Margin checks use monotone endpoints.
a0,a1=Q(33,100),Q(34,100)
b0,b1=Q(24,100),Q(26,100)
z0,z1=Q(375,1000),Q(376,1000)
eta=Q(1,2**20)
def atan(n,d):
    return sum(Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(n))
lo=16*atan(14,5)-4*atan(15,239)
hi=16*atan(15,5)-4*atan(14,239)
for d0,j in [(3,1718262),(4,1308273)]:
    assert j-Q(1,2)<2**24*atan(14,d0)/hi<=2**24*atan(15,d0)/lo<j+Q(1,2)
    assert 2*(hi/2+Q(1,96))/2**24<eta
    assert Q(j,2**24)*hi+Q(1,96*2**24)<lo/4
assert 1-a1*(a1-b0)/(1+a0*a0)>Q(24,25)
assert 1-a0*(a0-b1)/(1+a1*a1)<Q(49,50)
assert 2*(a1-b0)/(1+a0*a0)<Q(1,5)
assert 1<a0*(1+b0*b0)/(b1*(1+a1*a1))
assert a1*(1+b1*b1)/(b0*(1+a0*a0))<2
assert Q(24,25)*a0*3/b1>3
assert ((1-a1*a1)*(1-b1*b1)+4*a0*b0)/((1+a1*a1)*(1+a1*b1))>Q(4,5)
assert Q(4,5)*a0-Q(1,5)>0
assert (1+b1*b1)/(1+z0*z0)<Q(63,64)**2
assert 1+z1*z1+Q(1,100)*(z1*(z1-b0)*(z1-a0)/(2*Q(24,25)*a0)+(z1-b0)*(5*z1*z1+z1+5)/(2*b0))<Q(5,4)
assert Q(1,100)*z1*(z1-b0)*(z1+a1)/(2*a0)<Q(1,100)
# q is product of three factors below one, p1 similarly. p2 bracket and derivative <7.
assert Q(1,100)*3/(2*a0)<Q(1,20)
assert 5*z1*z1+z1+5<7 and 10*z1+1<7
assert 2*z1+Q(1,100)*(3/(2*Q(24,25)*a0)+14/(2*b0))<2
print('Angles, margins and response derivative: PASS')

# x=(B,A), inequalities -Re(w*(B+iA)) <= rhs, free variables
M=S.Matrix([[-1,-S.Rational(1,4)],
            [S.Rational(679,384),S.Rational(667,384)],
            [S.Rational(679,768),-S.Rational(719,2304)]])
R0=R.subs({a:S.Rational(1,3),b:S.Rational(1,4)})
w0=-2*S.conjugate(R0)*(i-S.Rational(3,8))**2
for row,W in enumerate([1-i/4,w0,w0/2-i*S.Rational(85,72)]):
    assert M[row,0]==-S.re(W) and M[row,1]==S.im(W)
rhs=S.Matrix([128,24,12])
opt=[]
for signs in product([-1,1],repeat=2):
    c=S.Matrix(signs)
    for J in combinations(range(3),2):
        inv=M[J,:].inv()
        x=inv*rhs[J,:]
        L=S.zeros(3,1)
        y=inv.T*c
        for j,k in enumerate(J): L[k]=y[j]
        if min(L)<0 or min(rhs-M*x)<0: continue
        assert (L.T*M)==c.T and c.dot(x)==rhs.dot(L)
        opt.append((c.dot(x),sum(L)))
        print(signs, "objective", c.dot(x),"primal",tuple(x),"dual",tuple(L))
        break
assert len(opt)==4
B=max(F/(1-G*32*eta) for F,G in opt)
assert max(G*32*eta for F,G in opt)<1
print("robust norm bound",B,"pole bound",6+2*B)
assert 6+2*B<1024
assert 1024*5376*128*(2**24)**2*48/eta<2**118
pairs=[]
for j in range(1,10):
    m=2**j
    # primal m continuing singletons, dual price Q(1,5) on each row
    for n in range(1,m+1):
        assert 5*(1+n//24)*Q(1,5)<=n
        if n>1: assert (3*n+3)*Q(1,5)<=n
        else: assert 5*(1+n//24)==5
    assert Q(1,5)*(5*m)==m
    assert Q(2,9)*(12*m+1)>m
    print("log2(1/eps)",118+2*j, "V1 dual",Q(2,9)*(12*m+1),"5m cluster minimum", m)
    pairs.append((118+2*j,j))
def slope(p):
    n=len(p)
    sx=sum(x for x,y in p)
    sy=sum(y for x,y in p)
    return Q(n*sum(x*y for x,y in p)-sx*sy, n*sum(x*x for x,y in p)-sx*sx)
assert slope(pairs)==Q(1,2)
print("slope",slope(pairs))
