"""Two independent real speeds, exact projections, angular words and fitted minima."""
from fractions import Fraction as Q
from itertools import combinations
from sympy import Matrix, zeros, Rational, symbols, I, conjugate, together, expand, ceiling
# Constants, all exact
D=2**32
c=Q(1,2**320)
vmax=Q(1,2**62)
u0=Q(1,2**64)
assert Q(1,1)/(1-u0**2/2)+Q(1,D)<2
r=Q(1,2)
e,C,t,Y,s,k,a,b = symbols('e C t Y s k a b',real=True)
f=a+I*b
g=e*I/8
x=r/(1+I*t)
xc=conjugate(x)
x0=r*Y/(Y+I)
V=r*(x+xc)/2
K=f/(4*e*s*(Y+I))
A=C+t/(4*e*s*(1-Y*t))-g*((x-r)/f-(xc-r)/conjugate(f))
U=x/2-g*V+C*f*(x-x0)+K*(r-x)+g*(r*x+x*x0-r*x0)+f/conjugate(f)*g*(V-r*x-xc*x0+r*x0)
def zero(z):
    assert expand(together(z).as_numer_denom()[0])==0
zero(U-(Rational(1,2)+g*(x-xc))*x-f*A*(x-x0))
zero((x-r)/(1+I*t)+I*t*x/(1+I*t))
zero((x-x0)/(1-Y*t)-I*x/(Y+I))
zero(((t-I)*A).cancel().subs(t,I)-I*r*g/f)
zero((x/2-g*V+(r-x)/2+g*r*x-g*(V-r*x))-r*(Rational(1,2)+g*(x-xc)))
print('full product, residue and small-speed identities: PASS')
# Uniform elementary bounds, y=u/v in (0,1]
assert 3*vmax< Q(1,10**9)
assert 512*vmax*3<Q(1,32)
# derivative comparison with 1/4
assert Q(2,8)*(2*vmax/2+3*vmax/2)+3*vmax<Q(1,8)
assert (1-vmax**2)/(8*(1+vmax**2)**2)>Q(1,16)
assert (1+3*vmax)/(1-3*vmax)<Q(101,100)
assert Q(1,2)*(1-3*vmax)/(1+3*vmax)>Q(49,100)
assert Q(49,100)*(2/(1+vmax**2)-vmax**2)>Q(1,2)
assert (Q(101,100)*2)<3
# Ratio comparisons at w=3/2 and 16, divided by u/v
assert (Q(3,2)+2*vmax)/(3-2*vmax)<Q(3,4)*Q(99,101)
assert (Q(16,5)-2*vmax)/(Q(16,15)+2*vmax)>Q(4,3)*Q(101,99)
print('elementary physical and tilt bounds: PASS')
def lp_max(A,b,cost,show=False):
    M=Matrix(A)
    r=Matrix(b)
    d=Matrix(cost)
    for J in combinations(range(M.rows),M.cols):
        m=M[J,:]
        if m.det()==0:
            continue
        v=m.inv()
        x=v*r[J,:]
        y=zeros(M.rows,1)
        w=v.T*d
        for i,j in enumerate(J): y[j]=w[i]
        if min(r-M*x)<0 or min(y)<0: continue
        assert y.T*M==d.T and y.dot(r)==d.dot(x)
        if show:
            print('primal',tuple(x),'dual',tuple(y),'objective',d.dot(x))
        return d.dot(x),x
    raise ArithmeticError
# Variables (z,H+,H-,Y) divided by T
def projection(V,show=False):
    R=[2**12*V,2**9*c,2**9*c,2**9*c*V]
    A=[[-14*z for z in R],[-2*z for z in R],[Q(1,8),-1,Q(1,16),-V]]
    A[0][1]+=1
    A[1][3]+=1
    A[1][2]-=6
    A += [[-int(i==j) for j in range(4)] for i in range(4)]
    f,_=lp_max(A,[14*512,2*512,8192,0,0,0,0],[1]*4,show)
    return f
F=projection(vmax,True)
print("projection ceiling",ceiling(F))
assert F<2**24
# radius and tilt inequalities
assert 2**13 * 2**24*vmax + 1024 + 6*2**24<2**28
assert 2**28*4<=2**31 and 2**26*8*4<=2**32
assert Q(1,2**18)*9*2**14<1
assert Q(9*2**14,D)+4*D*2**84*c<1
assert 4*D*2**52*c<Q(1,2)
# prices for all classes reduced to one dual halfspace for each branch
def price():
    v,_=lp_max([[6],[12],[12],[-1]],[1,2,128,0],[1])
    assert v==Q(1,6)
    return v
for chi,r0,rho in [(Q(0),2,Q(1,2)),(Q(1,8),1,Q(5,8)),(Q(1,4),1,Q(3,4)),
                    (Q(1,8),1,Q(1,2)),(Q(1,8),1,Q(3,4))]:
    table=[]
    for j in range(192,289,16):
        assert (rho*j).denominator==(chi*j).denominator==1
        m=2**j
        u=Q(1,2**int(rho*j))
        R=r0*2**int(chi*j)
        assert R*u<=u0 and u>=Q(1,m)
        lam=min(Q(1),1/(m*(R*u)**2))
        eps=c*u*lam/m
        assert eps.numerator==1
        b=eps.denominator.bit_length()-1
        assert eps==Q(1,2**b) and c*u**2/m**2<=c*lam/m
        assert m==6*m*price() and ceiling(projection(2*R*u))<2**24
        table.append((b,j))
    t=len(table)
    sx=sum(x for x,y in table)
    sy=sum(y for x,y in table)
    slope=Q(t*sum(x*y for x,y in table)-sx*sy,t*sum(x*x for x,y in table)-sx*sx)
    print('r0,chi,rho',r0,chi,rho,'(x,j)',table,'slope',slope)
    assert slope==1/max(1+rho,2-rho+2*chi)
# Minimize x >= 1+rho, 2-rho+2chi, rho>=chi, rho<=1, chi>=0.
v,x=lp_max([[1,0,-1],[-1,2,-1],[-1,1,0],[1,0,0],[0,-1,0]],
           [-1,-2,0,1,0],[0,0,-1],True)
assert v==-Rational(3,2) and tuple(x)==(Rational(1,2),0,Rational(3,2))
print('best schedule slope',-1/v)
