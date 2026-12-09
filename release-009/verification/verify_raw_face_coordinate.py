"""Why g(d) belongs in the finite loss cone. No scientific dependencies."""
from fractions import Fraction as F
from itertools import product

def main():
    # Coordinate order a,b,c; a exact, b/c surplus. One shared helper label.
    xA=(1,2,1); v=(0,2,1)
    P=(xA,v); Q=(xA,(0,1,0))
    I=range(3); d=tuple(sum(x[i] for x in P)-sum(y[i] for y in Q) for i in I)
    axes=[tuple(int(j==i) for j in I) for i in I]
    g1=lambda z:min(z[1],2*z[2])
    g2=lambda z:min(2*z[1],2*z[2])
    gface=lambda z:min(z[0],z[1]+z[2])
    points=tuple(axes)+P+Q
    assert d==(0,1,1)
    assert all(g1(z)==g2(z) for z in points)
    assert (g1(d),g2(d))==(1,2)
    assert all(z>=0 for z in d)
    assert all(v[i]<=2*d[i] for i in I)
    # Every normalized order-preserving homogeneous g gives
    # gap + 2g(d) = -g(v)+2g(d)>=0, and g1 makes 2 the least possible L.
    def delta(g):return sum(g(y) for y in Q)-sum(g(x) for x in P)
    assert delta(g1)==delta(g2)==-2
    assert delta(gface)==0 and gface(d)==0
    assert delta(g1)+2*g1(d)==0 and delta(g1)+F(199,100)*g1(d)<0
    for r,t,u in product(range(1,8),repeat=3):
        for g in (lambda z:min(r*z[1],t*z[2]),lambda z:min(r*z[0],t*z[1]+u*z[2])):
            assert delta(g)+2*g(d)>=0
    # One may use L=2: add one raw private tag to each of b,c,
    # then normalize (the exact row a is not padded).
    J=((1,0,0),(F(1,2),F(1,2),0),(F(1,2),0,F(1,2)))
    assert all(sum(row)==1 for row in J)
    def T(x,z,y,w):
        if x==0:
            return int(y==0 and z==w)
        return J[1][w] if z==1 and y==1 else 0
    for x,z in product(range(2),I):
        assert sum(T(x,z,y,w) for y,w in product(range(2),I))<=1
    for i,y,w in product(I,range(2),I):
        received=sum(P[x][i]*J[i][z]*T(x,z,y,w) for x,z in product(range(2),I))
        assert received==Q[y][i]*J[i][w]
    print("PASS raw evaluation-coordinate necessity: identical values on physical points/axes, g1(d)=1 vs g2(d)=2; least dominance multiplier exactly L=2; explicit TNI product return.")
if __name__=="__main__":
    main()
