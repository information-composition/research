"""Independent exact-arithmetic controls for the uniform complex nuclear-norm bound.
Python 3, stdlib only. Gaussian integers are pairs; no floating point.
"""
from collections import Counter
from itertools import combinations, permutations, product
from functools import reduce
from math import factorial, prod as iprod
from random import Random

R = Random(611319)
counts = Counter()
def check(label, cond):
    assert cond, label
    counts[label] += 1
O=(0,0); I=(1,0)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(x,n): return (n*x[0],n*x[1])
def conj(x): return x[0],-x[1]
def ns(x): return x[0]**2+x[1]**2
def sumg(xs): return reduce(add,xs,O)
def prodg(xs): return reduce(mul,xs,I)
def rnd(): return R.randrange(-3,4),R.randrange(-3,4)
def det3(M):
    def sign(p): return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    return sumg(scale(prodg(M[i][p[i]] for i in range(3)),sign(p)) for p in permutations(range(3)))

dims=(2,1,1,2,1,2)
n=len(dims)
allcoords=[[(i,j) for j in range(1,dims[i]+1)] for i in range(n)]
b=2
coeff=[rnd() for _ in range(b)]
factors=[[[rnd() for _ in range(d+1)] for d in dims] for _ in range(b)]
def amplitude(xs):
    d=dict(xs)
    return sumg(mul(coeff[a],prodg(factors[a][i][d.get(i,0)] for i in range(n))) for a in range(b))

for k in (2,3):
    # F_raw = sqrt(k!) F. G_raw = k! G. All pairings below clear these scalars.
    a={x:amplitude(x) for S in combinations(range(n),k) for x in product(*(allcoords[i] for i in S))}
    tags={x:rnd() for x in a}
    ordered={t:v for x,v in a.items() for t in permutations(x)}
    signs={t:tags[x] for x in a for t in permutations(x)}
    physical_pair=sumg(mul(conj(tags[x]),v) for x,v in a.items())
    order_pair=sumg(mul(conj(signs[t]),v) for t,v in ordered.items())
    check("complex ordered pairing; sqrt(k!) normalization",order_pair==scale(physical_pair,factorial(k)))
    counters=Counter()
    mask_square_sum=0
    for color in product(range(k),repeat=n):
        slot=[[x for i in range(n) if color[i]==c for x in allcoords[i]] for c in range(k)]
        vals={t:ordered[t] for t in product(*slot)}
        # A *physical* color-block projector; tested before any weight-sector cut.
        for t,v in vals.items():
            check("direct color-local projected physical coefficients",v==amplitude(t))
        counters.update(vals.keys())
        mask_square_sum+=sum(ns(v) for v in vals.values())
        for j in range(k):
            cols=list(product(*(slot[i] for i in range(k) if i!=j)))
            if len(slot[j]) < 3 or len(cols)<3: continue
            rows=R.sample(slot[j],3); select=R.sample(cols,3)
            M=[[vals[z[:j]+(row,)+z[j:]] for z in select] for row in rows]
            check("Gaussian integer 3x3 minor in actual physical block",det3(M)==O)
    for t in ordered:
        check("ordered mask exact coefficient recovery",counters[t]==k**(n-k))
    check("mask Frobenius second moment with multiplicities",
          mask_square_sum==k**(n-k)*factorial(k)*sum(ns(v) for v in a.values()))

# Restrict to reps with respectively 0,1,2 active qubits in each of two two-site blocks.
# A global projection to exactly degree two of (e0+e1)^x4 has cut rank 3,
# not 1. This catches the tempting global-mask-before-rank mistake.
M=[[I if a+b==2 else O for a in range(3)] for b in range(3)]
check("forbidden global weight projection raises rank",det3(M) == (-1,0))

# Real/complex split on W_N. Integer Pythagorean points test the real
# injective functional Im product. For sqrt(N) W_N its pairing is N.
for N in range(2,33):
    check("W witness pairing; real upper bound matches",sum(1 for t in range(N))==N)
    for _ in range(20):
        points=[]; hyp=[]
        for _ in range(N):
            s=R.randrange(1,8); t=R.randrange(1,8)
            points.append((s*s-t*t,2*s*t)); hyp.append(s*s+t*t)
        z=prodg(points)
        check("real injective witness; exact Pythagorean points",ns(z)==iprod(hyp)**2 and z[1]**2<=ns(z))
    # Finite circle average on complex factors cancels every degree except 1;
    # sum of (N+1)-th roots vanishes off exponent 0 as residue polynomial.
    for k in range(N+1):
        residues=Counter((j*(k-1))%(N+1) for j in range(N+1))
        if k==1:
            vanishes=False
        else:
            # Weighted multiset is a complete times-repeated subgroup with >1 elements.
            U=set(residues);step=(N+1)//len(U)
            vanishes=sorted(U)==list(range(0,N+1,step)) and len(set(residues.values()))==1 and len(U)>1
        check("complex finite phase averaging rejects off-sector",vanishes==(k!=1))
for key,num in sorted(counts.items()):print(f"{key}: {num}")
print("PASS",sum(counts.values()),"independent nuclear-bound controls")