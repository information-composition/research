"""Exact finite checks for the antisymmetric rank-test consequence.
The uniform modulus is proved analytically in the paper; this is not a
finite-sample estimate of that modulus.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod, comb
from random import Random

checks = Counter()
rng = Random(81208)
def ck(label, flag):
    assert flag, label
    checks[label] += 1

def elementary(lam, k):
    return sum((prod(z) for z in combinations(lam,k)),Q(0))

def cycle_type(p):
    remaining=set(range(len(p))); lengths=[]
    while remaining:
        start=min(remaining); j=start; size=0
        while True:
            remaining.remove(j); size+=1; j=p[j]
            if j==start:break
        lengths.append(size)
    return tuple(sorted(lengths))

def antisym_trace_terms(k):
    cycles=Counter(cycle_type(p) for p in permutations(range(k)))
    return [(ct,count*(-1)**(k-len(ct))) for ct,count in cycles.items()]

def antisym_trace(lam, k, terms):
    tr={s:sum((x**s for x in lam),Q(0)) for s in range(1,k+1)}
    return sum((count*prod(tr[s] for s in ct) for ct,count in terms),Q(0))/factorial(k)

for r in range(1,6):
    k=r+1; terms=antisym_trace_terms(k)
    for d in range(1,10):
        for _ in range(12):
            counts=[rng.randrange(0,10) for j in range(d)]
            if not any(counts):counts[0]=1
            lam=sorted([Q(j,sum(counts)) for j in counts],reverse=True)
            beta=sum(lam[r:],Q(0))
            p=elementary(lam,k)
            ck("signed permutation trace equals exterior probability",p==antisym_trace(lam,k,terms))
            ck("distinct-eigenlabel lower bound",p*factorial(k)>=beta**r)
            ck("perfect completeness exactly at rank r", (p==0)==(beta==0))
            ck("probability range",0<=p<=1)
    for _ in range(30):
        betas=[Q(rng.randrange(0,30),30) for j in range(8)]
        ck("fair-average Jensen lower bound",sum(b**r for b in betas)/len(betas)>=(sum(betas)/len(betas))**r)

# Tensor product of maximally entangled pairs on two disjoint pairs of sites.
# Every cut has a uniform Schmidt spectrum of length 2^#crossed pairs.
for n in (2,4,6,8,10):
    for r in range(1,6):
        vals=[];tails=[]
        for bits in product((0,1),repeat=n):
            count=sum(bits[j]!=bits[j+1] for j in range(0,n,2))
            rank=2**count;lam=[Q(1,rank)]*rank
            beta=max(Q(0),1-Q(r,rank))
            p=Q(comb(rank,r+1),rank**(r+1))
            ck("paired-state cut rejection",p*factorial(r+1)>=beta**r)
            vals.append(p); tails.append(beta)
        ck("paired-state exact fair-average inequality",
           sum(vals)/len(vals)>=(sum(tails)/len(tails))**r/factorial(r+1))

for label,count in sorted(checks.items()):
    print(label,count)
print("PASS",sum(checks.values()),"exact tester checks")
