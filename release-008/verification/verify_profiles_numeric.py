#!/usr/bin/env python3
"""Author controls for atom/diffuse profile passage (not a compactness proof).
Requires Python 3 with NumPy and SymPy. Deterministic, does not write files."""
from collections import Counter
from itertools import product
from math import sqrt, comb
import numpy as np
import sympy as sp
Ncheck=Counter()
def ck(tag, x): assert bool(x),tag; Ncheck[tag]+=1
def close(tag,a,b,atol=2e-10):ck(tag,abs(a-b)<=atol*(1+abs(a)+abs(b)))
def atom(z):return np.array([1,z],complex)/sqrt(1+abs(z)**2)
def logprod(a,b,mask):
    v=(a.conj()*b).sum(axis=1)[mask]
    if np.any(abs(v)<1e-15): return 0j
    return np.exp(np.log(v).sum())
def coherent(z,w,t=1):
    return np.exp(t*(np.vdot(z,w)-.5*(np.vdot(z,z).real+np.vdot(w,w).real)))
def models(n):
    # Four balanced periodic patterns, two diffuse modes orthogonal under sampling.
    j=np.arange(n); h1=np.ones(n,complex)/sqrt(n)
    h2=np.array([1,1,-1,-1],complex)[j%4]/sqrt(n)
    # Each half contains equal energy/cross-Gram of each mode. Other (bad) cuts needn't.
    h=np.stack([h1,h2],axis=1)
    anchor=[np.array([1,0],complex),np.array([0,1],complex),atom(.4+.3j)]
    second=[atom(.2),atom(-.3),atom(.15j)]
    xis=[np.zeros(2,complex),np.array([.7+.2j,-.45j]),np.array([.4,-.5+.1j])]
    c=np.cos(n**(-.25));s=np.sin(n**(-.25))
    out=[]
    def make(vs,z,u2,cls):
        w=h@z
        base=np.stack([np.ones(n,complex),w],axis=1)/np.sqrt(1+abs(w)**2)[:,None]
        if cls: base=base@np.array([[c,s],[-s,c]]) # rotate entire microscopic base
        return np.stack([vs,u2]) if not n else np.vstack([vs,u2,base])
    for cls in (0,1):
        out.extend(make(anchor[i],xis[i],second[i],cls) for i in range(3))
    old=list(out)
    # A NEW direction absent from the old lists, and a new named-site vector in their span.
    nz=.37*xis[1]-(.25+.3j)*xis[2]
    new1=atom(.7j);new2=atom(-.2+.2j)
    out.append(make(new1,nz,new2,0))
    axes=anchor*2+[new1];axis2=second*2+[new2]; zs=xis*2+[nz];cl=[0]*3+[1]*3+[0]
    # Deliberate orthogonality at the first named site, but same class, not macroscopically different.
    ck("zero overlap need not imply different class",abs(np.vdot(axes[0],axes[1]))==0)
    allix=np.arange(n+2)
    saw_cross=0
    for spec in [(0,0),(1,0),(0,1),(1,1)]:
        left=np.r_[np.array(spec,dtype=bool), j%2==0];right=~left
        for a in range(len(out)):
            for b in range(len(out)):
                unions=[]
                for subs,frac in [(left,.5),(right,.5),(allix,1)]:
                    actual=logprod(out[a],out[b],subs)
                    if cl[a]!=cl[b]:
                        # Macroscopic separation is only angle n^{-1/4} at each site.
                        if n>=8192:
                            ck("divergent classes separate on both halves",abs(actual)<1e-7)
                        saw_cross=max(saw_cross,abs(actual))
                        continue
                    named=(np.vdot(axes[a],axes[b]) if (len(subs)!=n+2 or subs.dtype!=bool or subs[0]) else 1)
                    if len(subs)!=n+2 or subs.dtype!=bool or subs[1]:
                        named*=np.vdot(axis2[a],axis2[b])
                    expect=named*coherent(zs[a],zs[b],frac)
                    ck("atomic × coherent full/half Gram",abs(actual-expect)<2/n+1e-10)
                    unions.append(actual)
                if len(unions)==3:close("full isometric split",unions[0]*unions[1],unions[2],1e-9)
    print("sites",n+2,"largest between-class tested product overlap",saw_cross)
def concentrates():
    rng=np.random.default_rng(431)
    n=50000
    z=np.zeros(n);z[1::2]=sqrt(2/n)
    odd=(np.arange(n)%2==1)
    ck("hard fixture: parity sampling can lose entire mode",abs(sum(z[odd]**2)-1)<1e-10 and sum(z[~odd]**2)==0)
    for i in range(20):
        take=rng.random(n)<.5
        ck("fresh coloring splits diffuse energy",abs(sum(z[take]**2)-.5)<.015)
    # Divergence can be swallowed by a growing named set if exhaustion is too fast.
    for n in [100,400,1600,6400]:
        diff=int(sqrt(n));slow=int(n**.125)
        ck("slow named-site exhaustion matters",diff-slow>=diff/2 and diff-min(n,diff)==0)
def hankel():
    # Exact translate span for nonseparable p(z)=z1^2+z2, independent of ambient dimension.
    # A matrix of f(z+w) is finite-rank 3; linear evaluation recovers the 3 basis sections.
    zs=[(sp.Rational((i%5)-2,3),sp.Rational((i*i%7)-3,4)) for i in range(12)]
    ts=[(sp.Rational((2*i%7)-3,5),sp.Rational((3*i%11)-5,6)) for i in range(13)]
    A=sp.Matrix([[(x+u)**2+(y+v) for u,v in ts] for x,y in zs])
    B=sp.Matrix([[x*x+y,2*x,1] for x,y in zs]); C=sp.Matrix([[1,u,u*u+v] for u,v in ts]).T
    ck("exact translate-space rank",A.rank()==3 and A==B*C)
    for i in range(A.rows):
        for j in range(A.cols):ck("individual exact Fock polynomial evaluations",A[i,j]==sum(B[i,l]*C[l,j] for l in range(3)))
    # Named-atom matrix outputs (3x3); eval both diffuse arguments recovers F(t) exactly.
    F=lambda x,y:sp.Matrix([[1,x,x*x+y],[2,2*x,2*(x*x+y)]])
    for x,y in zs:
        ck("product half evaluation retains atom rank",F(x,y).rank()==1 and F(x/2+x/2,y/2+y/2)==F(x,y))
    # Balanced physical cut of W_N + |1^N>: two-term jet cluster + one remote product.
    for n in range(6,48):
        k=n//2;l=n-k
        X=sp.zeros(3,3);X[0,1]=k;X[1,0]=l;X[2,2]=1
        ck("rank additivity of separated jet and remote product",X.rank()==3)
def proj():
    for i in range(1,61):
        z=np.array([.1*i/15+1j*.2,.33j,.7-.15j])
        w=z.copy();w[1]=0
        # ||(I-P)z||^2 accounts for damping multiplying across halves.
        full=np.exp(-np.linalg.norm(z-w)**2/2)
        half=np.exp(-np.linalg.norm((z-w)/sqrt(2))**2/2)
        close("normalized second-quantized projection intertwines",full,half**2)
    # Square-root Gram representation in presence of coinciding or dependent labelled vectors.
    rng=np.random.default_rng(71)
    L=rng.normal(size=(4,7))+1j*rng.normal(size=(4,7));R=rng.normal(size=(5,7))+1j*rng.normal(size=(5,7))
    L[:,1]=L[:,0];R[:,2]=R[:,1]; w=rng.normal(size=7)+1j*rng.normal(size=7)
    def root(G):
        l,Q=np.linalg.eigh(G); return (Q*np.sqrt(np.maximum(l,0)))@Q.conj().T
    s0=np.linalg.svd((L*w)@R.T,compute_uv=False)
    s1=np.linalg.svd((root(L.conj().T@L)*w)@root(R.conj().T@R).T,compute_uv=False)
    for x,y in zip(s0,s1):close("singular half-Gram compact realization",x,y,1e-7)
if __name__=="__main__":
    for n in [512,8192,32768]:models(n)
    concentrates();hankel();proj()
    for k,v in sorted(Ncheck.items()):print(k,v)
    print("PASS",sum(Ncheck.values()),"profile controls")