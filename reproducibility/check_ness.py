#!/usr/bin/env python3
"""Exact rational tests of finite NESS and path identities. Logarithms only for entropy bound checks."""
from fractions import Fraction as F
from itertools import product
from math import log
import json

def words(r):
    out=[()]
    for j in range(1,r+1):
        out=[w+(a,) for w in out for a in range(1,j*2+1) if 2**(sum(w)+a)<=3**j]
    return out

def gibbs(r):
    w=words(r); b=[F(1,2**sum(x)) for x in w]; z=sum(b)
    return dict(zip(w,[x/z for x in b]))
mu2,mu3=gibbs(2),gibbs(3)
assert list(mu2.values())==[F(2,3),F(1,3)]
assert list(mu3.values())==[F(1,2),F(1,4),F(1,4)]
assert {w:sum(q for v,q in mu3.items() if v[:2]==w) for w in mu2}=={(1,1):F(3,4),(1,2):F(1,4)}

def kernel(mu,cp,cm):
    n=len(mu); assert n==3
    flux=[[F(0) for _ in mu] for _ in mu]
    for i in range(n):
        flux[i][(i+1)%n]=cp; flux[(i+1)%n][i]=cm
    delta=min(mu)/(2*(cp+cm))
    M=[[delta*flux[i][j]/mu[i] if i!=j else 1-delta*(cp+cm)/mu[i] for j in range(n)] for i in range(n)]
    assert all(sum(row)==1 for row in M)
    assert [sum(mu[i]*M[i][j] for i in range(n)) for j in range(n)]==mu
    adj=[[mu[j]*M[j][i]/mu[i] for j in range(n)] for i in range(n)]
    assert all(sum(row)==1 for row in adj)
    for i in range(n):assert mu[i]*M[i][(i+1)%n]-mu[(i+1)%n]*M[(i+1)%n][i]==delta*(cp-cm)
    return M,adj

def pathlaw(mu,M,path):
    p=mu[path[0]]
    for j,k in enumerate(M): p*=k[path[j]][path[j+1]]
    return p
laws=[list(mu3.values()),[F(1,3),F(1,2),F(1,6)],[F(1,5),F(2,5),F(2,5)]]
protocols=paths=coarse=0
for cp,cm in product([F(1,5),F(1,2),F(1)],repeat=2):
    M,adj=zip(*(kernel(mu,cp,cm) for mu in laws[1:])); n=len(M)
    Yexp=HKexp=0
    for path in product(range(3),repeat=n+1):
        pf=pathlaw(laws[0],M,path); pa=pathlaw(laws[0],adj,path); pr=pathlaw(laws[-1],list(reversed(adj)),path[::-1]); ps=pathlaw(laws[-1],list(reversed(M)),path[::-1])
        eY=F(1)
        for j in range(n):eY*=laws[j+1][path[j]]/laws[j][path[j]]
        assert pf*eY==pr
        assert pf/ps==pf/pr*pf/pa  # housekeeping split, exponentiated
        Yexp+=pf*eY; HKexp+=pa; paths+=1
    assert Yexp==HKexp==1; protocols+=1
    for mu,k in zip(laws[1:],M):
        Fxy=[[mu[i]*k[i][j] for j in range(3)] for i in range(3)]
        sigma=sum(float(Fxy[i][j])*log(float(Fxy[i][j]/Fxy[j][i])) for i in range(3) for j in range(3))
        for proj in [(0,0,1),(0,1,0),(0,1,1),(0,1,2)]:
            N=max(proj)+1; FF=[[sum(Fxy[i][j] for i in range(3) for j in range(3) if proj[i]==r and proj[j]==s) for s in range(N)] for r in range(N)]
            assert [sum(row) for row in FF]==[sum(row[j] for row in FF) for j in range(N)]
            bar=sum(float(FF[i][j])*log(float(FF[i][j]/FF[j][i])) for i in range(N) for j in range(N))
            assert -1e-12<=bar<=sigma+1e-12; coarse+=1
print(json.dumps({'status':'PASS','prefix_marginal_counterexample':'exact rational','protocols':protocols,'paths':paths,'coarse_projections':coarse,'arithmetic':'rational; log entropy inequalities floating-point'},indent=2))
