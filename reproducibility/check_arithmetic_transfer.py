#!/usr/bin/env python3
"""Finite exact-integer regression for the I.15 comparison, repetition and interval theorems.
This tests arithmetic examples and finite inequalities, not asymptotic proofs or Lean.
"""
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import json
from pathlib import Path


def comps(r,k):
    if r==1:
        yield (k,)
    else:
        for a in range(1,k-r+2):
            for v in comps(r-1,k-a): yield (a,)+v

def data(w):
    K=C=0
    survivor=True
    for j,a in enumerate(w,1):
        C=3*C+2**K
        K+=a
        survivor=survivor and 2**K<=3**j
    G=abs(3**len(w)-2**K)
    return K,C,G//gcd(G,C),survivor

def primitive(w):
    r=len(w)
    return not any(r%l==0 and w==w[:l]*(r//l) for l in range(1,r))

def orbit(n,r):
    w=[]; x=n; nondesc=True
    for _ in range(r):
        y=3*x+1
        a=(y & -y).bit_length()-1
        x=y>>a; w.append(a)
        nondesc=nondesc and x>=n
    return tuple(w),nondesc


def main():
    out=Counter(); survivors={}
    for r in range(1,13):
        sw={}
        for K in range(r,(3**r).bit_length()):
            counts=Counter(); nonprimitive=0
            for w in comps(r,K):
                k,C,D,s=data(w)
                assert k==K
                counts[D]+=1;out['unrestricted_words']+=1
                nonprimitive+=not primitive(w)
                if s:sw[w]=(K,C,D)
            G=3**r-2**K
            for D,N in counts.items():
                assert 3*N*(G//D)<=r*r*3**r
                assert N<=comb(K-1,r-1)
                out['elementary_denominator_buckets']+=1
            root_bound=sum(comb(K//m-1,r//m-1) for m in range(2,r+1) if r%m==0 and K%m==0)
            assert nonprimitive<=root_bound;out['periodic_root_count_sectors']+=1
        survivors[r]=sw
    for l in range(2,41):
        v=(1,)*(l-1)+(2,);K,C,D,s=data(v)
        assert s and primitive(v) and D==3**l-2**(l+1)
        for m in (2,3,5,10,20):
            w=v*m;K2,C2,D2,s2=data(w)
            assert s2 and K2==m*K and D2==D and not primitive(w)
            out['repetition_witnesses']+=1
    threshold=Fraction(0)
    for r in range(1,13):
        A=3**r;b=A.bit_length()
        threshold=max(threshold,Fraction(r*3**(r-1),2**b-A))
        sw=survivors[r]
        # Same exact threshold used in the theorem; check both small and large starting points.
        for n in range(1,20002,2):
            w,nd=orbit(n,r); surv=w in sw
            assert not surv or nd
            if n>threshold: assert nd==surv
            out['integer_guard_cases']+=1
        for L,M in ((0,37),(0,2048),(13,257),(100,601),(10003,1103),(int(threshold)+1,211)):
            direct=Counter();exact_nd=0
            for n in range(2*L+1,2*(L+M),2):
                w,nd=orbit(n,r)
                if w in sw:direct[w]+=1
                exact_nd+=nd
            W0=[Fraction(0)]*4; W1=[Fraction(0)]*4
            for w,(K,C,D) in sw.items():
                m=2**K;mod=2*m
                residue=((m-C)*pow(A,-1,mod))%mod
                assert residue%2==1
                c=(residue-1)//2
                count=(L+M-1-c)//m-(L-1-c)//m
                assert count==direct[w]
                assert abs(count*m-M)<=m
                out['cylinder_interval_checks']+=1
                for i,f in enumerate((1,D, Fraction(1,D), int(D%7==0))):
                    W0[i]+=Fraction(f,m); W1[i]+=Fraction(f*count,M)
            # Compare unweighted exact non-descent with the theoretical finite error.
            assert abs(Fraction(exact_nd,M)-W0[0]) <= Fraction(A,M)*W0[0]+Fraction(int(threshold)+1,M)
            for q0,q1 in zip(W0,W1):
                assert abs(q1-q0)<=Fraction(A,M)*q0
                out['weighted_interval_checks']+=1
            out['intervals']+=1
    result={'status':'PASS_EXACT_FINITE_REGRESSION','max_enumerated_horizon':12,'counts':dict(out),'scope':'Finite exact arithmetic checks only; no asymptotic or kernel certification.'}
    print(json.dumps(result,indent=2))
    Path(__file__).with_name('arithmetic_transfer_checks.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':main()
