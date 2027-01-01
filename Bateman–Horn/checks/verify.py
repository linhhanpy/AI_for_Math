"""Finite checks for the composite-weight paper. Python 3.10+, standard library."""
from math import gcd,prod,log,exp,isqrt,fsum
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked.")

@lru_cache(None)
def fac(m):
    assert m>0
    cnt={}
    d=2
    while d*d<=m:
        while m%d==0:
            cnt[d]=cnt.get(d,0)+1
            m//=d
        d+=1
    if m>1:
        cnt[m]=cnt.get(m,0)+1
    return cnt

def divisors(m):
    ds=[]
    for i in range(1,isqrt(m)+1):
        if m%i: continue
        ds.append(i)
        if m!=i*i: ds.append(m//i)
    return ds

def U(m):
    ds=divisors(m)
    return 2*fsum(log(d)*log(m//d) for d in ds)/(len(ds)*log(m))

def weight(m):
    u=U(m)
    return u*exp(-u)

def cofactor(m):
    return m//max(fac(m))

def prime(m):
    return m>1 and cofactor(m)==1

def close(a,b,tol=1.e-11):
    assert abs(a-b)<tol*(1+abs(a)+abs(b)), (a,b)

for m in range(2,20002):
    u=log(cofactor(m));v=log(m)
    x=U(m)
    variance=fsum((log(d)-v/2)**2 for d in divisors(m))/len(divisors(m))
    close(variance,fsum(a*(a+2)*log(p)**2 for p,a in fac(m).items())/12)
    close(x,(v*v-4*variance)/(2*v))
    assert (weight(m)==0)==prime(m)
    assert u/3-1.e-12 <= x <= u+1.e-12 and u-x<=2*u*u/v+1.e-12
print("20,000 integers passed the divisor variance, support and inequality checks.")

# Check Chinese remainder products for joint valuations, including shared roots.
# Functions are tuples of coefficients in increasing order.
def ev(f,t):
    return sum(a*t**j for j,a in enumerate(f))
def val(m,p):
    assert m>0
    c=0
    while m%p==0:
        m//=p;c+=1
    return c
def aff(f,a,b):
    from math import comb
    return tuple(sum(f[j]*comb(j,i)*a**i*b**(j-i) for j in range(i,len(f))) for i in range(len(f)))
def lift(f,q):
    return tuple(x*q**(len(f)-1-i) for i,x in enumerate(f))

samples=[((1,0,1),),((0,1),(2,1)),((1,0,1),(3,2)),((0,1),(2,1),(6,1))]
tests=0
for fs in samples:
    for ks in product(range(1,9),repeat=len(fs)):
        K=prod(ks)
        if K>48:continue
        rad=prod(fac(K))
        B=K*rad
        expected=Q(1)
        for p in fac(K):
            exps=[val(k,p) for k in ks];nlocal=p**(max(exps)+1)
            def exact(t):
                return all(ev(f,t)%p**a==0 and ev(f,t)%p**(a+1)!=0 for f,a in zip(fs,exps))
            expected*=Q(sum(exact(t) for t in range(nlocal)),nlocal)
        allowed=[a for a in range(B) if all(ev(f,a)%k==0 and gcd(ev(f,a)//k,rad)==1 for f,k in zip(fs,ks))]
        assert expected==Q(len(allowed),B)
        for a in allowed[:2]:
            gs=[]
            for f,k in zip(fs,ks):
                h=aff(f,B,a)
                assert all(t%k==0 for t in h)
                gs.append(tuple(t//k for t in h))
            for p in (2,3,5,7,11,13,17):
                def roots(polys):
                    return sum(prod(ev(f,x) for f in polys)%p==0 for x in range(p))
                assert roots(gs)==(0 if K%p==0 else roots(fs))
            n=B*101+a
            assert all(cofactor(ev(f,n))==k for f,k in zip(fs,ks))==all(prime(ev(g,101)) for g in gs)
        tests+=1
print("Joint valuation and quotient tests:",tests)

# Absolute count for the p-adic branch, use min(v_p,precision) to handle zero values.
def clipped(m,p,B):
    j=0
    while j<B and m%p==0:
        j+=1;m//=p
    return j
def measure(fs,q,levels):
    B=q**max(levels)
    return Counter(tuple(clipped(ev(f,t),q,m) for f,m in zip(fs,levels)) for t in range(B))
for fs in samples:
    ds=[len(f)-1 for f in fs]
    for q in (3,5,7):
        gs=[lift(f,q) for f in fs]
        levels=[d+3 for d in ds]
        mass=Counter({k:q*v for k,v in measure(gs,q,levels).items()})
        for c in range(1,q):
            mass.subtract(measure([aff(g,q,c) for g in gs],q,levels))
        rhs=Counter({tuple(v+d for v,d in zip(k,ds)):c*q**max(ds)
                     for k,c in measure(fs,q,[3]*len(ds)).items()})
        assert mass==rhs
        X=13
        w=lambda n: prod(weight(ev(g,n)) for g in gs)
        all_sum=fsum(w(n) for n in range(q*X+1,2*q*X+1))
        without=fsum(w(q*n+c) for c in range(1,q) for n in range(X,2*X))
        keep=fsum(prod(weight(q**d*ev(f,n)) for f,d in zip(fs,ds)) for n in range(X+1,2*X+1))
        close(all_sum-without,keep)
print("12 local valuation identities and 12 exact interval decompositions passed.")

# Interpolation, both exact arithmetic with formal ordinates and numeric log q.
for fs in samples:
    ds=[len(f)-1 for f in fs]
    r=len(fs)
    ks_set=list(product(range(1,6),repeat=r))
    for exact in (False,True):
        ts=[Q(i*i) if exact else log(i) for i in (3,5,7,11)[:r+1]]
        def P(t):
            return sum(prod(d*t+(Q(k-1) if exact else log(k)) for d,k in zip(ds,ks))/prod(ks) for ks in ks_set)
        a=sum(P(t)/prod(t-z for z in ts if t!=z) for t in ts)
        answer=prod(ds)*sum(Q(1,prod(ks)) for ks in ks_set)
        if exact: assert a==answer
        else: close(a,float(answer),1.e-9)
print("Leading coefficient recovery for four degree patterns passed.")

for N in (2,3,5,7,11,17):
    B=2*N*N+1; X=N**9
    observed=set()
    for i,j,k in product(range(N),repeat=3):
        h=i-k+B*(j-k)+B**2*(i*i-k*k)+B**3*(j*j-k*k)
        assert (h==0)==(i==j==k)
        if h:
            assert h not in observed
            observed.add(h)
    assert len(observed)==N**3-N
    if 2*max(map(abs,observed))<X:
        assert len({h%X for h in observed})==N**3-N
print("Injectivity of signed frequencies passed for N=2,3,5,7,11,17.")

# Check the local expression of the special prediction, without assuming asymptotics.
for p in (3,5,7,13,17,29,41,73,89,101):
    rho=1+(1 if p%4==1 else -1)
    def I(s):
        return 1-rho/p+rho*(1-1/p)/(p**(1+s)-1)
    close(I(1),1-rho/(p+1))
    u=1.e-5
    close(-(log(I(1+u))-log(I(1-u)))/(2*u),rho*p*log(p)/((p*p-1)*(p+1-rho)),1.e-9)
print("Special polynomial local derivatives passed.")
print("These are finite checks only. They do not verify any conjectured limit or the ATG theorem.")
