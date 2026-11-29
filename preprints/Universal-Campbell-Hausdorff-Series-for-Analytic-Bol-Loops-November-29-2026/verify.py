"""Exact rational check of the Dynkin identity on BCH terms, degrees 1..7.
This checks one algebraic ingredient, not the full theorem or convergence.
"""
from fractions import Fraction as Q
from math import factorial
from collections import defaultdict
N = 7

def plus(a,b):
    c=defaultdict(Q,a)
    for w,v in b.items(): c[w]+=v
    return {w:v for w,v in c.items() if v}

def scale(a,k):
    return {w:v*k for w,v in a.items() if v*k}

def mul(a,b):
    c=defaultdict(Q)
    for w,u in a.items():
        for z,v in b.items():
            if len(w+z)<=N: c[w+z]+=u*v
    return {w:v for w,v in c.items() if v}

def comm(a,b): return plus(mul(a,b),scale(mul(b,a),-1))
def dynkin(w):
    out={w[0]:Q(1)}
    for z in w[1:]: out=comm(out,{z:Q(1)})
    return out

def exp(z): return {z*k:Q(1,factorial(k)) for k in range(N+1)}

u=plus(mul(exp('x'),exp('y')),{'':Q(-1)})
power={'':Q(1)}
c={}
for j in range(1,N+1):
    power=mul(power,u)
    c=plus(c,scale(power,Q((-1)**(j-1),j)))
for n in range(1,N+1):
    cn={w:v for w,v in c.items() if len(w)==n}
    dn={}
    for w,v in cn.items(): dn=plus(dn,scale(dynkin(w),v/Q(n)))
    assert dn==cn, f'Dynkin identity failed at degree {n}'
    print(f'Degree {n}: PASS ({len(cn)} nonzero word coefficients)')
print('All checks passed; finite coefficient checks only.')
