#!/usr/bin/env python3
"""Exact finite checks accompanying the preliminary preprint."""
from itertools import product
import csv
from pathlib import Path


def mul(a,b):
    r,x,y,z=a; s,A,B,C=b
    return (r*s%7,(x+r*A)%7,(y+r*B)%7,
            (s*z+C+(1-2*pow(r,-1,7)*s)*x*B-A*y)%7)

u,v,w=(1,1,0,0),(1,0,1,0),(2,0,0,0)
assert mul(mul(u,v),w)==(2,1,1,5)
assert mul(u,mul(v,w))==(2,1,1,4)
print('F_7 associativity witness: verified')

# 11,12,13 are the three infinity symbols.
base=[(11,0,1,3),(12,0,3,10),(13,0,4,9),(0,6,4,1)]
for k in (1,2,3):
    diffs=[(b[(i+k)%4]-b[i])%11 for b in base for i in range(4)
           if b[i]<11 and b[(i+k)%4]<11]
    assert sorted(diffs)==list(range(1,11))
F=[[None]*14 for _ in range(14)]
for b,s in product(base,range(11)):
    c=tuple((x+s)%11 if x<11 else x for x in b)
    for i in range(4):
        a,d,e=c[i],c[(i+1)%4],c[(i+2)%4]
        assert F[a][d] is None
        F[a][d]=e
for a in range(11):
    assert F[a][a] is None
    F[a][a]=a
for a,b in product(range(3),repeat=2):
    assert F[11+a][11+b] is None
    F[11+a][11+b]=11+(a+b)%3
G=[[F[b][F[a][b]] for b in range(14)] for a in range(14)]
for T in (F,G):
    assert all(sorted(row)==list(range(14)) for row in T)
    assert all(sorted(col)==list(range(14)) for col in zip(*T))
print('Order 14: both quasigroup tables verified (all rows and columns).')
for name,T in [('f14',F),('g14',G)]:
    with (Path(__file__).resolve().parent/(name+'.csv')).open('w',newline='') as fp:
        csv.writer(fp).writerows(T)
