#!/usr/bin/env python3
"""Verify the two explicit quasigroups and their full recursive MDS codes."""
import argparse
import csv
from itertools import combinations, product
from pathlib import Path

F = {
    13: [6, None, 12, 1, 5, 10, 9, 7, 3, 11, 4, 2, 8],
    17: [5, None, 12, 16, 10, 7, 6, 14, 3, 13, 1, 8, 4, 11, 15, 9, 2],
}
EXPECTED = {13: [9,1,6,5,13,2,7,0,11,8,4,3,10,12],
            17: [7,1,3,14,10,0,11,4,12,2,13,9,8,5,17,6,15,16]}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def verify(p):
    f = F[p]
    q = p + 1
    symbols = set(range(q))  # p encodes infinity
    pairs = list(product(range(q), repeat=2))
    require(f[1] is None and set(f[:1]+f[2:]) == set(range(1,p)), 'f criterion')
    require({(f[d]-d)%p for d in range(p) if d!=1} == set(range(p-1)), 'h criterion')
    def mul(x, y):
        if x == p:
            return p if y == p else (y-1)%p
        if y == p:
            return x
        d = (y-x)%p
        return p if d == 1 else (x+f[d])%p
    def translate(x,t):
        return p if x==p else (x+t)%p
    L = [[mul(x,y) for y in range(q)] for x in range(q)]
    D = [[mul(y,L[x][y]) for y in range(q)] for x in range(q)]
    require(D[0] == EXPECTED[p], 'published derivative row')
    for name, table in [('multiplication',L),('derivative',D)]:
        require(all(set(row)==symbols for row in table), f'{name}: rows')
        require(all(set(col)==symbols for col in zip(*table)), f'{name}: columns')
        require(all(table[translate(x,t)][translate(y,t)]==translate(table[x][y],t)
                    for x,y in pairs for t in range(p)), f'{name}: equivariance')
    code = [(x,y,L[x][y],D[x][y]) for x,y in pairs]
    for i,j in combinations(range(4),2):
        require(len({(w[i],w[j]) for w in code})==q*q, f'projection {i},{j}')
    distance = min(sum(a!=b for a,b in zip(u,v)) for u,v in combinations(code,2))
    require(distance==3, 'minimum distance')
    print(f'q={q}: Latin squares, translation symmetry, six bijective projections, '
          f'{len(code)} codewords, minimum distance {distance}: PASS')
    return L,D,code

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, help='Write verified CSV tables and codewords to directory')
    args = parser.parse_args()
    for p in F:
        L,D,code=verify(p)
        if args.export:
            args.export.mkdir(parents=True, exist_ok=True)
            for name, rows in [('multiplication',L),('derivative',D),('codewords',code)]:
                with (args.export/f'q{p+1}_{name}.csv').open('w',newline='') as stream:
                    csv.writer(stream,lineterminator='\n').writerows(rows)
    print('All certificates verified.')

if __name__=='__main__':
    main()
