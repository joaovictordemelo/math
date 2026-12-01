#!/usr/bin/env python3
"""Exact finite verification of both six-cycle certificates. Python 3, stdlib only."""
from itertools import combinations, permutations, product
from collections import Counter


def edge(a, b):
    return tuple(sorted((a, b)))


def line_graph(E):
    return {edge(i, j) for i, j in combinations(range(len(E)), 2)
            if set(E[i]) & set(E[j])}


def cycle_edges(c):
    return list(zip(c, c[1:] + c[:1]))


def verify_certificate(E, cycles):
    counts = Counter()
    reversals = 0
    for c in cycles:
        assert len(c) == len(set(c)) == 4
        assert all(edge(a, b) in E for a, b in cycle_edges(c))
        assert any(edge(a, b) not in E for a, b in combinations(c, 2))
        counts.update(edge(a, b) for a, b in cycle_edges(c))
        reversals += sum(a > b for a, b in cycle_edges(c))
    assert all(v % 2 == 0 for v in counts.values())
    assert reversals % 2 == 1
    # Independently check that the parity system has no sign assignment.
    used = sorted(counts)
    solutions = 0
    for values in product((-1, 1), repeat=len(used)):
        signs = dict(zip(used, values))
        def s(a, b):
            return signs[edge(a, b)] * (1 if a < b else -1)
        if all(s(a, b)*s(b, c)*s(c, d)*s(d, a) == 1 for a,b,c,d in cycles):
            solutions += 1
    assert solutions == 0
    return len(cycles), len(used), reversals, solutions


def count_orders(n, E):
    # Every acyclic orientation is induced by a topological order.
    bad = [(a,b,c,d) for a,b,c,d in permutations(range(n), 4)
           if all(edge(i,j) in E for i,j in [(a,b),(b,c),(c,d),(a,d)])
           and (edge(a,c) not in E or edge(b,d) not in E)]
    valid = 0
    for order in permutations(range(n)):
        pos = {v: i for i, v in enumerate(order)}
        if not any(pos[a] < pos[b] < pos[c] < pos[d] for a,b,c,d in bad):
            valid += 1
    return valid


def degree(E, v):
    return sum(v in e for e in E)


def main():
    # B: u=0, v=1, w_i=i+2; line graph e=0, A_i=1..3, B_i=4..6.
    book = [(0,1)] + [(0,i) for i in range(2,5)] + [(1,i) for i in range(2,5)]
    LB = line_graph(book)
    cycles_B = [(0,i,j,j+3) for i in range(1,4) for j in range(1,4) if i != j]
    H = {(0,3),(0,4),(0,6),(1,3),(1,5),(1,6),
         (2,4),(2,5),(2,6),(3,4),(3,5),(4,5)}
    cycles_H = [(0,3,1,6),(0,3,5,4),(0,4,2,6),
                (1,3,4,5),(1,5,2,6),(2,4,3,5)]
    for label, E, cycles in [('L(B)', LB, cycles_B), ('H', H, cycles_H)]:
        c, e, r, s = verify_certificate(E, cycles)
        orders = count_orders(7, E)
        assert orders == 0
        print(f'{label}: {len(E)} edges; {c} cycles; {e} certificate edges; '
              f'{r} reversals; {s} satisfying sign assignments; {orders}/5040 valid orders')
    # G: disjoint copies of H and B plus bridge 0--9 (w_1 in the shifted B).
    shifted_book = {edge(a+7,b+7) for a,b in book}
    G = H | shifted_book | {(0,9)}
    assert len(G) == 20 and max(degree(G,v) for v in range(12)) == 4
    assert {e for e in G if max(e)<7} == H
    assert {e for e in G if min(e)>=7} == shifted_book
    print('G: 12 vertices, 20 edges, maximum degree 4; H is induced and B is a subgraph.')
    print('All exact checks passed. Planarity and the hereditary argument are proved in the note.')

if __name__ == '__main__':
    main()
