#!/usr/bin/env python3
"""Exhaustive bit-mask verification of the finite secure domination witnesses.
No third-party dependencies. The general theorem is proved in paper.tex.
"""
from array import array


def family(t, hub=True):
    assert t >= 1
    arcs = []
    for i in range(t):
        a, b, c, d = range(4*i, 4*i+4)
        arcs.extend([(a,b), (b,c), (c,d), (d,a)])
        if hub:
            arcs.extend([(4*t,a), (b,4*t)])
    return 4*t + int(hub), arcs


def bit_vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def check(n, arcs, expected, strong):
    full = (1 << n)-1
    outs = [0]*n
    ins = [0]*n
    for u,v in arcs:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert not (outs[u] >> v & 1)
        outs[u] |= 1 << v
        ins[v] |= 1 << u
    assert all(outs) and all(ins)
    assert all(not (outs[v] & ins[v]) for v in range(n))
    if strong:
        for start in range(n):
            reached = 1 << start
            while True:
                nxt = reached
                for v in bit_vertices(reached):
                    nxt |= outs[v]
                if nxt == reached:
                    break
                reached = nxt
            assert reached == full
    # Out-domination means union of the selected closed out-neighborhoods is V.
    closed = [outs[v] | (1<<v) for v in range(n)]
    cover = array('I', [0])*(1<<n)
    for mask in range(1, 1<<n):
        b = mask & -mask
        cover[mask] = cover[mask ^ b] | closed[b.bit_length()-1]
    def secure(mask, defenders):
        if cover[mask] != full:
            return False
        for v in bit_vertices(full ^ mask):
            if not any(cover[(mask ^ (1<<u)) | (1<<v)] == full
                       for u in bit_vertices(defenders[v] & mask)):
                return False
        return True
    # Examine every subset, independently for the two notions.
    minima = [n+1,n+1]
    witnesses = [None,None]
    for mask in range(1<<n):
        k = mask.bit_count()
        if k >= max(minima) or cover[mask] != full:
            continue
        for i, defenders in enumerate((ins,outs)):
            if k < minima[i] and secure(mask,defenders):
                minima[i] = k
                witnesses[i] = mask
    assert minima == [expected,expected], (n,minima,expected)
    bound = (2*n+2)//3
    print(f'n={n}, arcs={len(arcs)}, subsets={1<<n}, semidegree>=1, '
          f'OSO={minima[0]}, ISO={minima[1]}, conjectured_bound={bound}')
    for label,w in zip(('OSO','ISO'),witnesses):
        print(f'  {label} witness: {list(bit_vertices(w))}')
    if strong:
        t = (n-1)//4
        os = (1<<(4*t)) | (1<<1) | (1<<2)
        for i in range(1,t):
            os |= 7 << (4*i)
        iso = sum(11 << (4*i) for i in range(t))
        assert os.bit_count() == iso.bit_count() == expected
        assert secure(os,ins) and secure(iso,outs)
    return minima


if __name__ == '__main__':
    print('Vertices 4i,4i+1,4i+2,4i+3 are a_i,b_i,c_i,d_i; hub=4t.')
    print('Disconnected three-cycle-block counterexample:')
    check(*family(3,False), expected=9, strong=False)
    print('Strongly connected family:')
    for t in range(1,6):
        check(*family(t), expected=3*t, strong=True)
    print('All exhaustive checks and explicit witnesses passed.')
