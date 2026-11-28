"""Independent exhaustive finite-witness verification (Python standard library)."""
from itertools import product

L5 = [[0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [2, 3, 4, 0, 1],
      [3, 4, 1, 2, 0], [4, 2, 0, 1, 3]]
C3 = [[(x+y) % 3 for y in range(3)] for x in range(3)]

def operations(m):
    n = len(m)
    s = set(range(n))
    assert all(set(row) == s and len(row) == n for row in m)
    assert all(set(col) == s for col in zip(*m))
    l = [[m[x].index(y) for y in range(n)] for x in range(n)]
    r = [[next(k for k in range(n) if m[k][y] == x)
          for y in range(n)] for x in range(n)]
    for x, y in product(range(n), repeat=2):
        assert m[x][l[x][y]] == y and l[x][m[x][y]] == y
        assert m[r[x][y]][y] == x and r[m[x][y]][y] == x
    return l, r

def loop(m):
    return any(all(m[e][x] == x == m[x][e] for x in range(len(m)))
               for e in range(len(m)))

def w_member(m):
    l, r = operations(m)
    n = len(m)
    for e in range(n):
        if all(m[e][x] == x for x in range(n)):
            rho = lambda x: l[r[x][e]][e]
            if all(m[x][e] == rho(rho(x)) for x in range(n)):
                return True
    return False

def para(m, k):
    l, r = operations(m)
    t = [m, list(map(list, zip(*m))), l, list(map(list, zip(*l))),
         r, list(map(list, zip(*r)))][k]
    operations(t)
    return t

if __name__ == '__main__':
    assert loop(L5) and loop(C3)
    for k, label in enumerate(['xy','yx','x\\y','y\\x','x/y','y/x']):
        src = L5 if k < 2 else C3
        assert not w_member(para(src, k)), label
        print(f'PASS: {label}, order {len(src)}, outside W')
    print('All six finite parastrophe witnesses verified.')
