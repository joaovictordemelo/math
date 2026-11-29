"""Exhaustively check the construction for selected finite orders."""
import argparse


def verify(m):
    if m < 2:
        raise ValueError('m must be at least 2')
    n = 1 << (m + 1)
    # Encode (x,s) as (x << 1) | s; e_1=1 and e_2=2 in V.
    def mul(a, b):
        x, y = a >> 1, b >> 1
        return a ^ b ^ int(x == 1 and bool(y & 2))
    T = [[mul(a, b) for b in range(n)] for a in range(n)]
    values = set(range(n))
    for a in range(n):
        assert T[a][0] == T[0][a] == a
        assert T[a][a] == 0
        assert set(T[a]) == values
        assert {T[b][a] for b in range(n)} == values
    for a in range(n):
        for b in range(n):
            d = T[a][T[b][a]]
            for c in range(n):
                assert T[a][T[b][T[a][c]]] == T[d][c], (m,a,b,c)
    assert T[2][4] != T[4][2]
    assert any(T[T[a][b]][c] != T[a][T[b][c]]
               for a in range(n) for b in range(n) for c in range(n))
    distance = sum(T[a][b] != (a ^ b) for a in range(n) for b in range(n))
    assert distance == n
    print(f'm={m}, order={n}, distance={distance}: PASS')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('m', nargs='*', type=int, default=list(range(2,7)))
    for m in parser.parse_args().m:
        verify(m)
