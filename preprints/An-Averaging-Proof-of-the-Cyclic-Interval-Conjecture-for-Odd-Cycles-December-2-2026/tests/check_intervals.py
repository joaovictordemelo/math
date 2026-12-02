"""Exhaustively test the parity-dependent construction (not a proof)."""
import argparse


def check(m: int) -> int:
    d = m // 2
    masks = {l: [sum(1 << ((j + i) % m) for i in range(l))
                 for j in range(m)] for l in (d, d + 1)}
    for a in range(1, (1 << m) - 1):
        l = d if a.bit_count() % 2 else d + 1
        if not any((a ^ w).bit_count() < d for w in masks[l]):
            raise AssertionError((m, a, l))
    return (1 << m) - 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-order', type=int, default=17)
    args = parser.parse_args()
    total = 0
    for m in range(3, args.max_order + 1, 2):
        count = check(m)
        total += count
        print(f'm={m}: {count:,} subsets passed')
    print(f'Total: {total:,} subsets passed')
