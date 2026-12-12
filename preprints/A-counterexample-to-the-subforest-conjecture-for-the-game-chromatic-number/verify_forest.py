#!/usr/bin/env python3
"""Local verification of a counterexample to Dunn et al., Conjecture 33.

Run from the source directory with Python 3.10+ and no dependencies:
    python3 anc/verify_forest.py
Use --all to evaluate all labeled cases without permutation reduction.

Vertices of one branch: x=0, y=1, a=2, b=3, z=4, leaves 5..8
at a, leaves 9..12 at b. The shared vertex p is outside the branch.
A player allowed to pass in the local game may spend a turn elsewhere.
Each recursive call either colors a vertex or hands the move to a player
who cannot pass. The verifier does not use the case tables in the proof.
"""
from functools import cache
from argparse import ArgumentParser
from collections import Counter

X, Y, A, B, Z = range(5)
LEFT = tuple(range(5, 9))
RIGHT = tuple(range(9, 13))
EDGES = ([(A, X), (X, Y), (Y, B), (Y, Z)] +
         [(A, v) for v in LEFT] + [(B, v) for v in RIGHT])
N = 13
ALL = (1 << N) - 1
RED = 1
ALICE, BOB = True, False

def require(truth, message):
    if not truth:
        raise RuntimeError(message)

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit

def adjacency(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj

def connected(vertices, adj):
    reached = front = vertices & -vertices
    while front:
        around = 0
        for v in bits(front):
            around |= adj[v]
        front = around & vertices & ~reached
        reached |= front
    return reached == vertices

G = adjacency(N, EDGES)

def check_tree():
    # The three branches use 0..38. Vertex 39 is p.
    p = 39
    edges = [(p, X + k) for k in (0, 13, 26)]
    edges += [(u + k, v + k) for k in (0, 13, 26) for u, v in EDGES]
    adj = adjacency(40, edges)
    require(len(edges) == 39 and connected((1 << 40) - 1, adj), "not a tree")
    require(max(m.bit_count() for m in adj) == 5, "degree")
    for u in range(40):
        require(any(adj[v] & ~((1 << u) | adj[u]) for v in bits(adj[u])),
                "no distance-two reply for Bob")
    print("Tree: 40 vertices, 39 edges, maximum degree 5.")
    print("Two colors: Bob has a distance-two reply to every opening.")

def alice_wins(vertices, boundary, turn, passer, precolored=()):
    """Exact minimax on one component, recorded as three color classes.

    boundary means p has been colored red and the edge px survives.
    The bit masks r, g, b record only the actually colored local vertices.
    The one shortcut is that if every uncolored vertex has more available
    colors than uncolored neighbors, no subsequent move can block a vertex.
    """
    @cache
    def win(r, g, b, who):
        empty = vertices & ~(r | g | b)
        if not empty:
            return True
        choices = []
        danger = False
        for v in bits(empty):
            adj = G[v]
            colors = ((1 if not (adj & r or (boundary and v == X)) else 0) |
                      (2 if not adj & g else 0) | (4 if not adj & b else 0))
            if not colors:
                return False
            remaining = (adj & empty).bit_count()
            slack = colors.bit_count() - remaining
            if slack <= 0:
                danger = True
            choices.append((slack, v, colors))
        if not danger:
            return True
        # Alice needs one winning successor. Bob needs one losing successor.
        if who == passer and win(r, g, b, not who) == who:
            return who
        for _, v, colors in sorted(choices):
            bit = 1 << v
            if colors & 1 and win(r | bit, g, b, not who) == who:
                return who
            if colors & 2 and win(r, g | bit, b, not who) == who:
                return who
            if colors & 4 and win(r, g, b | bit, not who) == who:
                return who
        return not who
    start = sum(1 << v for v in precolored)
    result = win(start, 0, 0, turn)
    states = win.cache_info().misses
    win.cache_clear()
    return result, states

def normalize(mask):
    # Leaves at each fixed support are interchangeable. No other symmetry
    # or monotonicity of the game is assumed.
    rep = mask & 31
    for group in (LEFT, RIGHT):
        count = sum((mask >> v) & 1 for v in group)
        rep |= sum(1 << v for v in group[:count])
    return rep

def check_subforests(all_labeled):
    # Every connected subgraph of a tree is induced on its own vertices.
    # We examine every possible nonempty component after p is removed.
    # It either has no boundary, or sees red at x via its edge to p.
    cases = []
    left_side = sum(1 << v for v in (X, A, *LEFT))
    def location(mask):
        if mask & (1 << X) and mask & (1 << Y):
            return "xy"
        return "x side" if mask & left_side else "y side"

    for mask in range(1, ALL + 1):
        if not connected(mask, G):
            continue
        for boundary in range(1 + ((mask >> X) & 1)):
            if any((G[v] & mask).bit_count() + (v == X and boundary) > 4
                   for v in bits(mask)):
                continue
            cases.append((mask, boundary))
    reps = sorted({(normalize(mask), flag) for mask, flag in cases})
    labeled_counts = Counter(location(mask) for mask, flag in cases)
    rep_counts = Counter(location(mask) for mask, flag in reps)
    print("Location       Labeled    Representatives")
    for part, labeled, reduced in [("xy", 1024, 100), ("x side", 52, 16),
                                   ("y side", 53, 17)]:
        require(labeled_counts[part] == labeled and rep_counts[part] == reduced,
                f"Enumeration mismatch in {part}")
        print(f"{part:12} {labeled:9} {reduced:18}")
    print(f"{'total':12} {len(cases):9} {len(reps):18}")
    targets = cases if all_labeled else reps
    states = 0
    for mask, boundary in targets:
        ok, count = alice_wins(mask, boundary, BOB, BOB)
        require(ok, f"Unsafe component {mask:b}, boundary={boundary}")
        states += count
    print(f"Alice wins {len(targets)} cases with Bob starting and allowed to pass "
          f"({states} states).")

if __name__ == "__main__":
    parser = ArgumentParser(description="Verify the local coloring games for T_4.")
    parser.add_argument("--all", action="store_true", help="test all labeled cases")
    args = parser.parse_args()
    check_tree()
    # Bob colors z red in an untouched branch after p is red. Even granting
    # Alice a pass on every turn cannot save that branch.
    answer, count = alice_wins(ALL, RED, ALICE, ALICE, (Z,))
    require(not answer, "Alice can survive the full branch")
    print(f"Full branch: Bob wins after p and z are red, even with Alice passes ({count} states).")
    check_subforests(args.all)
    print("All checks passed.")
