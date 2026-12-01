"""Exact finite regression tests, not a proof of the universal theorem."""
from itertools import combinations
from math import comb
import networkx as nx


def clique_counts(g):
    counts = [1] + [0] * len(g)
    for q in nx.enumerate_all_cliques(g):
        counts[len(q)] += 1
    while counts[-1] == 0:
        counts.pop()
    return counts


def shifted(counts):
    # Coefficients of C(G,y-1), in increasing degree.
    return [sum(counts[k] * comb(k, j) * (-1)**(k-j)
                for k in range(j, len(counts))) for j in range(len(counts))]


def tree_data(g):
    cliques = [frozenset(c) for c in nx.find_cliques(g)]
    aux = nx.Graph()
    aux.add_nodes_from(range(len(cliques)))
    for i, j in combinations(range(len(cliques)), 2):
        w = len(cliques[i] & cliques[j])
        aux.add_edge(i, j, weight=w)
    tree = nx.maximum_spanning_tree(aux)
    assert nx.is_tree(tree)
    for v in g:
        nodes = [i for i, c in enumerate(cliques) if v in c]
        assert nx.is_connected(tree.subgraph(nodes))
    return [len(c) for c in cliques], [len(cliques[i] & cliques[j]) for i,j in tree.edges]


def main():
    eligible = checked = chordal = 0
    for g in nx.graph_atlas_g():
        if len(g) < 2 or not nx.is_connected(g) or not nx.is_chordal(g):
            continue
        chordal += 1
        counts = clique_counts(g)
        w = len(counts)-1
        kappa = nx.node_connectivity(g)
        sizes, separators = tree_data(g)
        coeff = shifted(counts)
        tree_coeff = [sizes.count(k)-separators.count(k) for k in range(w+1)]
        assert coeff == tree_coeff
        for ell in range(1, kappa+1):
            if w > ell+2:
                continue
            eligible += 1
            if len(sizes) == 1:
                assert coeff == [0]*w+[1]
            else:
                assert all(ell+1 <= a <= ell+2 for a in sizes)
                assert all(ell <= s <= ell+1 for s in separators)
                a,b = sizes.count(ell+2), sizes.count(ell+1)
                c,d = separators.count(ell+1), separators.count(ell)
                expected = [0]*ell+[-d,b-c,a]
                while expected[-1] == 0:
                    expected.pop()
                assert coeff == expected
                assert (b-c)**2+4*a*d >= 0
            checked += 1
    print(f'NetworkX {nx.__version__}')
    print(f'Connected chordal atlas graphs (2–7 vertices): {chordal}')
    print(f'Eligible graph/connectivity pairs: {eligible}')
    print(f'Exact factorization and discriminant checks passed: {checked}')
    for ell in range(1,9):
        g = nx.complete_graph(ell+6)
        g.remove_edges_from((u,v) for u in range(ell,ell+3) for v in range(ell+3,ell+6))
        assert nx.is_chordal(g)
        assert nx.node_connectivity(g) == ell
        assert shifted(clique_counts(g)) == [0]*ell+[-1,0,0,2]
    print('Sharpness family: ell=1,...,8; exact graph and polynomial checks passed.')
    print('ALL_CHECKS_OK')

if __name__ == '__main__':
    main()
