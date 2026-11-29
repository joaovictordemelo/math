"""Finite checks, not a substitute for the proof. Requires networkx."""
import networkx as nx


def verify(g):
    if len(g) == 1:
        assert sum(d == 1 for _, d in g.degree()) == 0
        return 0
    pendant = {u for u, d in g.degree() if d == 1}
    checked = 0
    for root in g:
        depth = nx.single_source_shortest_path_length(g, root)
        radial = {u for u in g if depth[u] == max(depth.values())}
        tree = nx.Graph(nx.bfs_edges(g, root))
        assert set(tree) == set(g) and nx.is_tree(tree)
        leaves = {u for u, d in tree.degree() if d == 1}
        assert pendant | radial <= leaves
        k = len(radial - pendant)
        m = g.subgraph(radial).number_of_edges()
        assert 2 * m <= k * (k - 1)
        assert len(leaves) >= len(pendant) + k
        assert 2 * m <= (len(leaves) - len(pendant)) ** 2
        checked += 1
    return checked


def main():
    graphs = [g for g in nx.graph_atlas_g() if len(g) and nx.is_connected(g)]
    roots = sum(verify(g) for g in graphs)
    for n in range(3, 31):
        g = nx.complete_graph(n)
        assert verify(g) == n
        assert g.subgraph(set(g) - {0}).number_of_edges() == (n - 1) * (n - 2) // 2
    print(f"PASS: {len(graphs)} connected atlas graphs, {roots} nontrivial rooted BFS checks; complete graphs K3–K30.")


if __name__ == '__main__':
    main()
