"""Replay the finite certificates for the self-contained sharpness proof."""

from itertools import product
from pathlib import Path

import networkx as nx

from construct_fms import build_H


LEFT = (1, 2)
RIGHT = (19, 20)
BLOCK_SIZE = 28

# The keys indicate whether the left and right ports belong to the 2-factor.
# Each row lists the edges in the complementary perfect matching.
MATCHINGS = {
    (False, False): (
        (0, 13), (1, 2), (3, 8), (4, 6), (5, 7), (9, 10), (11, 12),
        (14, 16), (15, 17), (18, 23), (19, 20), (21, 27), (22, 25), (24, 26),
    ),
    (False, True): (
        (0, 5), (1, 2), (3, 27), (4, 7), (6, 8), (9, 22), (10, 11),
        (12, 17), (13, 15), (14, 16), (18, 19), (20, 21), (23, 25), (24, 26),
    ),
    (True, False): (
        (0, 1), (2, 3), (4, 18), (5, 7), (6, 8), (9, 10), (11, 16),
        (12, 27), (13, 15), (14, 17), (19, 20), (21, 26), (22, 24), (23, 25),
    ),
    (True, True): (
        (0, 1), (2, 3), (4, 18), (5, 7), (6, 8), (9, 10), (11, 16),
        (12, 27), (13, 15), (14, 17), (19, 24), (20, 21), (22, 25), (23, 26),
    ),
}

# Names refer to the type of block. Colors follow lexicographic edge order
# after removing the cut ports. Zero denotes a deleted edge.
CAP_COLORS = "01232211312332312323301213132122312112313"
MIDDLE_COLORS = "1232312112331313223132321201123321213132"


def edges(graph):
    return {tuple(sorted(edge)) for edge in graph.edges}


def rotate(vertex):
    if vertex == 27:
        return vertex
    return (vertex + 9) % 27


def check_coloring(edge_colors):
    seen = set()
    for (u, v), color in edge_colors.items():
        if color:
            assert (u, color) not in seen and (v, color) not in seen
            seen.update(((u, color), (v, color)))


def local_coloring(block_edges, ports, code, boundary):
    internal = sorted(block_edges - set(ports))
    assert len(internal) == len(code)
    edge_colors = dict(zip(internal, map(int, code)))
    stubs = {
        (vertex, -index - 1): color
        for index, (vertex, color) in enumerate(boundary)
    }
    check_coloring(edge_colors | stubs)
    return edge_colors


def all_perfect_matchings(graph, remaining):
    if not remaining:
        yield frozenset()
        return
    u = min(remaining)
    for v in sorted(remaining.intersection(graph[u])):
        for matching in all_perfect_matchings(graph, remaining - {u, v}):
            yield matching | {(u, v)}


def shift(edge, block):
    u, v = edge
    return (u + BLOCK_SIZE * block, v + BLOCK_SIZE * block)


def interface(block):
    return tuple(
        (u + BLOCK_SIZE * block, v + BLOCK_SIZE * (block + 1))
        for u, v in zip(RIGHT, LEFT)
    )


def chain_edges(block_edges, order):
    result = set()
    for block in range(order):
        internal = block_edges.copy()
        if block:
            internal.remove(LEFT)
        if block + 1 < order:
            internal.remove(RIGHT)
            result.update(interface(block))
        result.update(shift(edge, block) for edge in internal)
    return result


def chain_coloring(cap, middle, order):
    colorings = {}
    if order == 1:
        return cap | {RIGHT: 0}

    colorings.update(cap)
    pair = (3, 2)
    for block in range(1, order):
        colorings.update(zip(interface(block - 1), pair))
        remap = {0: 0, 3: pair[0], 2: pair[1], 1: 6 - sum(pair)}
        if block == order - 1:
            for (u, v), color in cap.items():
                edge = tuple(sorted((rotate(u), rotate(v))))
                colorings[shift(edge, block)] = remap[color]
        else:
            colorings.update((shift(edge, block), remap[color]) for edge, color in middle.items())
            pair = (remap[2], remap[1])
    return colorings


def chain_factor(block_edges, states):
    result = nx.Graph()
    result.add_nodes_from(range(BLOCK_SIZE * (len(states) + 1)))
    for block, (left, right) in enumerate(zip((False,) + states, states + (False,))):
        internal = block_edges - set(MATCHINGS[left, right])
        if left:
            internal.remove(LEFT)
        if right:
            internal.remove(RIGHT)
            result.add_edges_from(interface(block))
        result.add_edges_from(shift(edge, block) for edge in internal)
    return result


def check_heawood_expansion(block_edges, base_coloring, base_factor):
    gadget = nx.heawood_graph()
    side = {v for v, color in nx.bipartite.color(gadget).items() if color == 0}
    matching = nx.bipartite.maximum_matching(gadget, top_nodes=side)
    first = {tuple(sorted((v, matching[v]))) for v in side}
    other = nx.Graph(list(edges(gadget) - first))
    gadget_colors = dict.fromkeys(first, 1)
    for cycle in nx.cycle_basis(other):
        assert len(cycle) % 2 == 0
        for index, (u, v) in enumerate(zip(cycle, cycle[1:] + cycle[:1])):
            gadget_colors[tuple(sorted((u, v)))] = 2 + index % 2
    assert set(gadget_colors) == edges(gadget)
    check_coloring(gadget_colors)
    x, y = port = min(first)

    expanded_coloring = {}
    lifted_factor = nx.Graph()
    occupied = {
        (v, color)
        for edge, color in base_coloring.items()
        if color
        for v in edge
    }
    for index, (u, v) in enumerate(sorted(block_edges)):
        offset = BLOCK_SIZE + index * len(gadget)
        used = base_factor.has_edge(u, v)
        base_color = base_coloring[u, v]
        if base_color:
            color = base_color
        else:
            color = next(c for c in (1, 2, 3) if (u, c) not in occupied)
            occupied.add((u, color))
        palette = {1: color, 2: color % 3 + 1, 3: (color + 1) % 3 + 1}
        for edge, wire_color in gadget_colors.items():
            if edge == port:
                continue
            a, b = edge
            lifted_edge = (a + offset, b + offset)
            expanded_coloring[lifted_edge] = palette[wire_color]
            if wire_color in ((1, 2) if used else (2, 3)):
                lifted_factor.add_edge(*lifted_edge)
        expanded_coloring[u, x + offset] = color
        expanded_coloring[v, y + offset] = base_color
        if used:
            lifted_factor.add_edges_from([(u, x + offset), (v, y + offset)])

    expanded = nx.Graph(list(expanded_coloring))
    assert len(expanded) == 616 and nx.girth(expanded) == 6
    assert all(degree == 3 for _, degree in expanded.degree())
    assert nx.is_connected(expanded) and not list(nx.bridges(expanded))
    assert list(expanded_coloring.values()).count(0) == 3
    check_coloring(expanded_coloring)
    assert set(lifted_factor) == set(expanded)
    assert all(degree == 2 for _, degree in lifted_factor.degree())
    assert sum(len(c) % 2 for c in nx.connected_components(lifted_factor)) == 4
    print("Heawood expansion: 616 vertices, girth 6, 3 deletions and a 2-factor with 4 odd cycles.")


def main():
    block = build_H()
    reference = Path(__file__).parent / "artifacts" / "family" / "H28.g6"
    block_edges = edges(block)
    assert block_edges == edges(nx.from_graph6_bytes(reference.read_bytes().strip()))
    assert edges(nx.relabel_nodes(block, rotate)) == block_edges
    assert nx.is_connected(block) and not list(nx.bridges(block))
    assert all(degree == 3 for _, degree in block.degree())

    for states, matching in MATCHINGS.items():
        assert {v for edge in matching for v in edge} == set(block)
        assert len(matching) * 2 == len(block) and set(matching) <= block_edges
        assert states == (LEFT not in matching, RIGHT not in matching)

    matchings = list(all_perfect_matchings(block, set(block)))
    assert len(matchings) == 48
    for matching in matchings:
        factor = nx.Graph(list(block_edges - matching))
        components = list(nx.connected_components(factor))
        assert len(components) == 4 and all(len(c) % 2 for c in components)
        if LEFT not in matching and RIGHT not in matching:
            assert not any(LEFT[0] in c and RIGHT[0] in c for c in components)

    cap = local_coloring(block_edges, (RIGHT,), CAP_COLORS, tuple(zip(RIGHT, (3, 2))))
    boundary = tuple(zip(LEFT, (3, 2))) + tuple(zip(RIGHT, (2, 1)))
    middle = local_coloring(block_edges, (LEFT, RIGHT), MIDDLE_COLORS, boundary)

    for order in range(1, 9):
        expected = chain_edges(block_edges, order)
        graph = nx.Graph(list(expected))
        assert nx.is_connected(graph) and not list(nx.bridges(graph))
        assert all(degree == 3 for _, degree in graph.degree())
        coloring = chain_coloring(cap, middle, order)
        assert set(coloring) == expected and list(coloring.values()).count(0) == order + 2
        check_coloring(coloring)

        spectrum = set()
        for states in product((False, True), repeat=order - 1):
            factor = chain_factor(block_edges, states)
            assert edges(factor) <= expected and all(degree == 2 for _, degree in factor.degree())
            odd = sum(len(component) % 2 for component in nx.connected_components(factor))
            assert odd == 4 * order - 2 * sum(states)
            spectrum.add(odd)
        print(f"k={order}: {order + 2} deletions, 2-factor odd-cycle counts {sorted(spectrum)}")

    check_heawood_expansion(block_edges, chain_coloring(cap, middle, 1), chain_factor(block_edges, ()))
    print("All local certificates and sample chain compositions verified.")


if __name__ == "__main__":
    main()
