#!/usr/bin/env python3
"""Exact SAT verification of the small witnesses in this directory.

This checker is intentionally independent of the construction and proof scripts:
it parses graph6 itself, cross-checks the edge lists, validates the elementary
graph properties directly, and then recomputes resistance, weak oddness, and
oddness from SAT encodings.  Its only third-party dependency is python-sat.
"""

from pathlib import Path
import sys

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent

WITNESSES = (
    ("R2_petersen", (2, 2, 2)),
    ("R3_chain1", (3, 4, 4)),
    ("R4_chain2", (4, 6, 6)),
)


def parse_graph6(text):
    """Parse a headerless graph6 string into (n, adjacency sets)."""
    data = [ord(c) - 63 for c in text.strip()]
    if not data or any(not 0 <= x <= 63 for x in data):
        raise ValueError("invalid graph6 character")
    if data[0] <= 62:
        n, pos = data[0], 1
    elif data[0] == 63 and len(data) >= 4 and data[1] <= 62:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        pos = 4
    else:
        raise ValueError("only graphs with at most 262143 vertices are supported")
    need = n * (n - 1) // 2
    nbytes = (need + 5) // 6
    if len(data) - pos != nbytes:
        raise ValueError(f"graph6 length mismatch: got {len(data)-pos}, want {nbytes}")
    bits = []
    for x in data[pos:]:
        bits.extend((x >> shift) & 1 for shift in (5, 4, 3, 2, 1, 0))
    adj = [set() for _ in range(n)]
    bit = 0
    for j in range(1, n):
        for i in range(j):
            if bits[bit]:
                adj[i].add(j)
                adj[j].add(i)
            bit += 1
    return n, adj


def edge_set(adj):
    return {(u, v) for u, nbrs in enumerate(adj) for v in nbrs if u < v}


def read_edge_list(path):
    edges = set()
    max_vertex = -1
    for line_number, line in enumerate(path.read_text().splitlines(), 1):
        if not line.strip():
            continue
        parts = line.split()
        if len(parts) != 2:
            raise ValueError(f"{path}:{line_number}: want exactly two vertex labels")
        u, v = map(int, parts)
        if u == v:
            raise ValueError(f"{path}:{line_number}: loop edge")
        edge = (min(u, v), max(u, v))
        if edge in edges:
            raise ValueError(f"{path}:{line_number}: repeated edge")
        edges.add(edge)
        max_vertex = max(max_vertex, u, v)
    return max_vertex + 1, edges


def connected(adj, removed_edge=None):
    if not adj:
        return True
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if removed_edge is not None and (min(u, v), max(u, v)) == removed_edge:
                continue
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(adj)


def check_elementary(name, adj):
    n = len(adj)
    edges = edge_set(adj)
    assert all(len(nbrs) == 3 for nbrs in adj), "not cubic"
    assert connected(adj), "not connected"
    for edge in sorted(edges):
        assert connected(adj, edge), f"bridge found: {edge}"
    print(
        f"{name}: n={n}, m={len(edges)}; simple cubic connected bridgeless; "
        "graph6 and edge list agree",
        flush=True,
    )
    return edges


def incidence(adj):
    edges = sorted(edge_set(adj))
    inc = [[] for _ in adj]
    for u, v in edges:
        inc[u].append((u, v))
        inc[v].append((u, v))
    return edges, inc


def colorable_after_at_most(adj, inc, edges, deletion_bound):
    """SAT encoding: edge colour 0 means deleted; colours 1,2,3 are real."""
    var = {}
    next_var = 0
    for edge in edges:
        for colour in range(4):
            next_var += 1
            var[edge, colour] = next_var

    clauses = []
    for edge in edges:
        lits = [var[edge, colour] for colour in range(4)]
        clauses.append(lits)
        for i, a in enumerate(lits):
            for b in lits[i + 1 :]:
                clauses.append([-a, -b])

    # At every vertex, no real colour occurs on two distinct incident edges.
    for incident in inc:
        for colour in (1, 2, 3):
            lits = [var[edge, colour] for edge in incident]
            for i, a in enumerate(lits):
                for b in lits[i + 1 :]:
                    clauses.append([-a, -b])

    deleted = [var[edge, 0] for edge in edges]
    card = CardEnc.atmost(
        lits=deleted,
        bound=deletion_bound,
        top_id=next_var,
        encoding=EncType.seqcounter,
    )
    clauses.extend(card.clauses)
    with Cadical195(bootstrap_with=clauses) as solver:
        return solver.solve()


def resistance_exact(adj):
    edges, inc = incidence(adj)
    for bound in range(len(edges) + 1):
        if colorable_after_at_most(adj, inc, edges, bound):
            return bound
    raise AssertionError("resistance encoding was never satisfiable")


def factor_cost_atmost(adj, inc, edges, cost_bound, two_factor):
    """SAT encoding for at most cost_bound odd components in an even factor.

    x_e selects a factor edge and z_v marks an isolated vertex.  The binary
    vertex labels p_v witness the parity count: on every selected cycle the
    number of label changes is even, so a cycle is odd exactly when it needs an
    odd number of defect edges whose endpoint labels agree.  One defect per odd
    cycle suffices, making isolated vertices plus defect edges an exact count of
    odd components after minimization.
    """
    next_var = 0

    def new_var():
        nonlocal next_var
        next_var += 1
        return next_var

    x = {edge: new_var() for edge in edges}
    z = {v: new_var() for v in range(len(adj))}
    p = {v: new_var() for v in range(len(adj))}
    unequal = {edge: new_var() for edge in edges}
    defect = {edge: new_var() for edge in edges}

    clauses = []
    for v, incident in enumerate(inc):
        if len(incident) != 3:
            raise ValueError("this checker is for cubic graphs")
        xa, xb, xc = (x[edge] for edge in incident)
        zv = z[v]
        # z_v implies degree zero in the factor.
        clauses.extend(([[-zv, -xa], [-zv, -xb], [-zv, -xc]]))
        # Otherwise exactly two of the three incident edges are selected.
        clauses.append([zv, -xa, -xb, -xc])  # not all three
        clauses.extend(([zv, xa, xb], [zv, xa, xc], [zv, xb, xc]))  # no two absent
        if two_factor:
            clauses.append([-zv])

    for u, v in edges:
        edge = (u, v)
        pu, pv = p[u], p[v]
        neq = unequal[edge]
        de = defect[edge]
        xe = x[edge]
        # neq is the XOR of the two endpoint labels.
        clauses.extend(([-pu, -pv, -neq], [pu, pv, -neq], [-pu, pv, neq], [pu, -pv, neq]))
        # A defect can occur only on a selected edge, and a selected edge is
        # either label-changing or charged as a defect, but not both.
        clauses.append([-de, xe])
        clauses.append([-xe, neq, de])
        clauses.append([-xe, -neq, -de])

    costs = list(z.values()) + list(defect.values())
    card = CardEnc.atmost(
        lits=costs,
        bound=cost_bound,
        top_id=next_var,
        encoding=EncType.seqcounter,
    )
    clauses.extend(card.clauses)
    with Cadical195(bootstrap_with=clauses) as solver:
        return solver.solve()


def minimum_odd_components(adj, two_factor):
    edges, inc = incidence(adj)
    for bound in range(len(adj) + 1):
        if factor_cost_atmost(adj, inc, edges, bound, two_factor):
            return bound
    raise AssertionError("factor encoding was never satisfiable")


def main():
    ok = True
    for name, expected in WITNESSES:
        n_from_edges, listed_edges = read_edge_list(HERE / f"{name}.edges")
        n, adj = parse_graph6((HERE / f"{name}.g6").read_text())
        assert n == n_from_edges, (n, n_from_edges)
        assert edge_set(adj) == listed_edges
        check_elementary(name, adj)

        r = resistance_exact(adj)
        print(f"  exact resistance r={r}", flush=True)
        weak = minimum_odd_components(adj, two_factor=False)
        print(f"  exact weak oddness omega'={weak}", flush=True)
        odd = minimum_odd_components(adj, two_factor=True)
        print(f"  exact oddness omega={odd}", flush=True)

        got = (r, weak, odd)
        good = got == expected
        ok &= good
        print(f"  (r,omega',omega)={got}, expected {expected}: {'OK' if good else 'FAIL'}", flush=True)

    print("ALL WITNESSES EXACTLY VERIFIED" if ok else "WITNESS CHECK FAILED", flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
