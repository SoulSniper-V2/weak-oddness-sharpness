"""Independent check of REALIZABILITY.md on small cases.

Resistance uses its own pysat encoding (not snarklib). Weak oddness and oddness
use weak_sat's CNF; oddness forbids isolated vertices.
"""
import sys
import networkx as nx
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from construct_fms import petersen_minus, build_H
from verify_sharpness import chain_edges, edges as E
from weak_sat import bounded_weak_oddness_cnf


def colorable_after(G, k):
    es = sorted(tuple(sorted(e)) for e in G.edges())
    var = {}
    n = 0
    for e in es:
        for c in range(4):  # 0 = deleted
            n += 1; var[e, c] = n
    cl = []
    for e in es:
        lits = [var[e, c] for c in range(4)]
        cl.append(lits)
        cl += [[-a, -b] for i, a in enumerate(lits) for b in lits[i + 1:]]
    for v in G:
        inc = [tuple(sorted((v, w))) for w in G[v]]
        for c in (1, 2, 3):
            lits = [var[e, c] for e in inc]
            cl += [[-a, -b] for i, a in enumerate(lits) for b in lits[i + 1:]]
    card = CardEnc.atmost([var[e, 0] for e in es], bound=k, top_id=n, encoding=EncType.seqcounter)
    with Cadical195(bootstrap_with=cl + card.clauses) as s:
        return s.solve()


def resistance(G):
    k = 0
    while not colorable_after(G, k):
        k += 1
    return k


def min_cost(G, two_factor):
    k = 0
    while True:
        cl, top, x, z, d, es = bounded_weak_oddness_cnf(G, k)
        if two_factor:
            cl = cl + [[-z[v]] for v in z]
        with Cadical195(bootstrap_with=cl) as s:
            if s.solve():
                return k
        k += 1


def ring(b):
    Q, (x, y, zt) = petersen_minus()
    assert (x, y, zt) == (0, 3, 4)
    G = nx.Graph()
    for i in range(b):
        G.add_edges_from(((i, u), (i, v)) for u, v in Q.edges)
    for i in range(b):
        G.add_edge((i, 3), ((i + 1) % b, 0))
    for i in range(b // 2):
        G.add_edge((i, 4), (i + b // 2, 4))
    return G, ((0, 4), (0, 6))


def upper(a):
    if a == 2:
        return nx.petersen_graph(), (0, 1)
    return nx.Graph(list(chain_edges(E(build_H()), a - 2))), (0, 1)


def join(A, eA, B, eB, flip=False):
    G = nx.union(nx.relabel_nodes(A, lambda v: ('A', v)), nx.relabel_nodes(B, lambda v: ('B', v)))
    uA, vA = ('A', eA[0]), ('A', eA[1])
    uB, vB = ('B', eB[0]), ('B', eB[1])
    if flip:
        uB, vB = vB, uB
    assert G.has_edge(uA, vA) and G.has_edge(uB, vB)
    G.remove_edge(uA, vA); G.remove_edge(uB, vB)
    G.add_edge(uA, uB); G.add_edge(vA, vB)
    return G


def sane(G):
    assert all(d == 3 for _, d in G.degree()) and nx.is_connected(G) and not list(nx.bridges(G))


def report(name, G, want):
    sane(G)
    got = (resistance(G), min_cost(G, False), min_cost(G, True))
    ok = got == want
    print(f"{name}: n={G.number_of_nodes()} (r,w',w)={got} expected {want} {'OK' if ok else 'FAIL'}", flush=True)
    return ok


ok = True
for b in (2, 4, 6):
    B, _ = ring(b)
    ok &= report(f"ring b={b}", B, (b, b, b))
for a in (2, 3, 4):
    A, _ = upper(a)
    ok &= report(f"upper a={a}", A, (a, 2 * a - 2, 2 * a - 2))
for a, b in [(3, 2), (2, 4), (4, 2), (3, 4), (2, 6), (5, 2)]:
    A, eA = upper(a); B, eB = ring(b)
    R, W = a + b - 2, 2 * a - 2 + b - 2
    for flip in (False, True):
        ok &= report(f"join a={a} b={b} flip={flip} -> (R,W)=({R},{W})", join(A, eA, B, eB, flip), (R, W, W))
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
