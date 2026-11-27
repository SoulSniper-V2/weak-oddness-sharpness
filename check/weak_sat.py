"""CNF decision procedure for bounded weak oddness.

This is independent of the CP-SAT implementation in snarklib although it uses
same parity-labelling theorem.  The exactness argument is in verify_factor.py.
"""
from pysat.solvers import Cadical195, Glucose4, Minisat22
from pysat.card import CardEnc, EncType
import time


def bounded_weak_oddness_cnf(G, k, solver_name='cadical'):
    nodes=sorted(G.nodes())
    edges=sorted((min(u,v),max(u,v)) for u,v in G.edges())
    var=0
    x={}; z={}; p={}; ne={}; d={}
    def new():
        nonlocal var
        var+=1; return var
    for e in edges: x[e]=new()
    for v in nodes: z[v]=new()
    for v in nodes: p[v]=new()
    for e in edges:
        ne[e]=new(); d[e]=new()
    clauses=[]
    inc={v:[] for v in nodes}
    for e in edges:
        u,v=e; inc[u].append(e); inc[v].append(e)
    # Degree-0/2 factor: if z then no incident edges; if not z exactly two.
    # For cubic vertices, exactly two selected incident edges is encoded by
    # excluding all one-edge and zero/three-edge patterns.
    for v in nodes:
        a,b,c=inc[v]
        xa,xb,xc=x[a],x[b],x[c]; zv=z[v]
        # z -> all x false
        clauses += [[-zv,-xa],[-zv,-xb],[-zv,-xc]]
        # not z -> not all three selected
        clauses.append([zv,-xa,-xb,-xc])
        # not z -> at least two selected.  For three variables this is the three
        # clauses requiring that no pair is simultaneously false.
        clauses += [[zv,xa,xb],[zv,xa,xc],[zv,xb,xc]]
    for e in edges:
        u,v=e; pu,pv=p[u],p[v]; nq=ne[e]; de=d[e]; xe=x[e]
        # nq <-> (pu xor pv), four CNF implications.
        # (pu xor pv) -> nq, split in two clauses; nq -> equality, split in two.
        clauses += [
            [-pu,-pv,-nq],
            [pu,pv,-nq],
            [-pu,pv,nq],
            [pu,-pv,nq],
        ]
        # Defects only on selected edges.
        clauses.append([-de,xe])
        # If xe then exactly one of nq,de holds: at least one, at most one.
        clauses.append([-xe,nq,de])
        clauses.append([-xe,-nq,-de])
    costs=list(z.values())+list(d.values())
    cnf_clauses=list(clauses)
    card=CardEnc.atmost(lits=costs,bound=k,top_id=var,encoding=EncType.seqcounter)
    cnf_clauses += card.clauses
    top=card.nv
    return cnf_clauses,top,x,z,d,edges

def bounded_weak_oddness_sat(G,k,time_budget=None,solver_name='cadical'):
    clauses,top,x,z,d,edges=bounded_weak_oddness_cnf(G,k)
    cls={'cadical':Cadical195,'glucose':Glucose4,'minisat':Minisat22}[solver_name]
    t=time.time()
    with cls(bootstrap_with=clauses) as solver:
        sat=solver.solve()
        elapsed=time.time()-t
        if not sat:
            return {'sat':False,'time':elapsed,'clauses':len(clauses),'vars':top}
        model=set(solver.get_model())
        selected=[e for e in edges if x[e] in model]
        defects=[e for e in edges if d[e] in model]
        isolated=[v for v in sorted(G.nodes()) if z[v] in model]
        return {'sat':True,'time':elapsed,'clauses':len(clauses),'vars':top,
                'selected':selected,'defects':defects,'isolated':isolated,
                'cost':len(defects)+len(isolated)}

if __name__=='__main__':
    import networkx as nx
    G=nx.petersen_graph()
    for k in (0,1,2):
        print(k,bounded_weak_oddness_sat(G,k))
