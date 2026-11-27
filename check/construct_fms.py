import networkx as nx


def petersen_minus():
    P=nx.petersen_graph()
    # Petersen is vertex-transitive. Delete vertex 0; its former neighbours are terminals.
    terms=sorted(P.neighbors(0))
    Pm=P.copy(); Pm.remove_node(0)
    mapping={v:i for i,v in enumerate(sorted(Pm.nodes()))}
    Pm=nx.relabel_nodes(Pm,mapping)
    x,y,z=[mapping[t] for t in terms]
    return Pm,(x,y,z)

def build_H():
    Pm,(x,y,z)=petersen_minus()
    H=nx.Graph()
    copies=[]
    for i in range(3):
        off=i*9
        H.add_nodes_from((off+v) for v in Pm.nodes)
        H.add_edges_from((off+u,off+v) for u,v in Pm.edges)
        copies.append((off+x,off+y,off+z,off))
    center=27
    H.add_node(center)
    for xi,yi,zi,off in copies:
        H.add_edge(yi,center)
    x1,y1,z1,_=copies[0]; x2,y2,z2,_=copies[1]; x3,y3,z3,_=copies[2]
    H.add_edges_from([(x1,z2),(x2,z3),(x3,z1)])
    return H

if __name__=='__main__':
    from snarklib import resistance_cpsat, weak_oddness_cpsat, graph6_bytes
    H=build_H()
    print('n,m,cubic',H.number_of_nodes(),H.number_of_edges(),sorted(set(dict(H.degree()).values())))
    print('g6',graph6_bytes(H).decode())
    r=resistance_cpsat(H,seconds=120,workers=2)
    print('r',r.get('resistance'),r['status'],r.get('wall_time'),'deleted',r.get('deleted'))
    w=weak_oddness_cpsat(H,seconds=120,workers=2)
    print('w',w.get('weak_oddness'),w['status'],w.get('wall_time'),'bound',w.get('bound'),'factorodd',w.get('odd_components_in_factor'))
