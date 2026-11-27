# Resistance and weak oddness in snarks: sharpness and the attainable pairs

This note uses the convention of Imran Allie's paper *Weak oddness to resistance ratios in snarks* (`arXiv:2611.32276v1`): a **snark** is a bridgeless cubic graph whose edges cannot be properly coloured with three colours, with no additional connectivity or girth requirement. Graphs here are finite and simple. The resistance \(r(G)\) is the minimum number of edges whose removal makes \(G\) properly three-edge-colourable. The oddness \(\omega(G)\) is the minimum number of odd components in a 2-factor. The weak oddness \(\omega'(G)\) is the minimum number of odd components in an even factor; isolated vertices count as odd components.

## Main results

**Theorem A.** For every pair of integers \(R\ge2\) and \(g\ge3\), there is a finite simple connected bridgeless cubic graph \(G\) of girth at least \(g\) with

\[
r(G)=R,\qquad \omega'(G)=\omega(G)=2R-2.
\]

Consequently \(\omega'(G)/r(G)=2-2/R\), which tends to \(2\). Thus the bound \(\omega'(G)<2r(G)\) in Allie's Theorem 1 is asymptotically sharp, answering Problem 1 of `arXiv:2611.32276v1` affirmatively under that paper's definition of a snark.

For \(R\ge3\), the construction before the girth lift has exactly the following set of odd-cycle counts among its 2-factors:

\[
\{2R-2+2j:0\le j\le R-3\}.
\]

**Theorem B.** Fix an integer \(g\ge3\). A pair of integers \((R,W)\) occurs as \((r(G),\omega'(G))\) for a finite simple connected snark of girth at least \(g\) if and only if

\[
R\ge2,\qquad W\text{ is even},\qquad R\le W\le 2R-2.
\]

Every pair in this range has a witness satisfying \(\omega(G)=W\).

The witnesses use two-edge cuts. The corresponding questions for cyclically 4-edge-connected snarks remain open.

## 1. A block with four unavoidable odd components

Write the Petersen graph as two 5-cycles on indices modulo 5, with steps 1 and 2, joined by same-index spokes. Its girth is 5. A shorter cycle would have to use two spokes, and a cycle of length at most four with two spokes would require the same indices to be adjacent in both 5-cycles.

The Petersen graph has no Hamiltonian cycle. Such a cycle would use two or four spokes. With two, the two spanning paths within the 5-cycles would have to connect indices adjacent in both cyclic orders. With four, put the unused spoke at index 0 by rotation. The selected edges in the step-1 cycle are the path \(4,0,1\) and the edge \(2,3\). In the step-2 cycle they are the path \(2,0,3\) and the edge \(1,4\). The four spokes join these pieces into two separate cycles.

Let \(Q\) be the Petersen graph with a vertex removed. Its three terminals are the former neighbors of that vertex. The graph \(Q\) cannot be properly three-edge-coloured. In such a colouring each colour would miss an odd number of the nine vertices, since its edges form a matching. Only the three terminals can miss a colour, and each misses exactly one. Thus the three missing colours are distinct and would extend to the three edges at the removed vertex. A three-edge-colouring of the Petersen graph would give a spanning union of even cycles by selecting two colours. Girth five forces a Hamiltonian cycle in such a union on ten vertices, which is impossible.

Build \(H\) from three disjoint copies \(Q_1,Q_2,Q_3\) with terminals \(x_i,y_i,z_i\). Add the three edges \(x_i z_{i+1}\) with indices cyclic, and add a new vertex \(c\) joined to each \(y_i\). This is the block used by Fiol, Mazzuoccolo, and Steffen in the proof of Theorem 24 of *Measures of edge-uncolorability of cubic graphs* (2018). Use the following numbering: the vertices of \(Q_i\) are \(9(i-1)+j\), \(0\le j<9\), its terminals have local numbers \(x=0,y=3,z=4\), and \(c=27\). The ports are the internal edges \(L=(1,2)\) in \(Q_1\) and \(D=(19,20)\) in \(Q_3\). The fixed graph and certificates use the same numbering. Appendix A gives the explicit edge list and graph6 string. Direct inspection or the bundled checker verifies that \(H\) is simple, cubic, connected and bridgeless.

**Lemma 1.1.** Every even factor of \(H\) has at least four odd components.

**Proof.** The cut of each \(Q_i\) has zero or two selected edges, by parity. With zero, its nine vertices are partitioned into closed components and at least one is odd. With two, there is a path between the two selected terminals, and all other components are closed. The path has at least four vertices, since joining its ends through the deleted Petersen vertex would give a cycle of length at least five. If every closed component were even, each would be an even cycle of length at least six. There are at most five vertices off the path, so no such component can occur. A spanning path, however, would give a Hamiltonian cycle of the Petersen graph. Thus each \(Q_i\) contributes an odd component wholly within itself. The number of odd components has the parity of the order of \(H\), which is even. It is therefore at least four. \(\square\)

**Lemma 1.2.** Every 2-factor of \(H\) consists of four odd cycles.

**Proof.** With zero selected cut edges, a fragment must be covered by its single 9-cycle, since two cycles would need at least ten vertices. With two selected edges, it has one closed cycle by the preceding argument. The only possible sizes are four vertices on the path and five in the closed cycle. Contract each participating fragment path to one vertex. The selected interfragment edges and spokes give a 2-regular subgraph of the complete graph on the three contracted fragments and \(c\), with \(c\) of degree two. It has one cycle. In \(H\) that cycle contains \(c\) and four vertices from each of the fragments it meets, so it is odd. \(\square\)

**Lemma 1.3.** The two ports cannot lie on the same cycle of a 2-factor of \(H\).

**Proof.** A common cycle would have to be the one through \(c\). Within a fragment, the only four-vertex terminal path containing its local port \((1,2)\) is \(0,1,2,3\), as inspection of the neighbors of 1 and 2 shows. Thus a common cycle using both ports would also use the \(x\)- and \(y\)-terminal edges of both \(Q_1\) and \(Q_3\). But the \(x\)-terminal edge of \(Q_3\) enters the \(z\)-terminal of \(Q_1\). This would select three cut edges of \(Q_1\). \(\square\)

## 2. Exact values and the 2-factor spectrum of the chain

Let \(G_k\), \(k\ge1\), be a chain of \(k\) copies of \(H\). Number the vertices of copy \(j\) by adding \(28j\) to the block labels. For each \(j=0,\ldots,k-2\), delete the right port \((28j+19,28j+20)\) and the left port \((28(j+1)+1,28(j+1)+2)\), then add the two joining edges \((28j+19,28(j+1)+1)\) and \((28j+20,28(j+1)+2)\). Each join preserves simplicity, cubicity, connectivity and bridgelessness. In fact, removing a single edge from either bridgeless summand leaves it connected. Any old cycle through a removed edge can be completed through the other summand using the two joining edges. The joining edges themselves lie on a cycle formed by paths between the respective port endpoints.

In any even factor, a join uses either both crossing edges or neither. Call the join active in the first case and let \(a\) be the number of active joins. In a block incident with \(t\) active joins, add back its \(t\) corresponding port edges. This produces an even factor of \(H\). At most \(t\) of its odd components contain an added edge. Thus at least \(4-t\) odd components were already closed within the block and persist in the entire chain. Summing over the blocks gives

\[
\omega'(G_k)\ge 4k-2a\ge 2k+2. \tag{1}
\]

In a 2-factor the same restoration gives four odd cycles, with each restored port on a different cycle if both ports are used. Cutting each restored edge again yields one path of odd order, whose ends are the endpoints of that port. For each active join, two such paths combine into an even cycle. Hence the number of odd cycles is exactly

\[
4k-2a. \tag{2}
\]

**Lemma 2.1.** All join patterns can be attained.

**Proof.** The four complementary perfect matchings in Appendix A give 2-factors of \(H\) with each prescribed membership pattern for \(L,D\). Use the matching for each block's two incident join states, taking a missing join at an end to be inactive. Cut selected port edges at active joins and add the two crossing edges. The inactive cut ports are already absent from their local 2-factors. This gives a 2-factor of \(G_k\) for every \(a=0,\ldots,k-1\). \(\square\)

In particular,

\[
\omega'(G_k)=\omega(G_k)=2k+2. \tag{3}
\]

The lower bound is (1), and the all-active or prescribed-pattern factors attain \(2k+2\) and the other values in (2).

The port cuts affect different Petersen fragments. There are \(3k\) fragments, of which exactly \(2(k-1)\) lose an internal edge when forming the chain. Each of the remaining \(k+2\) still contains an intact \(Q\), so each needs a deleted internal edge for a three-edge-colouring. These sets of internal edges are disjoint. This proves

\[
r(G_k)\ge k+2. \tag{4}
\]

For the reverse bound use the two local colourings in Appendix A. The cap deletes two internal edges and prescribes the ordered outgoing colours \((3,2)\). The middle block deletes one internal edge, with incoming colours \((3,2)\) and outgoing colours \((2,1)\). Relabel the colours of each middle block to match the ordered pair arriving from the preceding block. Its outgoing pair is still distinct. A cyclic rotation of the fragments sends \((19,20)\) to \((1,2)\), so rotating the cap and relabelling colours finishes the final join. Thus exactly \(2+(k-2)+2=k+2\) deletions suffice for \(k\ge2\). For \(k=1\), use the cap and delete its port edge as the third deletion. This proves

\[
r(G_k)=k+2. \tag{5}
\]

Taking \(k=R-2\) gives the values and spectrum in Theorem A for \(R\ge3\). For \(R=2\), take the Petersen graph. Its two 5-cycles give \(\omega\le2\), and deleting one edge from each allows a three-edge-colouring using the spokes in the third colour. A proper colouring after deleting only one edge would miss the same colour at its two endpoints, by parity, and thus extend to the Petersen graph. A spanning even factor with zero odd components in a cubic graph would permit a three-edge-colouring, using two alternating colours on its even cycles and the third on the remaining perfect matching. The even order of the Petersen graph also excludes exactly one odd component. This gives

\[
r=\omega'=\omega=2. \tag{6}
\]

## 3. Preserving all three quantities while raising girth

**Lemma 3.1.** For every \(g\ge3\), there is a simple connected cubic bipartite graph \(B\) of girth at least \(g\) with a proper three-edge-colouring.

**Proof.** Start with a three-edge-coloured \(K_{3,3}\). If the current graph has girth \(h<g\), give each edge its own coordinate in the group \((\mathbb Z/2)^{E}\). Lift each vertex over all group elements and connect along an edge by adding the corresponding unit vector. Work in any connected component of the lift. It remains simple, cubic, bipartite and three-edge-coloured. A cycle of length at most \(h\) in the lift would project to a cyclically nonbacktracking closed walk of length at most \(h\) in the base. Such a walk has to be a simple cycle of length \(h\): a repeated vertex would give a shorter cycle. That cycle uses each of its edges once, so its total group increment is nonzero and it cannot lift closed. Iterating gives the desired girth. The union of the colour class of any edge and a second class is a collection of cycles, so \(B\) is bridgeless. \(\square\)

Now start with any simple connected cubic base graph. Replace each edge \(uv\) of the base graph by a fresh copy of \(B-xy\), for a fixed edge \(xy\) of \(B\), and add the two links \(ux,yv\). This is a succession of two-edge joins.

**Lemma 3.2.** The expanded graph has girth at least \(g\).

**Proof.** A cycle contained within a copy has length at least \(g\). Any other cycle traverses some copy from one link to the other, since these are the only exits. Its internal route has length at least \(g-1\), since adding \(xy\) closes it to a cycle in \(B\). The resulting cubic graph therefore has girth at least \(g\). \(\square\)

**Lemma 3.3.** Resistance is preserved by the expansion.

**Proof.** Given a colouring after deletions in the expanded graph, discard a base edge whenever its copy or either link contains a deletion. Each expanded deletion belongs to one replacement, so this discards no more base edges than were deleted. In every intact copy all vertices have degree three in the coloured graph. Counting incidences of each colour over the even number of vertices in the copy shows that each colour occurs an even number of times on the two links. The links have the same colour, which can be passed to the corresponding base edge.

Conversely, start from a colouring after deleting \(r\) base edges. For a retained base edge give both links its colour, permuting the colours of \(B\) to give \(xy\) that colour and then removing \(xy\). For a deleted base edge, delete just one of its links. At each base vertex choose distinct unused colours for the remaining links of deleted edges. There are enough because the vertex had three incident base edges. For each of these replacements permute the colours of \(B\) so that \(xy\) has the colour chosen for its one retained link. The expanded deletion count is \(r\). \(\square\)

**Lemma 3.4.** Weak oddness and the full set of 2-factor odd-cycle counts are preserved by the expansion.

**Proof.** In any even factor the two links of a copy are either both used or both unused. When both are used, inside the copy there is a path from \(x\) to \(y\), and any other components are closed. The path has an even number of vertices because \(x,y\) lie on opposite sides. Projecting it onto the base edge preserves the parity of the containing cycle. The original vertices retain their degrees in the projection, and the unused copies can only add odd components. Conversely, lift an even factor of the base graph by choosing the union of two colour classes in each copy. If the base edge is used, include the class of \(xy\) and then replace \(xy\) by the two links. Otherwise choose the two other classes and leave both links unused. This adds only even closed cycles and preserves all cycle parities and isolated original vertices. For 2-factors every projected or lifted vertex has degree two. Every closed cycle lying within a copy is even, so each 2-factor and its projection have exactly the same odd-cycle count. The whole set of odd-cycle counts is preserved. \(\square\)

Applying Lemmas 3.1–3.4 to the chains in Section 2 proves Theorem A. The lifted examples have two-edge cuts. The argument applies to Allie's definition of snark and leaves the cyclically 4-edge-connected case separate.

## 4. A two-edge join with exact resistance

For disjoint simple connected bridgeless cubic graphs \(A,B\), delete edges \(e_A=u_Av_A\) and \(e_B=u_Bv_B\) and add \(u_Au_B\) and \(v_Av_B\). Write \(J\) for the resulting graph.

**Lemma 4.1.** The graph \(J\) is simple, connected, bridgeless and cubic.

**Proof.** Both edge-deleted summands stay connected. Every old cycle through a deleted edge can be closed by taking a path through the other summand, and the two joining edges lie on such a cycle. Hence \(J\) is simple, connected, bridgeless and cubic. \(\square\)

**Lemma 4.2.** Suppose \(e_A\) and \(e_B\) each belong to a minimum set of edges whose deletion permits a proper three-edge-colouring of their respective graph. Then

\[
r(J)=r(A)+r(B)-2. \tag{7}
\]

**Proof.** For the lower bound, the restriction of a colouring after deletions to each side gives a colouring of that side with its chosen edge and its internal deletions removed. Thus the internal deletions total at least \(r(A)-1+r(B)-1\). For the upper bound, choose minimum deletion sets containing the two edges. In the resulting colourings the endpoints of each deleted edge have nonempty disjoint sets of free colours. A common free colour would contradict minimality by restoring the edge. Choose one free colour at each endpoint and permute the colours on one side to make the chosen colours agree across the join. Both new edges can then be coloured, while the other deletions stay in place. \(\square\)

**Lemma 4.3.** For this join,

\[
\omega'(J)\ge\omega'(A)+\omega'(B)-2. \tag{8}
\]

**Proof.** For any spanning even factor of \(J\), the two joining edges are both selected or both absent, by summing the factor degrees on one side of the cut. With both absent, the restrictions are even factors of the two sides. With both present, add the deleted edge on each side to close its one open path. At most one odd component on each side is lost when passing from these restored factors back to \(J\). The inequality follows. \(\square\)

**Lemma 4.4.** If each chosen edge lies on an odd cycle in a minimum even factor of its side, join those two factors with both crossing edges selected. Then inequality (8) is equality. If the two minimum factors are 2-factors, the join also satisfies \(\omega(J)=\omega'(J)\).

**Proof.** The two odd cycles become a single even cycle, and all other components persist. Thus the lower bound in Lemma 4.3 is attained. In the 2-factor case the constructed factor is a 2-factor, so ordinary oddness attains the same value as weak oddness. \(\square\)

## 5. The upper-endpoint family and its chosen edges

For each \(a\ge2\), the sharpness construction in Sections 2–3 gives a graph \(A\) with

\[
(r,\omega',\omega)=(a,2a-2,2a-2).
\]

When \(a=2\), use the Petersen graph and choose any edge of one of the two pentagons in its displayed 2-factor. Deleting that edge and one from the other pentagon permits a proper colouring. When \(a\ge3\), use the chain of \(k=a-2\) blocks and choose \((0,1)\) in the first block. This edge is deleted in the first cap of the minimum-deletion colouring, including the one-block case. With all joins active, its closed cycle in the first block is

\[
(0,1,6,4,18,23,26,21,27,12,11,16,13) \tag{9}
\]

for \(k\ge2\). For \(k=1\), use the cycle

\[
(0,1,6,8,5) \tag{10}
\]

from the no-join factor. These cycles occur in the respective minimum 2-factors and can be read directly from the factor certificates in Appendix A. Thus the upper-endpoint family has an edge simultaneously suitable for the minimum-deletion colouring and the minimum-odd-cycle factor required by Lemmas 4.2 and 4.4.

## 6. The lower-endpoint ring family

For each even \(b\ge2\), make a ring of \(b\) copies of the punctured Petersen graph \(Q\) of Section 1. In copy \(i\) its terminals are \(x_i,y_i,z_i\) with local numbers \(0,3,4\). Join \(y_i\) to \(x_{i+1}\) for indices modulo \(b\), and join \(z_i\) to \(z_{i+b/2}\) for \(0\le i<b/2\). All joining edges have distinct endpoints within each copy, so the resulting graph \(B\) is simple even for \(b=2\).

**Lemma 6.1.** The graph \(B\) is simple, connected, bridgeless and cubic.

**Proof.** Each copy is connected and bridgeless. For example, the cycles \((0,1,6,8,5)\), \((1,2,3,8,6)\), and \((4,6,8,5,7)\), together with \((0,1,2,7,5)\), cover all of its edges. On contracting the copies the joining edges form a cycle with a matching added, with a double edge for the cycle when \(b=2\). Removing any single joining edge leaves that graph connected. This proves that \(B\) is connected and bridgeless, and the three attachments at every copy make it cubic. \(\square\)

**Lemma 6.2.** The ring satisfies

\[
r(B)=\omega'(B)=\omega(B)=b. \tag{11}
\]

**Proof.** The graph \(Q\) is uncolourable, and every restriction of an even factor across its three terminals has a closed odd component. These two facts were proved in Section 1. They give \(r(B)\ge b\) and \(\omega'(B)\ge b\) by counting the disjoint copies. For resistance, note that a colouring after deletions restricts to a colouring of the internal edges of each copy minus the deleted ones, so every copy contains a deleted internal edge. Deleting a joining edge never substitutes for this, because the internal edges of a copy cannot be coloured whatever happens on its three attaching edges.

In each copy select the path \((0,1,2,3)\) and the pentagon \((4,6,8,5,7)\). Using the ring edges between the paths produces an even cycle of length \(4b\) and a 2-factor with exactly \(b\) odd cycles. Colour the complement of this 2-factor in colour 3 and alternate colours 1 and 2 on its cycles after deleting one edge from each pentagon. This proves \(r(B)=\omega'(B)=\omega(B)=b\). It also shows that any edge of one of the pentagons can be used for the join. \(\square\)

## 7. Proof of the characterization theorem

First prove necessity. Lukoťka and Mazák's lower bound gives

\[
r(G)\le\omega'(G).
\]

Allie's Theorem 1 states \(\omega'(G)<2r(G)\) for every snark. The number of odd components of a spanning factor has the parity of the vertex count, which is even in a cubic graph. Hence \(\omega'(G)\) is even and the strict inequality integrally strengthens to

\[
\omega'(G)\le2r(G)-2.
\]

If deleting a single edge from a cubic graph permits a proper three-edge-colouring, the same colour is missing at its two endpoints by parity of the incidence count of each colour. Restoring the edge in that colour extends the colouring, so a snark has resistance at least two. This establishes

\[
R\ge2,\qquad W\text{ even},\qquad R\le W\le2R-2.
\]

Now let \((R,W)\) satisfy those conditions and put

\[
a=W-R+2,\qquad b=2R-W. \tag{12}
\]

Then \(a\ge2\), and \(b\ge2\) is even. Let \(A\) be the upper-endpoint witness for \(a\) from Section 5 and let \(B\) be the ring witness for \(b\) from Section 6. Join them at the specified edges. Lemmas 4.2 and 4.4 give

\[
r(J)=a+b-2=R \tag{13}
\]

and

\[
\omega'(J)=\omega(J)=(2a-2)+b-2=W. \tag{14}
\]

Finally, apply the bipartite edge replacement of Section 3. It raises the girth to at least \(g\) while preserving these three exact values. This proves Theorem B. Allie's upper bound is used only for necessity; the constructed values are exact by the arguments above.

## 8. Ordinary oddness and colouring defect can grow independently

**Theorem C.** For every fixed \(R\ge3\), there are snarks with \(r=R\) and \(\omega'=2R-2\) whose ordinary oddness and girth exceed any two prescribed bounds.

**Proof.** This consequence uses Allie's 2019 examples of resistance three, weak oddness four, and unbounded ordinary oddness, as well as the upper-bound theorem in the 2026 paper.

Take an equality example \(A\) of resistance \(R-1\) from Section 2 and a resistance-three example \(B\) with arbitrarily large oddness. Choose a port from a minimum resistance deletion set in each graph. In either graph the chosen edge has a free colour at each endpoint in the colouring after deletions. These sets of free colours are disjoint, because a common free colour would restore the deleted edge. Hence we can relabel colours in one graph and give the two joining edges the corresponding distinct colours. Keep the other deletions. This gives a colouring of the join after \(r(A)+r(B)-2\) deletions. It is optimal. In any colouring of the join after deletions, the restriction to \(A\) colours all of its edges except its port and the internal deletions on its side, so there must be at least \(r(A)-1\) such internal deletions. The same holds for \(B\). Thus the join has resistance \(R\).

The port-restoration argument of Section 4 gives

\[
\omega'(A\mathbin{\oplus}B)\ge\omega'(A)+\omega'(B)-2=2R-2,
\qquad
\omega(A\mathbin{\oplus}B)\ge\omega(A)+\omega(B)-2.
\]

Here \(\oplus\) denotes the two-edge join just used. Indeed, an inactive join leaves an even factor on either side. An active join becomes an even factor on each side after restoring the respective port, which can create at most one odd component on each side. The same argument on 2-factors gives the second inequality. The 2026 upper bound and the evenness of weak oddness give equality in the first inequality. Apply the girth construction to this join. Since \(B\) can be chosen with arbitrarily large ordinary oddness, the resulting family proves the claim. \(\square\)

**Theorem D.** Colouring defect can be made arbitrarily large in either family.

**Proof.** Write \(\mu_3\) for the minimum number of edges left uncovered by three perfect matchings. The known bound \(\mu_3\ge\operatorname{girth}(G)/2\), also used in Karabáš–Máčajová–Nedela–Škoviera's work on colouring defect, follows by counting. For any triple of perfect matchings let \(m_i\) count edges used exactly \(i\) times, so \(m_0=m_2+2m_3\). The nonunit-multiplicity edges form a nonempty subgraph in a snark, and each vertex in that subgraph has degree at least two. It contains a cycle and has \(m_0+m_2+m_3\le2m_0\) edges. Thus increasing the required girth also increases the guaranteed defect. \(\square\)

## Appendix A. Finite certificates for the block and chain

The edge set of \(H\) in the fixed numbering is

```text
(0, 1), (0, 5), (0, 13), (1, 2), (1, 6), (2, 3), (2, 7), (3, 8),
(3, 27), (4, 6), (4, 7), (4, 18), (5, 7), (5, 8), (6, 8), (9, 10),
(9, 14), (9, 22), (10, 11), (10, 15), (11, 12), (11, 16), (12, 17),
(12, 27), (13, 15), (13, 16), (14, 16), (14, 17), (15, 17), (18, 19),
(18, 23), (19, 20), (19, 24), (20, 21), (20, 25), (21, 26), (21, 27),
(22, 24), (22, 25), (23, 25), (23, 26), (24, 26)
```

Its headerless graph6 string is

```text
[hAAPWU???_@?@_??A??Q?@W?AoO????C??@???G?_????O???Q???J???Ao_C?_
```

The rotation \(27\mapsto27\) and \(v\mapsto(v+9)\bmod27\) for \(v<27\) cyclically permutes the three fragments and sends \((19,20)\) to \((1,2)\).

### A.1. Four interface 2-factors

The following rows list complementary perfect matchings of \(H\). The factor is the complement of the matching. The key indicates whether the left port \(L=(1,2)\) and right port \(D=(19,20)\) belong to the resulting 2-factor.

`(False, False)`:

```text
(0, 13), (1, 2), (3, 8), (4, 6), (5, 7), (9, 10), (11, 12),
(14, 16), (15, 17), (18, 23), (19, 20), (21, 27), (22, 25), (24, 26)
```

`(False, True)`:

```text
(0, 5), (1, 2), (3, 27), (4, 7), (6, 8), (9, 22), (10, 11),
(12, 17), (13, 15), (14, 16), (18, 19), (20, 21), (23, 25), (24, 26)
```

`(True, False)`:

```text
(0, 1), (2, 3), (4, 18), (5, 7), (6, 8), (9, 10), (11, 16),
(12, 27), (13, 15), (14, 17), (19, 20), (21, 26), (22, 24), (23, 25)
```

`(True, True)`:

```text
(0, 1), (2, 3), (4, 18), (5, 7), (6, 8), (9, 10), (11, 16),
(12, 27), (13, 15), (14, 17), (19, 24), (20, 21), (22, 25), (23, 26)
```

### A.2. Cap and middle colourings

Colour \(0\) denotes a deleted edge; colours \(1,2,3\) are real colours. Edges are ordered lexicographically in the edge list above after removing the stated port edges.

For the cap, remove the right port \((19,20)\). The colours of the remaining 41 internal edges in that order are

```text
01232211312332312323301213132122312112313
```

The ordered colours at the two right-port endpoints \((19,20)\) are \((3,2)\).

For the middle block, remove the left port \((1,2)\) and the right port \((19,20)\). The colours of the remaining 40 internal edges in that order are

```text
1232312112331313223132321201123321213132
```

The ordered incoming colours at the two left-port endpoints \((1,2)\) are \((3,2)\), and the ordered outgoing colours at the two right-port endpoints \((19,20)\) are \((2,1)\).

The bundled `check/verify_sharpness.py` checks these certificates directly, enumerates all 48 perfect matchings of \(H\), composes the witnesses for all interface patterns for chain lengths \(1\le k\le8\), and checks a 616-vertex girth-six expansion using the Heawood graph.

## References

- I. Allie, *Weak oddness to resistance ratios in snarks*, `arXiv:2611.32276v1` (2026).
- M. A. Fiol, G. Mazzuoccolo, and E. Steffen, *Measures of edge-uncolorability of cubic graphs*, Electronic Journal of Combinatorics **25**(4) (2018), P4.54, doi:10.37236/6848.
- R. Lukoťka and J. Mazák, *Weak oddness as an approximation of oddness and resistance in cubic graphs*, Discrete Applied Mathematics **244** (2018), 223–226, doi:10.1016/j.dam.2018.02.021, `arXiv:1602.02949`.
- E. Steffen, *Classifications and characterizations of snarks*, Discrete Mathematics **188** (1998), 183–203, doi:10.1016/S0012-365X(97)00255-0.
- J. Karabáš, E. Máčajová, R. Nedela, and M. Škoviera, *Girth, oddness, and colouring defect of snarks*, Discrete Mathematics **345**(11) (2022), 113040, doi:10.1016/j.disc.2022.113040, `arXiv:2106.12205`.
- J. Karabáš, E. Máčajová, R. Nedela, and M. Škoviera, *Cubic graphs with colouring defect 3*, Electronic Journal of Combinatorics **31**(2) (2024), P2.6, doi:10.37236/12333, `arXiv:2308.13639`.
- L. Jin and E. Steffen, *Petersen cores and the oddness of cubic graphs*, Journal of Graph Theory **84**(2) (2017), 109–120, doi:10.1002/jgt.22014, `arXiv:1501.00860`.
- I. Allie, *Oddness to resistance ratios in cubic graphs*, Discrete Mathematics **342**(2) (2019), 387–392, doi:10.1016/j.disc.2018.10.014.
