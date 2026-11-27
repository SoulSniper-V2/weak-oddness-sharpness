# EvenFactor bridge status (complete)

Task: prove `chain_even_lower` without changing its statement, using kernel-only fragment and cut-parity certificates.

## Current compilation state

`lake build AllieSpec.EvenFactor` succeeds.  There is no `sorry` in `AllieSpec/EvenFactor.lean` or in any `.lean` file under `AllieSpec/EvenFactor/`.

Final verification:

```text
'AllieSpec.chain_even_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllieSpec.chain_oddRoots_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is exactly the accepted axiom state.

## Completed proof architecture

1. `EvenFactor/ListModel.lean`
   - canonical finite edge lists;
   - list connectivity versus `SimpleGraph.Reachable`;
   - final bridge `oddRoots_length_le_numOddComponents`.

2. `EvenFactor/GraphEdges.lean`
   - canonical edge list `graphEdges n G`;
   - exact adjacency/membership characterization;
   - degree conversion `graphEdges_cutDegree_eq_degree` and parity consequence `graphEdges_cutDegree_even`.

3. `EvenFactor/ChainCut.lean`
   - block-boundary crossing classification;
   - `chain_join_edges_both_or_none`: at each internal interface, either both join edges or neither join edge of the even factor is present.

4. `EvenFactor/ListFacts.lean`
   - edge-set invariance of connectivity, component sizes, and odd components;
   - odd-root count invariance under an undirected edge-set presentation change:
     `oddRoots_length_le_of_edgeSet_eq` and `oddRoots_length_of_edgeSet_eq`;
   - strengthened restoration theorem `stableRestoredRoots_spec`, producing pairwise disconnected odd representatives of the unrestored graph which avoid both endpoints of every restored edge.

5. `EvenFactor/FragmentBlock.lean`
   - finite geometry of the three shifted fragments in the 28-vertex block;
   - symbolic admissibility of all three fragment terminal states for an even block selection;
   - transport theorem `fragment_component_in_block`;
   - block theorem `hEdges_even_oddRoots_four`: every even-degree selection from `hEdges` has at least four odd list-components.

6. `EvenFactor/ChainRestore.lean`
   - local selection pullback `chainBlockSelect`;
   - left/right active-interface predicates;
   - the at-most-two restored port edges `addedPortEdges`;
   - edge-set equality `restoredBlock_edgeSet_eq`;
   - `stable_representatives_unrestored_block`: if the restored block is locally even, there are stable pairwise disconnected odd representatives of the unrestored block whose length plus the number of restored port edges is at least four.

7. `EvenFactor/ChainBlockEven.lean`
   - `restoredBlock_even_degree`: every virtually restored block is locally even.
   - The proof classifies the three possible chain neighbors at every local vertex.  At an inactive interface neither the crossing edge nor the virtual port edge contributes; at an active interface the crossing edge is exactly replaced by the corresponding virtual port edge.
   - `chainBlockSelect_eq_adj` and its Boolean corollaries relate the pulled-back local selection to canonical global edge-list membership/adjacency.

8. `EvenFactor/ChainTransport.lean`
   - block vertex intervals as permutations of shifted local ranges;
   - completeness of internal global edges for the shifted unrestored block;
   - crossing-edge classification into the appropriate join edges;
   - `stable_edge_away_from_shifted_component`: any global edge absent from the shifted unrestored block is away from a stable component;
   - `stable_block_component_in_chain`: every stable local odd representative shifts to an odd component of the full chain factor, with unchanged connectivity and closure inside its block.

9. `EvenFactor/ChainAssemble.lean`
   - `blockStableReps_spec`: instantiates stable restoration at every block using `restoredBlock_even_degree`;
   - `chainStableRepresentatives_spec`: concatenated shifted representatives are pairwise disconnected and odd in the full chain edge list;
   - representative-length summation and the interface bound `addedPortEdges_sum_le`;
   - `chain_oddRoots_lower_counted`: the assembled lower bound `2*k + 2 ≤ (oddRoots (28*k) (graphEdges (28*k) H)).length`.

10. `AllieSpec/EvenFactor.lean`
   - `chain_oddRoots_lower` is now proved by `chain_oddRoots_lower_counted`;
   - `chain_even_lower` composes that list-model lower bound with the already existing simple-graph bridge.

## Counting note

The formal interface estimate is the sufficient bound

```text
Σ_j (addedPortEdges k E j).length ≤ 2*(k-1)
```

proved by separately bounding possible left-active and right-active positions.  Combined with the block inequalities

```text
4 ≤ reps_j.length + (addedPortEdges k E j).length
```

and disjointness/oddness of the concatenated shifted representatives, this gives

```text
4k ≤ (oddRoots (28*k) E).length + 2*(k-1),
```

hence `2k+2 ≤ (oddRoots (28*k) E).length` for `1 ≤ k`.

## Forbidden/completed checks

No use was made of `SnarkOddness.all_finite_checks`, `native_decide`, or large-block/affine kernel enumeration in the EvenFactor proof files.  Experimental scratch files were removed.  `AllieSpec/Spec.lean`, `AllieSpec/Chain.lean`, `Main.lean`, and modules outside the permitted implementation area were not edited.
