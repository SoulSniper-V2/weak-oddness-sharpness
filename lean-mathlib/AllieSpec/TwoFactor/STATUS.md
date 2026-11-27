# TwoFactor status (complete)

## Build result

`lake build AllieSpec.TwoFactor` completed successfully.  The final counting `sorry` has been
removed; the source tree under `AllieSpec/TwoFactor.lean` and `AllieSpec/TwoFactor/` contains no
`sorry` and no `native_decide`.

`#print axioms AllieSpec.chain_twoFactor` output:

```text
'AllieSpec.chain_twoFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Thus the only axioms are the standard classical/kernel ones requested; in particular there is no
`sorryAx` and no custom axiom.

## Completed proof structure

- `AllieSpec/TwoFactor/Defs.lean`: explicit uniform product-coordinate witness data.
  The witness uses the middle-block pattern in every block, active joins, and the two real
  outer port edges.
- `AllieSpec/TwoFactor/Graph.lean`: neighbor-function graph, symmetry, irreflexivity,
  distinctness of the two neighbors, degree exactly 2 in product coordinates and after transport
  to `Fin (28*k)`.
- `AllieSpec/TwoFactor/Support.lean`: every internal, port, and join witness edge is a chain edge;
  hence `graph_le_chain : graph k ≤ chainGraph k`.
- `AllieSpec/TwoFactor/Components.lean`: labels are invariant across both neighbors; explicit
  long/short/left/right path chains and the two forward join adjacencies.
- `AllieSpec/TwoFactor/Counting.lean`: complete component classification and counting argument:
  1. every vertex is reachable to the canonical representative of its label fiber, using the
     explicit path chains and, for left-side join vertices, the crossing edge through the
     predecessor's right path;
  2. consequently vertices with the same label are in the same connected component, while
     adjacency label invariance gives the reverse inclusion;
  3. the component-label map is therefore injective on connected components;
  4. each join fiber is exactly the disjoint union of five right-port vertices in the predecessor
     block and five left-port vertices in the successor block, hence has ten vertices and is even;
  5. odd components therefore inject into `OddLabel k`, whose cardinality is `2*k+2`;
  6. the same injection is transported back from product coordinates through `graphIso`, whose
     component-support equivalence preserves support cardinality.

`AllieSpec/TwoFactor.lean` now proves `graph_numOddComponents_le` and therefore
`chain_twoFactor` without any remaining proof hole.

No files outside the permitted `AllieSpec/TwoFactor.lean` and `AllieSpec/TwoFactor/` namespace
were edited.
