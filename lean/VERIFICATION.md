# Lean verification note: finite block costs and punctured-Petersen rings

Date: 2026-11-25  
Toolchain: `leanprover/lean4:v4.36.0` (core Lean only; no mathlib)

## Compiled finite block-cost statement

The principal compiled theorem is

```lean
SnarkOddness.finite_block_cost_table_semantic :
  SemanticExactCost endGraph activeNone 4 ∧
  SemanticExactCost endGraph activeRight 3 ∧
  SemanticExactCost middleGraph activeNone 4 ∧
  SemanticExactCost middleGraph activeRight 3 ∧
  SemanticExactCost middleGraph activeLeft 3 ∧
  SemanticExactCost middleGraph activeBoth 2
```

in `SnarkOddness/SemanticBoundaryTable.lean`.  The underlying executable-certificate form, `SnarkOddness.finite_block_cost_table`, is in `SnarkOddness/BlockCertificates.lean`.

Here `SemanticExactCost g active c` means both:

1. for every assignment `a`, if `Admissible g active a` then
   `c ≤ semanticClosedCost g active a`; and
2. there is an explicit admissible witness assignment with cost exactly `c`.

`Admissible` is the boundary-state degree restriction: active port endpoints
have internal degree 1, while every inactive vertex has internal degree 0 or 2.
The active vertices are `{19,20}` for the right interface, `{1,2}` for the left
interface, their union for state `11`, and none for state `00`/`0`.

The cost is the number of closed odd connected components disjoint from the
active vertices.  It is not merely an uninterpreted union-find score:
`Connectivity.componentLabels_iff` proves that the component-label algorithm
exactly represents the inductive undirected connectedness relation.  In
`SemanticBoundaryTable.lean`, `selectedFactorCost_connected` rewrites the
executable cost into `semanticClosedCost`, a count of odd self-labelled
connected components whose component contains no active vertex.

Thus the compiled finite table is exactly

| block | active interface state | exact minimum closed odd internal components |
|---|---:|---:|
| end | 0 | 4 |
| end | 1 | 3 |
| middle | 00 | 4 |
| middle | 01 | 3 |
| middle | 10 | 3 |
| middle | 11 | 2 |

matching `artifacts/family/family_block_certificates.json` and its
`table_summary`.

## New punctured-Petersen ring theorems

`SnarkOddness/RingResistance.lean` now contains an explicit partial-colouring
formalization of the punctured Petersen graph and the ring graphs.  Colours
`1,2,3` are real edge colours and colour `0` denotes a deleted edge.

The principal statements are:

```lean
RingResistance.punctured_petersen_uncolourable :
  proper fragment c = true →
  ∃ e ∈ fragment, c e = 0

RingResistance.zero_in_copy_of_proper_subset :
  proper es c = true →
  (∀ e ∈ fragmentAt (9*i), e ∈ es) →
  ∃ e ∈ fragmentAt (9*i), c e = 0
```

The second statement is the desired deletion-hitting principle: in any proper
partial 3-edge-colouring, every embedded shifted copy of the punctured
Petersen graph contains an internal zero/deleted edge.  It is instantiated for
every copy of the explicit rings `B₂`, `B₄`, and `B₆` by

```lean
RingResistance.zero_in_ring2_copy
RingResistance.zero_in_ring4_copy
RingResistance.zero_in_ring6_copy
```

The explicit flattened ring construction is `ringEdges b`: copy `i` occupies
vertices `9*i` through `9*i+8`, with local terminals `0,3,4`; the ring joins
`y_i` to `x_{i+1 mod b}` and joins opposite `z` terminals as in
`check_realizability.py`.  Kernel-checked finite structural facts include the
edge counts, absence of duplicate edges, cubicity, and vertex disjointness of
the copies:

```lean
ring2_edges_count : (ringEdges 2).length = 27
ring4_edges_count : (ringEdges 4).length = 54
ring6_edges_count : (ringEdges 6).length = 81
ring2_nodup / ring4_nodup / ring6_nodup
ring2_cubic / ring4_cubic / ring6_cubic
ring_copy_vertices_disjoint
```

Copy-counting gives the explicit partial-colouring lower bounds

```lean
RingResistance.ring2_resistance_lower :
  proper (ringEdges 2) c = true → 2 ≤ zeros (ringEdges 2) c
RingResistance.ring4_resistance_lower :
  proper (ringEdges 4) c = true → 4 ≤ zeros (ringEdges 4) c
RingResistance.ring6_resistance_lower :
  proper (ringEdges 6) c = true → 6 ≤ zeros (ringEdges 6) c
```

These are kernel-only theorems; see the axiom audit below.

## Proof architecture for the block-cost table

1. **Graph-independent enumeration completeness.**
   `SnarkOddness.enumeratePruned_block_lower` in `SnarkOddness/Enumerator.lean`
   proves that the binary pruned enumerator never prunes the branch of any
   admissible assignment.  Consequently the enumerated value is a lower bound
   on every admissible assignment.  This universally quantified completeness
   theorem is kernel-only.

2. **Semantic connected-component cost.**
   `SnarkOddness/SemanticCost.lean` defines the selected edge list and
   `selectedFactorCost`.  Its extensionality in edge assignments is proved, as
   required by the enumeration theorem.  The semantic component interpretation
   comes from `Connectivity.componentLabels_iff`,
   `FragmentOddness.closedCost_connected`, and
   `selectedFactorCost_connected`.

3. **Exact finite values and upper witnesses.**
   `SnarkOddness.all_finite_checks` packages, for each of the six boundary
   states, the enumerated minimum, Boolean witness admissibility, and witness
   cost.  `exactCost_of_enumeration_and_witness` combines each enumerated lower
   bound with the corresponding explicit witness to prove exactness.

4. **Artifact transcription guard.**
   `SnarkOddness/ArtifactTranscription.lean` decodes the graph6 string copied
   from the artifact and kernel-checks that its edge set is exactly the hard
   coded `hEdges` edge set: same membership, same length, and no duplicate
   edges.

5. **Kernel-only GF(2) affine-enumeration infrastructure.**
   `SnarkOddness/BitwiseParity.lean`, `AffineEnumeration.lean`, and
   `RowElimination.lean` now contain proved, graph-independent machinery for
   bitwise parity constraints, triangular affine bases, exact-cost affine
   checker soundness, and row-elimination certificates.  Their principal
   theorems include:

   ```lean
   affine_complete_of_elimination
   affine_cost_lower_bound
   eliminationCheck_sound
   checkAffineCost_sound
   ```

   This infrastructure is complete and kernel-only, but the concrete
   certificates needed to instantiate it for the six block boundary states have
   **not** yet been generated and connected.  In particular it does not yet
   remove the native trust axiom from the main table.

## Axiom and incomplete-proof audit

There are no occurrences of `sorry`, `admit`, or handwritten `axiom` in the
Lean sources under this directory.

The exact audit command run was

```sh
lake env lean -j 1 AxiomAudit.lean
```

and its full fresh output is saved in `AXIOM_AUDIT.txt`.  The most important
lines are:

```text
'SnarkOddness.finite_block_cost_table_semantic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 SnarkOddness.all_finite_checks._native.native_decide.ax_1_1]
'SnarkOddness.enumeratePruned_block_lower' depends on axioms: [propext, Quot.sound]
'SnarkOddness.RingResistance.ring6_resistance_lower' depends on axioms:
 [propext, Classical.choice, Quot.sound]
'SnarkOddness.affine_cost_lower_bound' depends on axioms: [propext, Quot.sound]
```

### Important trust caveat and status of the kernelization goal

The six-case block table is **not yet kernel-independent**.  `all_finite_checks`
is still discharged by one consolidated `native_decide`, introducing the
auto-generated trust axiom

```text
SnarkOddness.all_finite_checks._native.native_decide.ax_1_1
```

Consequently **none of the six exact finite block-cost cases has yet been
kernelized**.  Direct kernel evaluation of the semantic component cost was
tested and is the bottleneck: even one 28-vertex assignment takes roughly a
second or more in the kernel, so replaying 8192–16384 affine leaves per case is
not currently practical without a faster verified component-cost certificate.
The affine linear-algebra/certificate framework above is the partial progress
made toward that replacement, but the missing concrete leaf-cost certificates
are substantial future work.

The native trust axiom is not a handwritten custom axiom and remains the only
native-compilation axiom used by the finite table.  The new punctured-Petersen
ring theorems do not use it.

## Build check

A fresh library build after adding the ring and affine modules completed
successfully:

```text
Build completed successfully (44 jobs).
```

Individual theorem/audit elaboration commands were run with `-j 1` where the
Lean executable accepts a parallelism flag.

## Scope not claimed

This development proves the finite six-state block-cost table in explicit
connected-component language, modulo the one native finite-evaluation trust
axiom documented above.  It also proves kernel-only punctured-Petersen deletion
hitting and copy-count lower bounds for the explicit rings `B₂`, `B₄`, and `B₆`.
It does not yet assemble the infinite-chain dynamic-programming theorem, does
not yet prove the abstract two-edge-join resistance formula, and does not yet
remove the native finite computation from the six-state block table.
