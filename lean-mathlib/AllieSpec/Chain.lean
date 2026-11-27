import AllieSpec.Spec

/-!
# The witness family `G_k` (lead-written; do not edit)

`G_k` is the chain of `k` copies of the 28-vertex Fiol–Mazzuoccolo–Steffen block `H`.
Block `j` (`0 ≤ j < k`) occupies vertex labels `28j, …, 28j + 27`; write `loc v = v % 28` and
`blk v = v / 28`.

* Inside block `j`, the edges are those of `H` (`hEdges`), except that the *left port* edge
  `(1, 2)` is removed when `j > 0` and the *right port* edge `(19, 20)` is removed when
  `j < k − 1`.
* For each `j < k − 1` there are two *join edges*: `28j+19 — 28(j+1)+1` and
  `28j+20 — 28(j+1)+2`.

So `G_1 = H`, and `G_k` is cubic with `28k` vertices. Because `Problem1Answer` is existential,
this definition does not have to be audited for faithfulness. It only has to make the bridge
lemmas true, which the proofs then establish.

The definition was checked in Python against the chain built by `SnarkOddness.BlockGeometry.blocks`
(identical edge sets for `k ≤ 5`). For `k = 1, 2` it is isomorphic to `witness/R3_chain1.edges` and
`witness/R4_chain2.edges`.
-/

namespace AllieSpec

/-- Edge list of the 28-vertex block `H` (`artifacts/family/H28.g6`), each edge `(a, b)` with
`a < b`. Identical to `SnarkOddness.hEdges`. As a set, it is three copies of the punctured Petersen
fragment at offsets `0, 9, 18`, plus `(0,13), (9,22), (4,18), (3,27), (12,27), (21,27)`. -/
def hEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (0, 13), (1, 2), (1, 6), (2, 3), (2, 7),
   (3, 8), (3, 27), (4, 6), (4, 7), (4, 18), (5, 7), (5, 8),
   (6, 8), (9, 10), (9, 14), (9, 22), (10, 11), (10, 15),
   (11, 12), (11, 16), (12, 17), (12, 27), (13, 15), (13, 16),
   (14, 16), (14, 17), (15, 17), (18, 19), (18, 23), (19, 20),
   (19, 24), (20, 21), (20, 25), (21, 26), (21, 27), (22, 24),
   (22, 25), (23, 25), (23, 26), (24, 26)]

/-- One-directional edge relation of `G_k` on natural-number labels. -/
def chainRel (k u v : ℕ) : Prop :=
  (u / 28 = v / 28 ∧ (u % 28, v % 28) ∈ hEdges ∧
      ¬ ((u % 28, v % 28) = (1, 2) ∧ 0 < u / 28) ∧
      ¬ ((u % 28, v % 28) = (19, 20) ∧ u / 28 + 1 < k)) ∨
  (v / 28 = u / 28 + 1 ∧ ((u % 28 = 19 ∧ v % 28 = 1) ∨ (u % 28 = 20 ∧ v % 28 = 2)))

instance (k u v : ℕ) : Decidable (chainRel k u v) := by
  unfold chainRel; infer_instance

/-- The chain `G_k`, a simple graph on `Fin (28 * k)`. -/
def chainGraph (k : ℕ) : SimpleGraph (Fin (28 * k)) :=
  SimpleGraph.fromRel fun u v => chainRel k u.val v.val

theorem chainGraph_adj (k : ℕ) (u v : Fin (28 * k)) :
    (chainGraph k).Adj u v ↔ u ≠ v ∧ (chainRel k u.val v.val ∨ chainRel k v.val u.val) :=
  SimpleGraph.fromRel_adj _ _ _

instance (k : ℕ) : DecidableRel (chainGraph k).Adj := fun u v =>
  decidable_of_iff _ (chainGraph_adj k u v).symm

end AllieSpec
