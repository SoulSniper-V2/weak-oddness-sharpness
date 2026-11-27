import Mathlib

/-!
# Formal statement: Problem 1 of Allie, arXiv:2611.32276v1

Problem 1 asks: "Is the bound ω'(G) < 2r(G) asymptotically sharp?"

This file is the *specification*. It was written by the lead and must not be weakened.
Every definition follows the wording of Allie's paper (TeX line 92):

> Let G be a bridgeless cubic graph. If G is not 3-edge-colourable, we call it a snark.
> The resistance of G, denoted r(G), is the minimum number of edges which can be removed
> from G in order to render G 3-edge-colourable. The oddness of G, denoted ω(G), is the
> minimum number of odd components in any 2-factor of G. The weak oddness of G, denoted
> ω'(G), is the minimum number of odd components in any even factor of G.

Allie's convention (TeX line 99): "we use the simple convention of snarks as uncolourable
bridgeless cubic graphs, without concerning ourselves with connectivity or girth."

To keep the statement easy to audit, degrees and cardinalities use `Set.ncard`, and minima
are stated as two-sided predicates ("attained" plus "a lower bound for every competitor")
rather than through `sInf`.
-/

namespace AllieSpec

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The degree of `v` in `G`, as the cardinality of its neighbour set. -/
noncomputable def deg (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

/-- `G` is cubic: every vertex has degree 3. -/
def IsCubic (G : SimpleGraph V) : Prop := ∀ v, deg G v = 3

/-- `G` is bridgeless: deleting any single edge `uv` leaves `u` and `v` connected. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v

/-- A proper 3-edge-colouring exists: edges sharing an endpoint get different colours.
(The colouring is a function on all of `Sym2 V`; its values off the edge set are irrelevant.) -/
def EdgeColourable3 (H : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 3, ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- Allie's snark: a bridgeless cubic graph that is not 3-edge-colourable. -/
def IsSnark (G : SimpleGraph V) : Prop :=
  IsCubic G ∧ IsBridgeless G ∧ ¬ EdgeColourable3 G

/-- `r(G) = r`: deleting some `r` edges makes `G` 3-edge-colourable, and every edge set whose
deletion makes `G` 3-edge-colourable has at least `r` edges. -/
def IsResistance (G : SimpleGraph V) (r : ℕ) : Prop :=
  (∃ D : Set (Sym2 V), D ⊆ G.edgeSet ∧ D.ncard = r ∧ EdgeColourable3 (G.deleteEdges D)) ∧
  ∀ D : Set (Sym2 V), D ⊆ G.edgeSet → EdgeColourable3 (G.deleteEdges D) → r ≤ D.ncard

/-- The number of odd components of `H`: components whose vertex set has odd size.
Isolated vertices are components of size one, so they count as odd. -/
noncomputable def numOddComponents (H : SimpleGraph V) : ℕ :=
  Set.ncard {c : H.ConnectedComponent | Odd c.supp.ncard}

/-- An even factor of `G`: a spanning subgraph in which every vertex has even degree.
Degree 0 is allowed. -/
def IsEvenFactor (G H : SimpleGraph V) : Prop := H ≤ G ∧ ∀ v, Even (deg H v)

/-- A 2-factor of `G`: a spanning subgraph in which every vertex has degree 2. -/
def IsTwoFactor (G H : SimpleGraph V) : Prop := H ≤ G ∧ ∀ v, deg H v = 2

/-- `ω'(G) = w`: some even factor has exactly `w` odd components, and every even factor
has at least `w`. -/
def IsWeakOddness (G : SimpleGraph V) (w : ℕ) : Prop :=
  (∃ H, IsEvenFactor G H ∧ numOddComponents H = w) ∧
  ∀ H, IsEvenFactor G H → w ≤ numOddComponents H

/-- `ω(G) = o`: some 2-factor has exactly `o` odd components (odd cycles), and every
2-factor has at least `o`. -/
def IsOddness (G : SimpleGraph V) (o : ℕ) : Prop :=
  (∃ H, IsTwoFactor G H ∧ numOddComponents H = o) ∧
  ∀ H, IsTwoFactor G H → o ≤ numOddComponents H

/-- **Target theorem (answer to Allie's Problem 1).** For every `R ≥ 3` there is a finite
connected snark with resistance `R` and weak oddness = oddness = `2R − 2`. Hence
`ω'/r = 2 − 2/R → 2`, so the bound `ω' < 2r` is asymptotically sharp.
(The witness is the chain of `R − 2` copies of the 28-vertex Fiol–Mazzuoccolo–Steffen
block, but the statement is existential, so a reader need not check the construction.) -/
def Problem1Answer : Prop :=
  ∀ R : ℕ, 3 ≤ R → ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsSnark G ∧ G.Connected ∧ IsResistance G R ∧
    IsWeakOddness G (2 * R - 2) ∧ IsOddness G (2 * R - 2)

end AllieSpec
