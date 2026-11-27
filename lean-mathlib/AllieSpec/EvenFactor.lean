import AllieSpec.EvenFactor.ChainAssemble

/-! # Every even factor of `G_k` has at least `2k + 2` odd components.
OWNER: Devin task `evenfactor`. Statement fixed by the lead. -/

namespace AllieSpec

open SnarkOddness Connectivity GraphCore

/-- Chain-specific combinatorial lower bound in the legacy list-edge model.

This is the remaining hard sub-lemma.  Its intended proof is the fragment-plus-parity
block argument, using `chain_join_edges_both_or_none` at every interface. -/
theorem chain_oddRoots_lower (k : ℕ) (hk : 1 ≤ k)
    (H : SimpleGraph (Fin (28 * k))) [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    2 * k + 2 ≤
      (oddRoots (28 * k) (EvenFactor.graphEdges (28 * k) H)).length := by
  exact EvenFactor.chain_oddRoots_lower_counted hk hH

theorem chain_even_lower (k : ℕ) (hk : 1 ≤ k) :
    ∀ H : SimpleGraph (Fin (28 * k)), IsEvenFactor (chainGraph k) H →
      2 * k + 2 ≤ numOddComponents H := by
  intro H hH
  classical
  have hlower := chain_oddRoots_lower k hk H hH
  have hfit : ∀ e ∈ EvenFactor.graphEdges (28 * k) H, e.1 < 28 * k ∧ e.2 < 28 * k :=
    EvenFactor.graphEdges_fit (n := 28 * k) (G := H)
  have hedge : ∀ u v : Fin (28 * k),
      H.Adj u v ↔ ((u.1, v.1) ∈ EvenFactor.graphEdges (28 * k) H ∨
        (v.1, u.1) ∈ EvenFactor.graphEdges (28 * k) H) :=
    EvenFactor.graphEdges_edge_iff (n := 28 * k) (G := H)
  have hbridge := EvenFactor.oddRoots_length_le_numOddComponents
    (n := 28 * k) (G := H)
    (edges := EvenFactor.graphEdges (28 * k) H) hfit hedge
  exact le_trans hlower hbridge

end AllieSpec
