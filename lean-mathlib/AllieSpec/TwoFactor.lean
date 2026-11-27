import AllieSpec.TwoFactor.Counting

/-! # `G_k` has a 2-factor with at most `2k + 2` odd components.
OWNER: Devin task `twofactor`. Statement fixed by the lead. -/

namespace AllieSpec

/-- Odd-component bound for the explicit transported witness.

This is the remaining component-classification obligation.  The graph, degree-two
proof, chain-support proof, edge label invariance, and explicit cycle paths are in
`AllieSpec/TwoFactor/`. -/
lemma graph_numOddComponents_le (k : ℕ) (hk : 1 ≤ k) :
    numOddComponents (TwoFactor.graph k) ≤ 2 * k + 2 :=
  TwoFactor.graph_numOddComponents_le_product hk

theorem chain_twoFactor (k : ℕ) (hk : 1 ≤ k) :
    ∃ H : SimpleGraph (Fin (28 * k)), IsTwoFactor (chainGraph k) H ∧
      numOddComponents H ≤ 2 * k + 2 := by
  refine ⟨TwoFactor.graph k, ⟨TwoFactor.graph_le_chain k, fun v ↦ TwoFactor.deg_graph (k := k) v⟩, ?_⟩
  exact graph_numOddComponents_le k hk

end AllieSpec
