import AllieSpec.Basic
import AllieSpec.Resistance
import AllieSpec.EvenFactor
import AllieSpec.TwoFactor

/-! # Assembly (lead-written; do not edit): the answer to Allie's Problem 1. -/

namespace AllieSpec

theorem IsTwoFactor.isEvenFactor {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (h : IsTwoFactor G H) : IsEvenFactor G H :=
  ⟨h.1, fun v => by rw [h.2 v]; exact even_two⟩

/-- **Main theorem.** For every `R ≥ 3` there is a connected snark `G` with `r(G) = R` and
`ω'(G) = ω(G) = 2R − 2`. So `ω'/r → 2`, and the bound `ω' < 2r` is asymptotically sharp. -/
theorem problem1_answer : Problem1Answer := by
  intro R hR
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 2 := ⟨R - 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hW : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  rw [hW]
  have hres := chain_resistance k hk
  obtain ⟨H, hH, hodd⟩ := chain_twoFactor k hk
  have hlow := chain_even_lower k hk
  have heq : numOddComponents H = 2 * k + 2 := le_antisymm hodd (hlow H hH.isEvenFactor)
  refine ⟨28 * k, chainGraph k, ⟨chain_cubic k hk, chain_bridgeless k hk, ?_⟩,
    chain_connected k hk, hres, ⟨⟨H, hH.isEvenFactor, heq⟩, hlow⟩,
    ⟨⟨H, hH, heq⟩, fun H' hH' => hlow H' hH'.isEvenFactor⟩⟩
  intro hcol
  have h0 := hres.2 ∅ (Set.empty_subset _) (by simpa using hcol)
  simp at h0

end AllieSpec
