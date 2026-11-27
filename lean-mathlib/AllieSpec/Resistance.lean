import AllieSpec.Resistance.Lower
import AllieSpec.Resistance.Upper

/-! # `r(G_k) = k + 2`. OWNER: Devin task `resistance`. Statement fixed by the lead. -/

namespace AllieSpec

theorem chain_resistance (k : ℕ) (hk : 1 ≤ k) : IsResistance (chainGraph k) (k + 2) := by
  obtain ⟨D, hsub, hle, hcol⟩ := ResistanceProof.chain_resistance_certificate k hk
  have hge : k + 2 ≤ D.ncard := ResistanceProof.chain_resistance_lower k hk D hsub hcol
  exact ⟨⟨D, hsub, le_antisymm hle hge, hcol⟩,
    ResistanceProof.chain_resistance_lower k hk⟩

#print axioms chain_resistance

end AllieSpec
