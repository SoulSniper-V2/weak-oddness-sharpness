import AllieSpec.TwoFactor.Graph

namespace AllieSpec
namespace TwoFactor

lemma mod_block (l : Fin 28) (j : Fin k) : (l.val + 28 * j.val) % 28 = l.val := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.isLt]

lemma div_block (l : Fin 28) (j : Fin k) : (l.val + 28 * j.val) / 28 = j.val := by
  rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 28), Nat.div_eq_of_lt l.isLt, zero_add]

/-- A same-block edge of the chain, in the orientation used by `hEdges`. -/
lemma chainRel_sameBlock {k : ℕ} (j : Fin k) (a b : Fin 28)
    (hmem : (a.val, b.val) ∈ hEdges)
    (h12 : (a.val, b.val) ≠ (1, 2))
    (h1920 : (a.val, b.val) ≠ (19, 20)) :
    chainRel k (a.val + 28 * j.val) (b.val + 28 * j.val) := by
  left
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_block a j, div_block b j]
  · rw [mod_block a j, mod_block b j]
    exact hmem
  · intro hbad
    apply h12
    have hp := hbad.1
    simpa [mod_block a j, mod_block b j] using hp
  · intro hbad
    apply h1920
    have hp := hbad.1
    simpa [mod_block a j, mod_block b j] using hp

lemma internal1_valid (l : Fin 28) :
    (((l.val, (baseN1 l).val) ∈ hEdges ∧
        (l.val, (baseN1 l).val) ≠ (1, 2) ∧ (l.val, (baseN1 l).val) ≠ (19, 20)) ∨
      (((baseN1 l).val, l.val) ∈ hEdges ∧
        ((baseN1 l).val, l.val) ≠ (1, 2) ∧ ((baseN1 l).val, l.val) ≠ (19, 20))) := by
  fin_cases l <;> decide

lemma internal2_valid (l : Fin 28)
    (h1 : l ≠ 1) (h2 : l ≠ 2) (h19 : l ≠ 19) (h20 : l ≠ 20) :
    (((l.val, (baseN2 l).val) ∈ hEdges ∧
        (l.val, (baseN2 l).val) ≠ (1, 2) ∧ (l.val, (baseN2 l).val) ≠ (19, 20)) ∨
      (((baseN2 l).val, l.val) ∈ hEdges ∧
        ((baseN2 l).val, l.val) ≠ (1, 2) ∧ ((baseN2 l).val, l.val) ≠ (19, 20))) := by
  fin_cases l <;> first | contradiction | decide

lemma chain_adj_of_chainRel_left {k : ℕ} (x y : TFV k)
    (hrel : chainRel k ((blockEquiv k x).val) ((blockEquiv k y).val)) (hne : x ≠ y) :
    (chainGraph k).Adj (blockEquiv k x) (blockEquiv k y) := by
  rw [chainGraph_adj]
  exact ⟨(blockEquiv k).injective.ne hne, Or.inl hrel⟩

lemma chain_adj_of_chainRel_right {k : ℕ} (x y : TFV k)
    (hrel : chainRel k ((blockEquiv k y).val) ((blockEquiv k x).val)) (hne : x ≠ y) :
    (chainGraph k).Adj (blockEquiv k x) (blockEquiv k y) := by
  rw [chainGraph_adj]
  exact ⟨(blockEquiv k).injective.ne hne, Or.inr hrel⟩

lemma chainGraph_neighborA_adj {k : ℕ} (x : TFV k) :
    (chainGraph k).Adj (blockEquiv k x) (blockEquiv k (neighborA x)) := by
  rcases x with ⟨j, l⟩
  have hne : (j, l) ≠ (j, baseN1 l) := (neighborA_ne_self (j, l)).symm
  have hval := internal1_valid l
  change (chainGraph k).Adj (blockEquiv k (j, l)) (blockEquiv k (j, baseN1 l))
  rcases hval with ⟨hmem, h12, h1920⟩ | ⟨hmem, h12, h1920⟩
  · apply chain_adj_of_chainRel_left (j, l) (j, baseN1 l) _ hne
    change chainRel k (l.val + 28 * j.val) ((baseN1 l).val + 28 * j.val)
    exact chainRel_sameBlock j l (baseN1 l) hmem h12 h1920
  · apply chain_adj_of_chainRel_right (j, l) (j, baseN1 l) _ hne
    change chainRel k ((baseN1 l).val + 28 * j.val) (l.val + 28 * j.val)
    exact chainRel_sameBlock j (baseN1 l) l hmem h12 h1920

lemma chainRel_join19 {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    chainRel k ((19 : Fin 28).val + 28 * j.val)
      ((1 : Fin 28).val + 28 * (succFin j hj).val) := by
  right
  refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [div_block (1 : Fin 28) (succFin j hj), div_block (19 : Fin 28) j]
    simp [succFin]
  · rw [mod_block (19 : Fin 28) j]
    norm_num
  · rw [mod_block (1 : Fin 28) (succFin j hj)]
    norm_num

lemma chainRel_join20 {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    chainRel k ((20 : Fin 28).val + 28 * j.val)
      ((2 : Fin 28).val + 28 * (succFin j hj).val) := by
  right
  refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [div_block (2 : Fin 28) (succFin j hj), div_block (20 : Fin 28) j]
    simp [succFin]
  · rw [mod_block (20 : Fin 28) j]
    norm_num
  · rw [mod_block (2 : Fin 28) (succFin j hj)]
    norm_num

lemma chainRel_left_end12 {k : ℕ} (j : Fin k) (hj : j.val = 0) :
    chainRel k ((1 : Fin 28).val + 28 * j.val) ((2 : Fin 28).val + 28 * j.val) := by
  left
  refine ⟨?_, by rw [mod_block (1 : Fin 28) j, mod_block (2 : Fin 28) j]; decide, ?_, ?_⟩
  · rw [div_block (1 : Fin 28) j, div_block (2 : Fin 28) j]
  · intro hbad
    have hpos := hbad.2
    rw [div_block (1 : Fin 28) j, hj] at hpos
    omega
  · intro hbad
    have hp := hbad.1
    rw [mod_block (1 : Fin 28) j, mod_block (2 : Fin 28) j] at hp
    norm_num at hp

lemma chainRel_right_end1920 {k : ℕ} (j : Fin k) (hj : j.val + 1 = k) :
    chainRel k ((19 : Fin 28).val + 28 * j.val) ((20 : Fin 28).val + 28 * j.val) := by
  left
  refine ⟨?_, by rw [mod_block (19 : Fin 28) j, mod_block (20 : Fin 28) j]; decide, ?_, ?_⟩
  · rw [div_block (19 : Fin 28) j, div_block (20 : Fin 28) j]
  · intro hbad
    have hp := hbad.1
    rw [mod_block (19 : Fin 28) j, mod_block (20 : Fin 28) j] at hp
    norm_num at hp
  · intro hbad
    have hlt := hbad.2
    rw [div_block (19 : Fin 28) j] at hlt
    omega

lemma chainGraph_baseN2_adj {k : ℕ} (j : Fin k) (l : Fin 28)
    (h1 : l ≠ 1) (h2 : l ≠ 2) (h19 : l ≠ 19) (h20 : l ≠ 20) :
    (chainGraph k).Adj (blockEquiv k (j, l)) (blockEquiv k (j, baseN2 l)) := by
  have hne : (j, l) ≠ (j, baseN2 l) := by
    have hb : neighborB (j, l) = (j, baseN2 l) := by simp [neighborB, h1, h2, h19, h20]
    rw [← hb]
    exact (neighborB_ne_self (j, l)).symm
  have hval := internal2_valid l h1 h2 h19 h20
  rcases hval with ⟨hmem, h12, h1920⟩ | ⟨hmem, h12, h1920⟩
  · apply chain_adj_of_chainRel_left (j, l) (j, baseN2 l) _ hne
    change chainRel k (l.val + 28 * j.val) ((baseN2 l).val + 28 * j.val)
    exact chainRel_sameBlock j l (baseN2 l) hmem h12 h1920
  · apply chain_adj_of_chainRel_right (j, l) (j, baseN2 l) _ hne
    change chainRel k ((baseN2 l).val + 28 * j.val) (l.val + 28 * j.val)
    exact chainRel_sameBlock j (baseN2 l) l hmem h12 h1920

lemma succFin_pred_eq {k : ℕ} (j : Fin k) (hj : j.val ≠ 0)
    (hp : (predFin j hj).val + 1 < k) :
    succFin (predFin j hj) hp = j := by
  apply Fin.ext
  simp [succFin, predFin]
  omega

lemma predFin_succ_eq {k : ℕ} (j : Fin k) (hj : j.val + 1 < k)
    (hz : (succFin j hj).val ≠ 0) :
    predFin (succFin j hj) hz = j := by
  apply Fin.ext
  simp [succFin, predFin]

lemma chainGraph_left1_adj {k : ℕ} (j : Fin k) :
    (chainGraph k).Adj (blockEquiv k (j, (1 : Fin 28)))
      (blockEquiv k (neighborB (j, (1 : Fin 28)))) := by
  have hne : (j, (1 : Fin 28)) ≠ neighborB (j, (1 : Fin 28)) :=
    (neighborB_ne_self (j, (1 : Fin 28))).symm
  by_cases hj : j.val = 0
  · have hb : neighborB (j, (1 : Fin 28)) = (j, (2 : Fin 28)) := by
      simp [neighborB, leftOther1, hj]
    rw [hb]
    apply chain_adj_of_chainRel_left (j, (1 : Fin 28)) (j, (2 : Fin 28)) _ (by simpa [hb] using hne)
    change chainRel k ((1 : Fin 28).val + 28 * j.val) ((2 : Fin 28).val + 28 * j.val)
    exact chainRel_left_end12 j hj
  · have hb : neighborB (j, (1 : Fin 28)) = (predFin j hj, (19 : Fin 28)) := by
      simp [neighborB, leftOther1, hj]
    rw [hb]
    apply chain_adj_of_chainRel_right (j, (1 : Fin 28)) (predFin j hj, (19 : Fin 28)) _
      (by simpa [hb] using hne)
    have hp : (predFin j hj).val + 1 < k := by
      have hjlt := j.isLt
      simp [predFin]
      omega
    have hrel := chainRel_join19 (predFin j hj) hp
    rw [succFin_pred_eq j hj hp] at hrel
    change chainRel k ((19 : Fin 28).val + 28 * (predFin j hj).val)
      ((1 : Fin 28).val + 28 * j.val)
    exact hrel

lemma chainGraph_left2_adj {k : ℕ} (j : Fin k) :
    (chainGraph k).Adj (blockEquiv k (j, (2 : Fin 28)))
      (blockEquiv k (neighborB (j, (2 : Fin 28)))) := by
  have hne : (j, (2 : Fin 28)) ≠ neighborB (j, (2 : Fin 28)) :=
    (neighborB_ne_self (j, (2 : Fin 28))).symm
  by_cases hj : j.val = 0
  · have hb : neighborB (j, (2 : Fin 28)) = (j, (1 : Fin 28)) := by
      simp [neighborB, leftOther2, hj]
    rw [hb]
    apply chain_adj_of_chainRel_right (j, (2 : Fin 28)) (j, (1 : Fin 28)) _ (by simpa [hb] using hne)
    change chainRel k ((1 : Fin 28).val + 28 * j.val) ((2 : Fin 28).val + 28 * j.val)
    exact chainRel_left_end12 j hj
  · have hb : neighborB (j, (2 : Fin 28)) = (predFin j hj, (20 : Fin 28)) := by
      simp [neighborB, leftOther2, hj]
    rw [hb]
    apply chain_adj_of_chainRel_right (j, (2 : Fin 28)) (predFin j hj, (20 : Fin 28)) _
      (by simpa [hb] using hne)
    have hp : (predFin j hj).val + 1 < k := by
      have hjlt := j.isLt
      simp [predFin]
      omega
    have hrel := chainRel_join20 (predFin j hj) hp
    rw [succFin_pred_eq j hj hp] at hrel
    change chainRel k ((20 : Fin 28).val + 28 * (predFin j hj).val)
      ((2 : Fin 28).val + 28 * j.val)
    exact hrel

lemma chainGraph_right19_adj {k : ℕ} (j : Fin k) :
    (chainGraph k).Adj (blockEquiv k (j, (19 : Fin 28)))
      (blockEquiv k (neighborB (j, (19 : Fin 28)))) := by
  have hne : (j, (19 : Fin 28)) ≠ neighborB (j, (19 : Fin 28)) :=
    (neighborB_ne_self (j, (19 : Fin 28))).symm
  by_cases hj : j.val + 1 = k
  · have hb : neighborB (j, (19 : Fin 28)) = (j, (20 : Fin 28)) := by
      simp [neighborB, rightOther19, hj]
    rw [hb]
    apply chain_adj_of_chainRel_left (j, (19 : Fin 28)) (j, (20 : Fin 28)) _ (by simpa [hb] using hne)
    change chainRel k ((19 : Fin 28).val + 28 * j.val) ((20 : Fin 28).val + 28 * j.val)
    exact chainRel_right_end1920 j hj
  · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
    have hb : neighborB (j, (19 : Fin 28)) = (succFin j hjlt, (1 : Fin 28)) := by
      simp [neighborB, rightOther19, hj]
    rw [hb]
    apply chain_adj_of_chainRel_left (j, (19 : Fin 28)) (succFin j hjlt, (1 : Fin 28)) _
      (by simpa [hb] using hne)
    change chainRel k ((19 : Fin 28).val + 28 * j.val)
      ((1 : Fin 28).val + 28 * (succFin j hjlt).val)
    exact chainRel_join19 j hjlt

lemma chainGraph_right20_adj {k : ℕ} (j : Fin k) :
    (chainGraph k).Adj (blockEquiv k (j, (20 : Fin 28)))
      (blockEquiv k (neighborB (j, (20 : Fin 28)))) := by
  have hne : (j, (20 : Fin 28)) ≠ neighborB (j, (20 : Fin 28)) :=
    (neighborB_ne_self (j, (20 : Fin 28))).symm
  by_cases hj : j.val + 1 = k
  · have hb : neighborB (j, (20 : Fin 28)) = (j, (19 : Fin 28)) := by
      simp [neighborB, rightOther20, hj]
    rw [hb]
    apply chain_adj_of_chainRel_right (j, (20 : Fin 28)) (j, (19 : Fin 28)) _ (by simpa [hb] using hne)
    change chainRel k ((19 : Fin 28).val + 28 * j.val) ((20 : Fin 28).val + 28 * j.val)
    exact chainRel_right_end1920 j hj
  · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
    have hb : neighborB (j, (20 : Fin 28)) = (succFin j hjlt, (2 : Fin 28)) := by
      simp [neighborB, rightOther20, hj]
    rw [hb]
    apply chain_adj_of_chainRel_left (j, (20 : Fin 28)) (succFin j hjlt, (2 : Fin 28)) _
      (by simpa [hb] using hne)
    change chainRel k ((20 : Fin 28).val + 28 * j.val)
      ((2 : Fin 28).val + 28 * (succFin j hjlt).val)
    exact chainRel_join20 j hjlt

lemma chainGraph_neighborB_adj {k : ℕ} (x : TFV k) :
    (chainGraph k).Adj (blockEquiv k x) (blockEquiv k (neighborB x)) := by
  rcases x with ⟨j, l⟩
  by_cases h1 : l = 1
  · subst l
    exact chainGraph_left1_adj j
  by_cases h2 : l = 2
  · subst l
    exact chainGraph_left2_adj j
  by_cases h19 : l = 19
  · subst l
    exact chainGraph_right19_adj j
  by_cases h20 : l = 20
  · subst l
    exact chainGraph_right20_adj j
  have hb : neighborB (j, l) = (j, baseN2 l) := by
    simp [neighborB, h1, h2, h19, h20]
  rw [hb]
  exact chainGraph_baseN2_adj j l h1 h2 h19 h20

lemma graph_le_chain (k : ℕ) : graph k ≤ chainGraph k := by
  intro u v huv
  change ((graph0 k).map (blockEquiv k).toEmbedding).Adj u v at huv
  rw [SimpleGraph.map_adj] at huv
  obtain ⟨x, y, hxy, hx, hy⟩ := huv
  subst u
  subst v
  rcases hxy with rfl | rfl
  · exact chainGraph_neighborA_adj x
  · exact chainGraph_neighborB_adj x

end TwoFactor
end AllieSpec
