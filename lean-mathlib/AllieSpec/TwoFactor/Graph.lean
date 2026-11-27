import AllieSpec.TwoFactor.Defs

namespace AllieSpec
namespace TwoFactor

lemma rightOther19_pred_inverse {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    rightOther19 (predFin j hj) = (j, (1 : Fin 28)) := by
  have hnot : ¬ (predFin j hj).val + 1 = k := by
    have hjlt := j.isLt
    simp [predFin]
    omega
  rw [rightOther19, dif_neg hnot]
  congr 1
  apply Fin.ext
  simp [succFin, predFin]
  omega

lemma rightOther20_pred_inverse {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    rightOther20 (predFin j hj) = (j, (2 : Fin 28)) := by
  have hnot : ¬ (predFin j hj).val + 1 = k := by
    have hjlt := j.isLt
    simp [predFin]
    omega
  rw [rightOther20, dif_neg hnot]
  congr 1
  apply Fin.ext
  simp [succFin, predFin]
  omega

lemma leftOther1_succ_inverse {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    leftOther1 (succFin j hj) = (j, (19 : Fin 28)) := by
  have hz : ¬ (succFin j hj).val = 0 := by simp [succFin]
  rw [leftOther1, dif_neg hz]
  congr 1

lemma leftOther2_succ_inverse {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    leftOther2 (succFin j hj) = (j, (20 : Fin 28)) := by
  have hz : ¬ (succFin j hj).val = 0 := by simp [succFin]
  rw [leftOther2, dif_neg hz]
  congr 1

/-- The first-neighbor function is inverse to one of the two neighbors of its image. -/
lemma reverse_A {k : ℕ} (x : TFV k) :
    x = neighborA (neighborA x) ∨ x = neighborB (neighborA x) := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, neighborB, baseN1, baseN2]

lemma reverse_B_left1 {k : ℕ} (j : Fin k) :
    (j, (1 : Fin 28)) = neighborA (neighborB (j, (1 : Fin 28))) ∨
      (j, (1 : Fin 28)) = neighborB (neighborB (j, (1 : Fin 28))) := by
  by_cases hj : j.val = 0
  · right
    simp [neighborB, leftOther1, leftOther2, hj]
  · right
    have h1 : neighborB (j, (1 : Fin 28)) = (predFin j hj, (19 : Fin 28)) := by
      simp [neighborB, leftOther1, hj]
    rw [h1]
    rw [show neighborB (predFin j hj, (19 : Fin 28)) = rightOther19 (predFin j hj) by rfl]
    exact (rightOther19_pred_inverse j hj).symm

lemma reverse_B_left2 {k : ℕ} (j : Fin k) :
    (j, (2 : Fin 28)) = neighborA (neighborB (j, (2 : Fin 28))) ∨
      (j, (2 : Fin 28)) = neighborB (neighborB (j, (2 : Fin 28))) := by
  by_cases hj : j.val = 0
  · right
    simp [neighborB, leftOther1, leftOther2, hj]
  · right
    have h1 : neighborB (j, (2 : Fin 28)) = (predFin j hj, (20 : Fin 28)) := by
      simp [neighborB, leftOther2, hj]
    rw [h1]
    rw [show neighborB (predFin j hj, (20 : Fin 28)) = rightOther20 (predFin j hj) by rfl]
    exact (rightOther20_pred_inverse j hj).symm

lemma reverse_B_right19 {k : ℕ} (j : Fin k) :
    (j, (19 : Fin 28)) = neighborA (neighborB (j, (19 : Fin 28))) ∨
      (j, (19 : Fin 28)) = neighborB (neighborB (j, (19 : Fin 28))) := by
  by_cases hj : j.val + 1 = k
  · right
    simp [neighborB, rightOther19, rightOther20, hj]
  · right
    have hjlt : j.val + 1 < k := by
      have hjbound := j.isLt
      omega
    have h1 : neighborB (j, (19 : Fin 28)) = (succFin j hjlt, (1 : Fin 28)) := by
      simp [neighborB, rightOther19, hj]
    rw [h1]
    rw [show neighborB (succFin j hjlt, (1 : Fin 28)) = leftOther1 (succFin j hjlt) by rfl]
    exact (leftOther1_succ_inverse j hjlt).symm

lemma reverse_B_right20 {k : ℕ} (j : Fin k) :
    (j, (20 : Fin 28)) = neighborA (neighborB (j, (20 : Fin 28))) ∨
      (j, (20 : Fin 28)) = neighborB (neighborB (j, (20 : Fin 28))) := by
  by_cases hj : j.val + 1 = k
  · right
    simp [neighborB, rightOther19, rightOther20, hj]
  · right
    have hjlt : j.val + 1 < k := by
      have hjbound := j.isLt
      omega
    have h1 : neighborB (j, (20 : Fin 28)) = (succFin j hjlt, (2 : Fin 28)) := by
      simp [neighborB, rightOther20, hj]
    rw [h1]
    rw [show neighborB (succFin j hjlt, (2 : Fin 28)) = leftOther2 (succFin j hjlt) by rfl]
    exact (leftOther2_succ_inverse j hjlt).symm

/-- The second-neighbor function is inverse to one of the two neighbors of its image. -/
lemma reverse_B {k : ℕ} (x : TFV k) :
    x = neighborA (neighborB x) ∨ x = neighborB (neighborB x) := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, neighborB, baseN1, baseN2]
  · simpa [neighborA, neighborB, baseN1, baseN2] using reverse_B_left1 j
  · simpa [neighborA, neighborB, baseN1, baseN2] using reverse_B_left2 j
  · simpa [neighborA, neighborB, baseN1, baseN2] using reverse_B_right19 j
  · simpa [neighborA, neighborB, baseN1, baseN2] using reverse_B_right20 j

lemma neighborA_ne_self {k : ℕ} (x : TFV k) : neighborA x ≠ x := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, baseN1]

lemma neighborB_ne_self {k : ℕ} (x : TFV k) : neighborB x ≠ x := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborB, baseN2]
  · intro h
    by_cases hj : j.val = 0
    · simp [leftOther1, hj] at h
    · rw [leftOther1, dif_neg hj] at h
      have hv := congrArg Fin.val (congrArg Prod.fst h)
      simp [predFin] at hv
      omega
  · intro h
    by_cases hj : j.val = 0
    · simp [leftOther2, hj] at h
    · rw [leftOther2, dif_neg hj] at h
      have hv := congrArg Fin.val (congrArg Prod.fst h)
      simp [predFin] at hv
      omega
  · intro h
    by_cases hj : j.val + 1 = k
    · simp [rightOther19, hj] at h
    · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
      rw [rightOther19, dif_neg hj] at h
      have hv := congrArg Fin.val (congrArg Prod.fst h)
      simp [succFin] at hv
  · intro h
    by_cases hj : j.val + 1 = k
    · simp [rightOther20, hj] at h
    · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
      rw [rightOther20, dif_neg hj] at h
      have hv := congrArg Fin.val (congrArg Prod.fst h)
      simp [succFin] at hv

lemma neighborA_ne_neighborB {k : ℕ} (x : TFV k) : neighborA x ≠ neighborB x := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, neighborB, baseN1, baseN2]
  · intro h
    by_cases hj : j.val = 0 <;> simp [leftOther1, hj] at h
  · intro h
    by_cases hj : j.val = 0 <;> simp [leftOther2, hj] at h
  · intro h
    by_cases hj : j.val + 1 = k <;> simp [rightOther19, hj] at h
  · intro h
    by_cases hj : j.val + 1 = k <;> simp [rightOther20, hj] at h

lemma adj0_symm {k : ℕ} {x y : TFV k} (h : adj0 x y) : adj0 y x := by
  rcases h with rfl | rfl
  · exact reverse_A x
  · exact reverse_B x

/-- The explicit witness in product coordinates. -/
def graph0 (k : ℕ) : SimpleGraph (TFV k) where
  Adj := adj0
  symm := { symm := fun _ _ h ↦ adj0_symm h }
  loopless := {
    irrefl := fun x h ↦ by
      rcases h with h | h
      · exact neighborA_ne_self x h.symm
      · exact neighborB_ne_self x h.symm
  }

lemma graph0_adj {k : ℕ} {x y : TFV k} :
    (graph0 k).Adj x y ↔ y = neighborA x ∨ y = neighborB x := Iff.rfl

lemma neighborSet_graph0 {k : ℕ} (x : TFV k) :
    (graph0 k).neighborSet x = {neighborA x, neighborB x} := by
  ext y
  simp [SimpleGraph.neighborSet, graph0_adj]

lemma deg_graph0 {k : ℕ} (x : TFV k) : deg (graph0 k) x = 2 := by
  rw [deg, neighborSet_graph0]
  exact Set.ncard_pair (neighborA_ne_neighborB x)

/-- The witness transported to the chain vertex type `Fin (28 * k)`. -/
def graph (k : ℕ) : SimpleGraph (Fin (28 * k)) :=
  (graph0 k).map (blockEquiv k).toEmbedding

/-- The product-coordinate witness is isomorphic to the transported witness. -/
def graphIso (k : ℕ) : graph0 k ≃g graph k :=
  SimpleGraph.Iso.map (blockEquiv k) (graph0 k)

lemma deg_graph {k : ℕ} (w : Fin (28 * k)) : deg (graph k) w = 2 := by
  let x := (blockEquiv k).symm w
  rw [← (blockEquiv k).apply_symm_apply w]
  change deg (graph k) ((blockEquiv k).toEmbedding x) = 2
  rw [deg, graph, SimpleGraph.neighborSet_map (graph0 k) (blockEquiv k).toEmbedding x]
  rw [Set.ncard_image_of_injective _ (blockEquiv k).toEmbedding.injective, neighborSet_graph0]
  exact Set.ncard_pair (neighborA_ne_neighborB x)

end TwoFactor
end AllieSpec
