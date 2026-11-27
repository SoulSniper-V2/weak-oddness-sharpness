import AllieSpec.TwoFactor.Support

namespace AllieSpec
namespace TwoFactor

lemma label_neighborA {k : ℕ} (x : TFV k) :
    label k (neighborA x) = label k x := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, baseN1, label, longLocals, shortLocals, leftLocals, rightLocals]

lemma rightLabel_pred_eq_leftLabel {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    rightLabel (predFin j hj) = leftLabel j := by
  rw [leftLabel, dif_neg hj]
  have hnot : ¬ (predFin j hj).val + 1 = k := by
    have hjlt := j.isLt
    simp [predFin]
    omega
  rw [rightLabel, dif_neg hnot]
  congr 1

lemma leftLabel_succ_eq_rightLabel {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    leftLabel (succFin j hj) = rightLabel j := by
  have hz : ¬ (succFin j hj).val = 0 := by simp [succFin]
  have hnot : ¬ j.val + 1 = k := by omega
  rw [leftLabel, dif_neg hz, rightLabel, dif_neg hnot]
  congr 1

lemma label_leftOther1 {k : ℕ} (j : Fin k) : label k (leftOther1 j) = leftLabel j := by
  by_cases hj : j.val = 0
  · simp [leftOther1, hj, label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel]
  · rw [leftOther1, dif_neg hj]
    have hside : label k (predFin j hj, (19 : Fin 28)) = rightLabel (predFin j hj) := by
      simp [label, longLocals, shortLocals, leftLocals, rightLocals]
    rw [hside]
    exact rightLabel_pred_eq_leftLabel j hj

lemma label_leftOther2 {k : ℕ} (j : Fin k) : label k (leftOther2 j) = leftLabel j := by
  by_cases hj : j.val = 0
  · simp [leftOther2, hj, label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel]
  · rw [leftOther2, dif_neg hj]
    have hside : label k (predFin j hj, (20 : Fin 28)) = rightLabel (predFin j hj) := by
      simp [label, longLocals, shortLocals, leftLocals, rightLocals]
    rw [hside]
    exact rightLabel_pred_eq_leftLabel j hj

lemma label_rightOther19 {k : ℕ} (j : Fin k) : label k (rightOther19 j) = rightLabel j := by
  by_cases hj : j.val + 1 = k
  · simp [rightOther19, hj, label, longLocals, shortLocals, leftLocals, rightLocals, rightLabel]
  · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
    have hb : rightOther19 j = (succFin j hjlt, (1 : Fin 28)) := by simp [rightOther19, hj]
    rw [hb]
    have hside : label k (succFin j hjlt, (1 : Fin 28)) = leftLabel (succFin j hjlt) := by
      simp [label, longLocals, shortLocals, leftLocals, rightLocals]
    rw [hside]
    exact leftLabel_succ_eq_rightLabel j hjlt

lemma label_rightOther20 {k : ℕ} (j : Fin k) : label k (rightOther20 j) = rightLabel j := by
  by_cases hj : j.val + 1 = k
  · simp [rightOther20, hj, label, longLocals, shortLocals, leftLocals, rightLocals, rightLabel]
  · have hjlt : j.val + 1 < k := by have hb := j.isLt; omega
    have hb : rightOther20 j = (succFin j hjlt, (2 : Fin 28)) := by simp [rightOther20, hj]
    rw [hb]
    have hside : label k (succFin j hjlt, (2 : Fin 28)) = leftLabel (succFin j hjlt) := by
      simp [label, longLocals, shortLocals, leftLocals, rightLocals]
    rw [hside]
    exact leftLabel_succ_eq_rightLabel j hjlt

lemma label_neighborB {k : ℕ} (x : TFV k) :
    label k (neighborB x) = label k x := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborB, baseN2, label, longLocals, shortLocals, leftLocals,
    rightLocals, leftLabel, rightLabel]
  · simpa [label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel, rightLabel] using label_leftOther1 j
  · simpa [label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel, rightLabel] using label_leftOther2 j
  · simpa [label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel, rightLabel] using label_rightOther19 j
  · simpa [label, longLocals, shortLocals, leftLocals, rightLocals, leftLabel, rightLabel] using label_rightOther20 j

def longVertices {k : ℕ} (j : Fin k) : List (TFV k) :=
  [(j, 0), (j, 5), (j, 8), (j, 3), (j, 27), (j, 21), (j, 26),
   (j, 24), (j, 22), (j, 9), (j, 14), (j, 16), (j, 13)]

lemma long_chain {k : ℕ} (j : Fin k) : (longVertices j).IsChain (graph0 k).Adj := by
  simp [longVertices, graph0_adj, neighborA, neighborB, baseN1, baseN2]

def shortVertices {k : ℕ} (j : Fin k) : List (TFV k) :=
  [(j, 10), (j, 11), (j, 12), (j, 17), (j, 15)]

def leftVertices {k : ℕ} (j : Fin k) : List (TFV k) :=
  [(j, 1), (j, 6), (j, 4), (j, 7), (j, 2)]

def rightVertices {k : ℕ} (j : Fin k) : List (TFV k) :=
  [(j, 19), (j, 18), (j, 23), (j, 25), (j, 20)]

lemma short_chain {k : ℕ} (j : Fin k) : (shortVertices j).IsChain (graph0 k).Adj := by
  simp [shortVertices, graph0_adj, neighborA, neighborB, baseN1, baseN2]

lemma left_chain {k : ℕ} (j : Fin k) : (leftVertices j).IsChain (graph0 k).Adj := by
  simp [leftVertices, graph0_adj, neighborA, neighborB, baseN1, baseN2]

lemma right_chain {k : ℕ} (j : Fin k) : (rightVertices j).IsChain (graph0 k).Adj := by
  simp [rightVertices, graph0_adj, neighborA, neighborB, baseN1, baseN2]

lemma reachable_of_mem_chain {k : ℕ} {l : List (TFV k)}
    (hchain : l.IsChain (graph0 k).Adj) (hne : l ≠ [])
    {x y : TFV k} (hx : x ∈ l) (hy : y ∈ l) :
    (graph0 k).Reachable x y := by
  let w := SimpleGraph.Walk.ofSupport (G := graph0 k) l hne hchain
  have hxw : x ∈ w.support := by
    rw [SimpleGraph.Walk.support_ofSupport]
    exact hx
  have hyw : y ∈ w.support := by
    rw [SimpleGraph.Walk.support_ofSupport]
    exact hy
  exact w.reachable_of_mem_support hxw hyw

lemma adj_join20_2 {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    (graph0 k).Adj (j, (20 : Fin 28)) (succFin j hj, (2 : Fin 28)) := by
  right
  have hnot : ¬ j.val + 1 = k := by omega
  simp [neighborB, rightOther20, hnot]

lemma adj_join19_1 {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) :
    (graph0 k).Adj (j, (19 : Fin 28)) (succFin j hj, (1 : Fin 28)) := by
  right
  have hnot : ¬ j.val + 1 = k := by omega
  simp [neighborB, rightOther19, hnot]

end TwoFactor
end AllieSpec
