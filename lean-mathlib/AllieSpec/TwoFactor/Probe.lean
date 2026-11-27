import AllieSpec.TwoFactor.Defs

namespace AllieSpec
namespace TwoFactor

def predFin {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) : Fin k :=
  ⟨j.val - 1, by have hjlt := j.isLt; omega⟩

def succFin {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) : Fin k :=
  ⟨j.val + 1, by omega⟩

def leftOther1 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (2 : Fin 28)) else (predFin j h, (19 : Fin 28))

def leftOther2 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (1 : Fin 28)) else (predFin j h, (20 : Fin 28))

def rightOther19 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (20 : Fin 28)) else (succFin j (by have hjlt := j.isLt; omega), (1 : Fin 28))

def rightOther20 {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (19 : Fin 28)) else (succFin j (by have hjlt := j.isLt; omega), (2 : Fin 28))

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
  have hz : ¬ (succFin j hj).val = 0 := by
    simp [succFin]
  have hnot : ¬ j.val + 1 = k := by omega
  rw [leftLabel, dif_neg hz, rightLabel, dif_neg hnot]
  congr 1

end TwoFactor
end AllieSpec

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

end TwoFactor
end AllieSpec
