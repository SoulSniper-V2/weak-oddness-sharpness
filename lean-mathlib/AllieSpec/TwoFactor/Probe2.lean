import AllieSpec.TwoFactor.Defs

namespace AllieSpec
namespace TwoFactor

def baseN1 : Fin 28 → Fin 28
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 6 | 5 => 0 | 6 => 1
  | 7 => 2 | 8 => 3 | 9 => 14 | 10 => 11 | 11 => 10 | 12 => 11 | 13 => 0
  | 14 => 9 | 15 => 10 | 16 => 13 | 17 => 12 | 18 => 19 | 19 => 18 | 20 => 25
  | 21 => 26 | 22 => 9 | 23 => 18 | 24 => 22 | 25 => 20 | 26 => 21 | _ => 3

def baseN2 : Fin 28 → Fin 28
  | 0 => 13 | 1 => 0 | 2 => 0 | 3 => 27 | 4 => 7 | 5 => 8 | 6 => 4
  | 7 => 4 | 8 => 5 | 9 => 22 | 10 => 15 | 11 => 12 | 12 => 17 | 13 => 16
  | 14 => 16 | 15 => 17 | 16 => 14 | 17 => 15 | 18 => 23 | 19 => 0 | 20 => 0
  | 21 => 27 | 22 => 24 | 23 => 25 | 24 => 26 | 25 => 23 | 26 => 24 | _ => 21

def neighborA {k : ℕ} (x : TFV k) : TFV k := (x.1, baseN1 x.2)

def predFin2 {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) : Fin k :=
  ⟨j.val - 1, by have hjlt := j.isLt; omega⟩
def succFin2 {k : ℕ} (j : Fin k) (hj : j.val + 1 < k) : Fin k :=
  ⟨j.val + 1, by omega⟩
def leftOther1b {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (2 : Fin 28)) else (predFin2 j h, (19 : Fin 28))
def leftOther2b {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val = 0 then (j, (1 : Fin 28)) else (predFin2 j h, (20 : Fin 28))
def rightOther19b {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (20 : Fin 28)) else (succFin2 j (by have hjlt := j.isLt; omega), (1 : Fin 28))
def rightOther20b {k : ℕ} (j : Fin k) : TFV k :=
  if h : j.val + 1 = k then (j, (19 : Fin 28)) else (succFin2 j (by have hjlt := j.isLt; omega), (2 : Fin 28))

def neighborB {k : ℕ} (x : TFV k) : TFV k :=
  if x.2 = 1 then leftOther1b x.1
  else if x.2 = 2 then leftOther2b x.1
  else if x.2 = 19 then rightOther19b x.1
  else if x.2 = 20 then rightOther20b x.1
  else (x.1, baseN2 x.2)

lemma reverse_A_test {k : ℕ} (x : TFV k) :
    x = neighborA (neighborA x) ∨ x = neighborB (neighborA x) := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, neighborB, baseN1, baseN2]

lemma reverse_B_test {k : ℕ} (x : TFV k) :
    x = neighborA (neighborB x) ∨ x = neighborB (neighborB x) := by
  rcases x with ⟨j, l⟩
  fin_cases l <;> simp [neighborA, neighborB, baseN1, baseN2,
    leftOther1b, leftOther2b, rightOther19b, rightOther20b]

end TwoFactor
end AllieSpec
