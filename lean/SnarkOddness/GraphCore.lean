namespace SnarkOddness
namespace GraphCore

abbrev Edge := Nat × Nat

theorem countP_congr {p q : Nat → Bool} {xs : List Nat}
    (h : ∀ x, x ∈ xs → p x = q x) : xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest : ∀ y, y ∈ xs → p y = q y := fun y hy => h y (by simp [hy])
    rw [List.countP_cons, List.countP_cons, hx, ih hrest]

end GraphCore
end SnarkOddness
