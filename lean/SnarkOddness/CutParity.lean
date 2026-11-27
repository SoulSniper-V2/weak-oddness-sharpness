import SnarkOddness.GraphCore

namespace SnarkOddness
namespace CutParity

open GraphCore

def incidences : List Edge → List Nat
  | [] => []
  | e :: tail => e.1 :: e.2 :: incidences tail

def degree (edges : List Edge) (v : Nat) : Nat := (incidences edges).count v

def crossing (vertices : List Nat) (e : Edge) : Bool :=
  vertices.contains e.1 != vertices.contains e.2

private theorem sum_map_add {α : Type} (vs : List α) (f g : α → Nat) :
    (vs.map (fun v => f v + g v)).sum = (vs.map f).sum + (vs.map g).sum := by
  induction vs with
  | nil => rfl
  | cons v tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_one_vertex (vs : List Nat) (h : vs.Nodup) (v : Nat) :
    (vs.map (fun x => if v == x then 1 else 0)).sum =
      if vs.contains v then 1 else 0 := by
  induction vs with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.sum_cons, ih ht]
    by_cases he : x = v
    · subst x
      simp [hx]
    · have hev : v ≠ x := Ne.symm he
      simp [hev]

theorem sum_counts (vs : List Nat) (h : vs.Nodup) (xs : List Nat) :
    (vs.map (fun v => xs.count v)).sum = xs.countP vs.contains := by
  induction xs with
  | nil =>
    induction vs <;> simp_all
  | cons x tail ih =>
    simp only [List.count_cons, List.countP_cons]
    rw [sum_map_add, ih, sum_one_vertex vs h]

private theorem even_sum_degrees (vs : List Nat) (edges : List Edge)
    (h : ∀ v ∈ vs, degree edges v % 2 = 0) :
    (vs.map (degree edges)).sum % 2 = 0 := by
  induction vs with
  | nil => rfl
  | cons v tail ih =>
    have hv := h v (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem crossing_mod_incidence_count (vs : List Nat) (edges : List Edge) :
    (edges.countP (crossing vs)) % 2 = ((incidences edges).countP vs.contains) % 2 := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    cases h₁ : vs.contains e.1 <;> cases h₂ : vs.contains e.2 <;>
      simp only [List.countP_cons, crossing, incidences, h₁, h₂] <;> simp <;> omega

/-- Every vertex cut of an even-degree graph crosses an even number of edges. -/
theorem every_cut_even (vs : List Nat) (edges : List Edge) (hn : vs.Nodup)
    (h : ∀ v ∈ vs, degree edges v % 2 = 0) :
    (edges.countP (crossing vs)) % 2 = 0 := by
  have heven := even_sum_degrees vs edges h
  unfold degree at heven
  rw [sum_counts vs hn] at heven
  exact (crossing_mod_incidence_count vs edges).trans heven

theorem two_link_cut (vs : List Nat) (edges : List Edge) (hn : vs.Nodup)
    (h : ∀ v ∈ vs, degree edges v % 2 = 0)
    (hbound : edges.countP (crossing vs) ≤ 2) :
    edges.countP (crossing vs) = 0 ∨ edges.countP (crossing vs) = 2 := by
  have := every_cut_even vs edges hn h
  omega

end CutParity
end SnarkOddness
