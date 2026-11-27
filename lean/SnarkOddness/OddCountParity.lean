import SnarkOddness.Connectivity
import SnarkOddness.CutParity

namespace SnarkOddness
namespace OddCountParity

open Connectivity GraphCore

def roots (n : Nat) (edges : List Edge) : List Nat :=
  (List.range n).filter (fun v => decide (componentLabels edges v = v))

private theorem countP_eq_length_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ u ∈ xs, p u = true) : xs.countP p = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (by simp)
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp [hx, hr]

private theorem parity_sum (values : List Nat) :
    values.sum % 2 = (values.countP fun x => decide (x % 2 = 1)) % 2 := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons, List.countP_cons]
    by_cases hx : x % 2 = 1 <;> simp [hx] <;> omega

/-- The parity of the number of odd components equals the parity of the order,
including components that consist of isolated vertices. -/
theorem oddRoots_parity (n : Nat) (edges : List Edge)
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    (oddRoots n edges).length % 2 = n % 2 := by
  let values := (List.range n).map (componentLabels edges)
  have hn : (roots n edges).Nodup := List.filter_sublist.nodup List.nodup_range
  have hall (v : Nat) (hv : v ∈ values) : (roots n edges).contains v = true := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    apply List.contains_iff_mem.mpr
    exact List.mem_filter.mpr ⟨List.mem_range.mpr
      (componentLabel_lt edges n u (List.mem_range.mp hu) hfit),
      decide_eq_true (componentLabel_is_root edges u)⟩
  have hsum := CutParity.sum_counts (roots n edges) hn values
  rw [countP_eq_length_of_all _ _ hall] at hsum
  have hc (r : Nat) (hr : r ∈ roots n edges) :
      values.count r = componentSize edges (List.range n) r := by
    have hfixed : componentLabels edges r = r :=
      of_decide_eq_true (List.mem_filter.mp hr).2
    unfold values componentSize
    rw [List.count_eq_countP, List.countP_map]
    apply countP_congr
    intro u _
    apply Bool.eq_iff_iff.mpr
    simp [hfixed]
  have hmaps : (roots n edges).map (fun r => values.count r) =
      (roots n edges).map (componentSize edges (List.range n)) := List.map_inj_left.mpr hc
  have hsize : ((roots n edges).map (componentSize edges (List.range n))).sum = n := by
    rw [hmaps] at hsum
    simpa only [values, List.length_map, List.length_range] using hsum
  have hparity := parity_sum ((roots n edges).map (componentSize edges (List.range n)))
  rw [hsize, List.countP_map] at hparity
  unfold roots at hparity
  rw [List.countP_filter] at hparity
  rw [hparity]
  congr 1
  unfold oddRoots
  rw [← List.countP_eq_length_filter]
  apply countP_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp [oddComponent, Bool.and_comm, decide_eq_true_eq]
  intro _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem four_odd_components_of_three (n : Nat) (edges : List Edge)
    (heven : n % 2 = 0) (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (reps : List Nat) (hthree : 3 ≤ reps.length)
    (distinct : reps.Pairwise (fun u v => ¬ Connected edges u v))
    (hodd : ∀ v ∈ reps, v < n ∧ oddComponent edges (List.range n) v) :
    4 ≤ (oddRoots n edges).length := by
  have h := oddRoots_lower_of_representatives n edges hfit reps distinct hodd
  have hp := oddRoots_parity n edges hfit
  omega

end OddCountParity
end SnarkOddness
