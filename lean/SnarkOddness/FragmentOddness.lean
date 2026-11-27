import SnarkOddness.Connectivity
import SnarkOddness.Resistance

namespace SnarkOddness
namespace FragmentOddness

open Connectivity GraphCore

def closedCost (n : Nat) (edges : List Edge) (active : Nat → Bool) : Nat :=
  let labels := componentTable n edges
  let label (v : Nat) := labels[v]?.getD 0
  let vertices := List.range n
  vertices.countP (fun v =>
    decide (label v = v) &&
    decide ((vertices.countP (fun u => decide (label u = v))) % 2 = 1) &&
    !(vertices.any (fun u => active u && decide (label u = v))))

theorem closedCost_connected (n : Nat) (edges : List Edge) (active : Nat → Bool)
    (hvalid : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    closedCost n edges active = (List.range n).countP (fun v =>
      decide (componentLabels edges v = v) &&
      decide (oddComponent edges (List.range n) v) &&
      !((List.range n).any (fun u => active u && decide (componentLabels edges u = v)))) := by
  have hlabel (v : Nat) (hv : v ∈ List.range n) :=
    componentTable_correct n edges v (List.mem_range.mp hv) hvalid
  unfold closedCost
  apply countP_congr
  intro v hv
  dsimp only
  simp only [hlabel v hv, oddComponent, componentSize]
  have hcount : ((List.range n).countP
      (fun u => decide ((componentTable n edges)[u]?.getD 0 = v))) =
      (List.range n).countP (fun u => decide (componentLabels edges u = v)) := by
    apply countP_congr
    intro u hu
    simp only [hlabel u hu]
  simp only [hcount]
  have hany : ((List.range n).any
      (fun u => active u && decide ((componentTable n edges)[u]?.getD 0 = v))) =
      (List.range n).any (fun u => active u && decide (componentLabels edges u = v)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro ⟨u, hu, ha, h⟩ <;> exact ⟨u, hu, ha, by simpa [hlabel u hu] using h⟩
  by_cases hroot : componentLabels edges v = v
  · simp only [hroot, hany]
  · simp [hroot]

def sublists : List Edge → List (List Edge)
  | [] => [[]]
  | edge :: tail =>
    let rest := sublists tail
    rest ++ rest.map (edge :: ·)

theorem filter_is_sublist_choice (edges : List Edge) (selected : Edge → Bool) :
    edges.filter selected ∈ sublists edges := by
  induction edges with
  | nil => simp [sublists]
  | cons e tail ih =>
    unfold sublists
    rw [List.mem_append, List.filter_cons]
    cases h : selected e
    · exact Or.inl ih
    · exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

inductive TerminalState where
  | none | xy | xz | yz

def fragmentActive (s : TerminalState) : Nat → Bool :=
  match s with
  | .none => fun _ => false
  | .xy => fun v => decide (v = 0 ∨ v = 3)
  | .xz => fun v => decide (v = 0 ∨ v = 4)
  | .yz => fun v => decide (v = 3 ∨ v = 4)

def degree (edges : List Edge) (v : Nat) : Nat :=
  edges.countP (fun e => decide (e.1 = v ∨ e.2 = v))

def admissible (s : TerminalState) (edges : List Edge) : Bool :=
  (List.range 9).all fun v =>
    let d := degree edges v
    if fragmentActive s v then decide (d = 1) else decide (d = 0 ∨ d = 2)

def check (s : TerminalState) : Bool :=
  (sublists Resistance.fragment).all fun edges =>
    !admissible s edges || decide (1 ≤ closedCost 9 edges (fragmentActive s))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem fragment_check (s : TerminalState) : check s = true := by
  cases s <;> decide +kernel

/-- Every admissible restriction to the punctured Petersen graph has at least
one odd closed component, with zero or two external edges selected. -/
theorem fragment_closed_odd_lower (s : TerminalState) (selected : Edge → Bool)
    (h : admissible s (Resistance.fragment.filter selected) = true) :
    1 ≤ closedCost 9 (Resistance.fragment.filter selected) (fragmentActive s) := by
  have hcheck := List.all_eq_true.mp (fragment_check s) _
    (filter_is_sublist_choice Resistance.fragment selected)
  simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcheck
  exact hcheck

end FragmentOddness
end SnarkOddness
