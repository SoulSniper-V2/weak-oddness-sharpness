import SnarkOddness.EdgeRestoration
import SnarkOddness.OddCountParity

/-! # Additional list-edge facts used by the even-factor assembly. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore

/-- Connectivity depends only on the undirected edge set, not on the order or
multiplicity of the list presenting it. -/
theorem connected_of_edgeSet_eq {es fs : List Edge} {u v : Nat}
    (h : ∀ e, e ∈ es ↔ e ∈ fs) :
    Connected es u v ↔ Connected fs u v := by
  constructor
  · intro hc
    exact hc.mono (fun e he => (h e).mp he)
  · intro hc
    exact hc.mono (fun e he => (h e).mpr he)

theorem componentSize_of_edgeSet_eq {es fs : List Edge} (vertices : List Nat) (v : Nat)
    (h : ∀ e, e ∈ es ↔ e ∈ fs) :
    componentSize es vertices v = componentSize fs vertices v := by
  unfold componentSize
  apply countP_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, componentLabels_iff]
  exact connected_of_edgeSet_eq h


theorem oddComponent_of_edgeSet_eq {es fs : List Edge} {vertices : List Nat} {v : Nat}
    (h : ∀ e, e ∈ es ↔ e ∈ fs) :
    oddComponent es vertices v ↔ oddComponent fs vertices v := by
  unfold oddComponent
  rw [componentSize_of_edgeSet_eq vertices v h]


/-- A vertex incident to no edge is its own component label. -/
theorem componentLabels_eq_self_of_no_incident (edges : List Edge) (u : Nat)
    (h : ∀ e ∈ edges, e.1 ≠ u ∧ e.2 ≠ u) : componentLabels edges u = u := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
      have he := h e (by simp)
      have htail : ∀ f ∈ tail, f.1 ≠ u ∧ f.2 ≠ u := by
        intro f hf
        exact h f (List.mem_cons_of_mem e hf)
      have hu_tail : componentLabels tail u = u := ih htail
      have hne_label : componentLabels tail e.1 ≠ u := by
        intro hlab
        have hconn : Connected tail e.1 u := by
          apply connected_of_same_label
          rw [hlab, hu_tail]
        let inside : Nat → Bool := fun x => decide (x = u)
        have hseal : sealed tail inside := by
          intro f hf
          have hn := htail f hf
          simp [inside, hn.1, hn.2]
        have hsame := hconn.stays_in_sealed hseal
        simp [inside] at hsame
        exact he.1 hsame
      rw [componentLabels]
      unfold merge
      rw [hu_tail]
      by_cases hc : u = componentLabels tail e.1
      · exact False.elim (hne_label hc.symm)
      · simp [hc]

/-- Odd roots of the expanded graph whose component meets no endpoint-component of an
added edge.  These are the components which survive removal of the added edges. -/
def stableRestoredRoots (n : Nat) (old added : List Edge) : List Nat :=
  let new := old ++ added
  let hit := added.map fun e => componentLabels new e.1
  (oddRoots n new).filter fun r => !hit.contains r

private theorem partition_length (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun v => !p v)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases hp : p x <;> simp [hp] <;> omega

theorem stableRestoredRoots_spec (n : Nat) (old added : List Edge) :
    let new := old ++ added
    let reps := stableRestoredRoots n old added
    (oddRoots n new).length ≤ reps.length + added.length ∧
    reps.Pairwise (fun u v => ¬ Connected old u v) ∧
    ∀ r ∈ reps, r < n ∧ oddComponent old (List.range n) r ∧
      (∀ e ∈ added, ¬ Connected old r e.1 ∧ ¬ Connected old r e.2) := by
  let new := old ++ added
  let hit := added.map fun e => componentLabels new e.1
  let allOdd := oddRoots n new
  let touched := allOdd.filter hit.contains
  let stable := allOdd.filter fun r => !hit.contains r
  have hstable_eq : stableRestoredRoots n old added = stable := rfl
  have hn : allOdd.Nodup := by
    dsimp [allOdd, oddRoots]
    exact List.filter_sublist.nodup List.nodup_range
  have hroot (r : Nat) (hr : r ∈ allOdd) :
      r < n ∧ componentLabels new r = r ∧ oddComponent new (List.range n) r := by
    obtain ⟨hv, h⟩ := List.mem_filter.mp hr
    obtain ⟨hself, hodd⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨List.mem_range.mp hv, of_decide_eq_true hself, of_decide_eq_true hodd⟩
  have htouched_len : touched.length ≤ added.length := by
    have hnd : touched.Nodup := List.filter_sublist.nodup hn
    have hle := hnd.length_le_of_subset (show touched ⊆ hit from by
      intro r hr
      exact List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
    calc touched.length ≤ hit.length := hle
      _ = added.length := by simp [hit]
  have havoid (r : Nat) (hr : r ∈ stable) :
      ∀ e ∈ added, ¬ Connected old r e.1 ∧ ¬ Connected old r e.2 := by
    obtain ⟨hall, hmiss⟩ := List.mem_filter.mp hr
    obtain ⟨hrlt, hrfix, hodd⟩ := hroot r hall
    have hnmem : r ∉ hit := by
      simpa using hmiss
    intro e he
    have henew : e ∈ new := List.mem_append_right old he
    have hleft_new (hc : Connected new r e.1) : False := by
      have hh := (componentLabels_iff new r e.1).mpr hc
      apply hnmem
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      exact hh.symm.trans hrfix
    constructor
    · intro hc
      exact hleft_new (hc.mono (fun _ hm => List.mem_append_left added hm))
    · intro hc
      apply hleft_new
      have hcnew : Connected new r e.2 := hc.mono (fun _ hm => List.mem_append_left added hm)
      exact hcnew.trans (.symm (.edge henew))
  have haway (r : Nat) (hr : r ∈ stable) :
      ∀ e ∈ new, e ∉ old → ¬ Connected old r e.1 ∧ ¬ Connected old r e.2 := by
    intro e he heold
    have headded : e ∈ added := (List.mem_append.mp he).resolve_left heold
    exact havoid r hr e headded
  have hspec (r : Nat) (hr : r ∈ stable) :
      r < n ∧ oddComponent old (List.range n) r ∧
        (∀ e ∈ added, ¬ Connected old r e.1 ∧ ¬ Connected old r e.2) := by
    obtain ⟨hall, -⟩ := List.mem_filter.mp hr
    obtain ⟨hrlt, hrfix, hodd⟩ := hroot r hall
    refine ⟨hrlt, ?_, havoid r hr⟩
    have hsize := componentSize_of_no_touch old new (List.range n) r
      (fun _ he => List.mem_append_left added he) (haway r hr)
    simpa only [oddComponent, hsize] using hodd
  have hparts : touched.length + stable.length = allOdd.length := by
    exact partition_length allOdd hit.contains
  have hcount : allOdd.length ≤ stable.length + added.length := by
    omega
  have hpair : stable.Pairwise (fun u v => ¬ Connected old u v) := by
    have hnd : stable.Nodup := List.filter_sublist.nodup hn
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
    intro u v hu hv huv hc
    obtain ⟨_, hru, _⟩ := hroot u (List.mem_filter.mp hu).1
    obtain ⟨_, hrv, _⟩ := hroot v (List.mem_filter.mp hv).1
    have hc' : Connected new u v := hc.mono (fun _ he => List.mem_append_left added he)
    have heq := (componentLabels_iff new u v).mpr hc'
    exact huv (hru.symm.trans (heq.trans hrv))
  change allOdd.length ≤ stable.length + added.length ∧
    stable.Pairwise (fun u v => ¬ Connected old u v) ∧
    ∀ r ∈ stable, r < n ∧ oddComponent old (List.range n) r ∧
      (∀ e ∈ added, ¬ Connected old r e.1 ∧ ¬ Connected old r e.2)
  exact ⟨hcount, hpair, hspec⟩


/-- One-directional monotonicity of odd-root counts under an undirected edge-set
presentation change.  The canonical root labels may change with edge order, so this is
proved by transporting the roots themselves as representatives. -/
theorem oddRoots_length_le_of_edgeSet_eq (n : Nat) (es fs : List Edge)
    (hfit : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (h : ∀ e, e ∈ es ↔ e ∈ fs) :
    (oddRoots n es).length ≤ (oddRoots n fs).length := by
  apply oddRoots_lower_of_representatives n fs hfit (oddRoots n es)
  · have hn : (oddRoots n es).Nodup := by
      dsimp [oddRoots]
      exact List.filter_sublist.nodup List.nodup_range
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro u v hu hv huv hcfs
    have hces : Connected es u v := (connected_of_edgeSet_eq h).mpr hcfs
    obtain ⟨hvrange, hvprop⟩ := List.mem_filter.mp hv
    obtain ⟨hvroot, hvodd⟩ := (Bool.and_eq_true _ _).mp hvprop
    obtain ⟨hurange, huprop⟩ := List.mem_filter.mp hu
    obtain ⟨huroot, huodd⟩ := (Bool.and_eq_true _ _).mp huprop
    have hlab := (componentLabels_iff es u v).mpr hces
    rw [of_decide_eq_true huroot, of_decide_eq_true hvroot] at hlab
    exact huv hlab
  · intro r hr
    obtain ⟨hrrange, hrprop⟩ := List.mem_filter.mp hr
    obtain ⟨hrroot, hrodd⟩ := (Bool.and_eq_true _ _).mp hrprop
    refine ⟨List.mem_range.mp hrrange, ?_⟩
    have hodd := of_decide_eq_true hrodd
    exact (oddComponent_of_edgeSet_eq (vertices := List.range n) (v := r) h).mp hodd

theorem oddRoots_length_of_edgeSet_eq (n : Nat) (es fs : List Edge)
    (hfites : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hfitfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (h : ∀ e, e ∈ es ↔ e ∈ fs) :
    (oddRoots n es).length = (oddRoots n fs).length := by
  apply Nat.le_antisymm
  · exact oddRoots_length_le_of_edgeSet_eq n es fs hfitfs h
  · exact oddRoots_length_le_of_edgeSet_eq n fs es hfites (fun e => (h e).symm)


end EvenFactor
end AllieSpec
