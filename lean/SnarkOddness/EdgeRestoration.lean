import SnarkOddness.Connectivity

namespace SnarkOddness
namespace EdgeRestoration

open Connectivity GraphCore

private theorem partition_length (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun v => !p v)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- Restoring t edges can create at most t additional odd components.
Any component that avoids the restored edges survives with its full vertex set. -/
theorem oddRoots_append_upper (n : Nat) (old added : List Edge)
    (hfit : ∀ e ∈ old, e.1 < n ∧ e.2 < n) :
    (oddRoots n (old ++ added)).length ≤ (oddRoots n old).length + added.length := by
  let new := old ++ added
  let hit := added.map (fun e => componentLabels new e.1)
  let allOdd := oddRoots n new
  let touched := allOdd.filter hit.contains
  let stable := allOdd.filter (fun r => !hit.contains r)
  have hn : allOdd.Nodup := List.filter_sublist.nodup List.nodup_range
  have ht : touched.length ≤ hit.length := by
    have hnd : touched.Nodup := List.filter_sublist.nodup hn
    apply hnd.length_le_of_subset
    intro r hr
    exact List.contains_iff_mem.mp (List.mem_filter.mp hr).2
  have hroot (r : Nat) (hr : r ∈ allOdd) :
      r < n ∧ componentLabels new r = r ∧ oddComponent new (List.range n) r := by
    obtain ⟨hv, h⟩ := List.mem_filter.mp hr
    obtain ⟨hself, hodd⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨List.mem_range.mp hv, of_decide_eq_true hself, of_decide_eq_true hodd⟩
  have hstable : stable.length ≤ (oddRoots n old).length := by
    apply oddRoots_lower_of_representatives n old hfit stable
    · have hnd : stable.Nodup := List.filter_sublist.nodup hn
      apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
      intro u v hu hv huv hc
      obtain ⟨_, hru, _⟩ := hroot u (List.mem_filter.mp hu).1
      obtain ⟨_, hrv, _⟩ := hroot v (List.mem_filter.mp hv).1
      have hc' := hc.mono (fun _ he => List.mem_append_left added he)
      have heq := (componentLabels_iff new u v).mpr hc'
      exact huv (hru.symm.trans (heq.trans hrv))
    · intro r hr
      obtain ⟨hall, hmiss⟩ := List.mem_filter.mp hr
      obtain ⟨hrlt, hrfix, hodd⟩ := hroot r hall
      have hnmem : r ∉ hit := by
        simpa using hmiss
      refine ⟨hrlt, ?_⟩
      have hsize := componentSize_of_no_touch old new (List.range n) r
        (fun _ he => List.mem_append_left added he) ?_
      · simpa only [oddComponent, hsize] using hodd
      · intro e he heold
        have headded : e ∈ added := (List.mem_append.mp he).resolve_left heold
        have hleft (hc : Connected new r e.1) : False := by
          have hh := (componentLabels_iff new r e.1).mpr hc
          apply hnmem
          exact List.mem_map.mpr ⟨e, headded, hh.symm.trans hrfix⟩
        refine ⟨fun h => hleft (h.mono (fun _ hm => List.mem_append_left added hm)), ?_⟩
        intro hc
        exact hleft (.trans (hc.mono (fun _ hm => List.mem_append_left added hm)) (.symm (.edge he)))
  have hparts : touched.length + stable.length = allOdd.length :=
    partition_length allOdd hit.contains
  have hhit : hit.length = added.length := by simp [hit]
  change allOdd.length ≤ (oddRoots n old).length + added.length
  omega

end EdgeRestoration
end SnarkOddness
