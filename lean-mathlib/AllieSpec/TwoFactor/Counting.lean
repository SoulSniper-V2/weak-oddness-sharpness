import AllieSpec.TwoFactor.Components

namespace AllieSpec
namespace TwoFactor

def zeroFin {k : ℕ} (hk : 1 ≤ k) : Fin k := ⟨0, by omega⟩
def lastFin {k : ℕ} (hk : 1 ≤ k) : Fin k := ⟨k - 1, by omega⟩

def labelRep {k : ℕ} (hk : 1 ≤ k) : Label k → TFV k
  | Sum.inl (Sum.inl j) => (j, (0 : Fin 28))
  | Sum.inl (Sum.inr (Sum.inl j)) => (j, (10 : Fin 28))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl ()))) => (zeroFin hk, (1 : Fin 28))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr ()))) => (lastFin hk, (19 : Fin 28))
  | Sum.inr q => (joinPredBlock q, (19 : Fin 28))

lemma mem_longVertices_iff {k : ℕ} (j : Fin k) (l : Fin 28) :
    (j, l) ∈ longVertices j ↔ l.val ∈ longLocals := by
  fin_cases l <;> simp [longVertices, longLocals]

lemma mem_shortVertices_iff {k : ℕ} (j : Fin k) (l : Fin 28) :
    (j, l) ∈ shortVertices j ↔ l.val ∈ shortLocals := by
  fin_cases l <;> simp [shortVertices, shortLocals]

lemma mem_leftVertices_iff {k : ℕ} (j : Fin k) (l : Fin 28) :
    (j, l) ∈ leftVertices j ↔ l.val ∈ leftLocals := by
  fin_cases l <;> simp [leftVertices, leftLocals]

lemma mem_rightVertices_iff {k : ℕ} (j : Fin k) (l : Fin 28) :
    (j, l) ∈ rightVertices j ↔ l.val ∈ rightLocals := by
  fin_cases l <;> simp [rightVertices, rightLocals]

lemma not_mem_long_of_mem_short {l : Fin 28} (h : l.val ∈ shortLocals) :
    ¬ l.val ∈ longLocals := by
  fin_cases l <;> simp [shortLocals, longLocals] at h ⊢

lemma not_mem_long_of_mem_left {l : Fin 28} (h : l.val ∈ leftLocals) :
    ¬ l.val ∈ longLocals := by
  fin_cases l <;> simp [leftLocals, longLocals] at h ⊢

lemma not_mem_short_of_mem_left {l : Fin 28} (h : l.val ∈ leftLocals) :
    ¬ l.val ∈ shortLocals := by
  fin_cases l <;> simp [leftLocals, shortLocals] at h ⊢

lemma not_mem_long_of_mem_right {l : Fin 28} (h : l.val ∈ rightLocals) :
    ¬ l.val ∈ longLocals := by
  fin_cases l <;> simp [rightLocals, longLocals] at h ⊢

lemma not_mem_short_of_mem_right {l : Fin 28} (h : l.val ∈ rightLocals) :
    ¬ l.val ∈ shortLocals := by
  fin_cases l <;> simp [rightLocals, shortLocals] at h ⊢

lemma not_mem_left_of_mem_right {l : Fin 28} (h : l.val ∈ rightLocals) :
    ¬ l.val ∈ leftLocals := by
  fin_cases l <;> simp [rightLocals, leftLocals] at h ⊢

lemma succFin_predFin {k : ℕ} (j : Fin k) (hj : j.val ≠ 0)
    (hs : (predFin j hj).val + 1 < k) :
    succFin (predFin j hj) hs = j := by
  apply Fin.ext
  simp [succFin, predFin]
  omega

lemma reachable_left_join_root {k : ℕ} {j : Fin k} (hj : j.val ≠ 0) {x : TFV k}
    (hx : x ∈ leftVertices j) :
    (graph0 k).Reachable x (predFin j hj, (19 : Fin 28)) := by
  have hs : (predFin j hj).val + 1 < k := by
    have hjlt := j.isLt
    simp [predFin]
    omega
  have hx2 : (graph0 k).Reachable x (j, (2 : Fin 28)) := by
    exact reachable_of_mem_chain (left_chain j) (by simp [leftVertices]) hx (by simp [leftVertices])
  have hadj : (graph0 k).Adj (predFin j hj, (20 : Fin 28)) (j, (2 : Fin 28)) := by
    have ha := adj_join20_2 (predFin j hj) hs
    rwa [succFin_predFin j hj hs] at ha
  have h23 : (graph0 k).Reachable (j, (2 : Fin 28)) (predFin j hj, (20 : Fin 28)) :=
    hadj.symm.reachable
  have h31 : (graph0 k).Reachable (predFin j hj, (20 : Fin 28))
      (predFin j hj, (19 : Fin 28)) := by
    exact reachable_of_mem_chain (right_chain (predFin j hj)) (by simp [rightVertices])
      (by simp [rightVertices]) (by simp [rightVertices])
  exact (hx2.trans h23).trans h31

lemma reachable_long_labelRep {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (l : Fin 28)
    (hl : l.val ∈ longLocals) :
    (graph0 k).Reachable (j, l) (labelRep hk (label k (j, l))) := by
  have hlabel : label k (j, l) = Sum.inl (oddLong j) := by
    simp [label, hl]
  rw [hlabel]
  simp [labelRep, oddLong]
  exact reachable_of_mem_chain (long_chain j) (by simp [longVertices])
    ((mem_longVertices_iff j l).mpr hl) (by simp [longVertices])

lemma reachable_short_labelRep {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (l : Fin 28)
    (hl : l.val ∈ shortLocals) :
    (graph0 k).Reachable (j, l) (labelRep hk (label k (j, l))) := by
  have hnotlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_short hl
  have hlabel : label k (j, l) = Sum.inl (oddShort j) := by
    simp [label, hl, hnotlong]
  rw [hlabel]
  simp [labelRep, oddShort]
  exact reachable_of_mem_chain (short_chain j) (by simp [shortVertices])
    ((mem_shortVertices_iff j l).mpr hl) (by simp [shortVertices])

lemma reachable_left_labelRep {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (l : Fin 28)
    (hl : l.val ∈ leftLocals) :
    (graph0 k).Reachable (j, l) (labelRep hk (label k (j, l))) := by
  have hnotlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_left hl
  have hnotshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_left hl
  have hlabel : label k (j, l) = leftLabel j := by
    simp [label, hl, hnotlong, hnotshort]
  rw [hlabel]
  by_cases hj0 : j.val = 0
  · have hjzero : j = zeroFin hk := by
      apply Fin.ext
      simp [zeroFin, hj0]
    simp [leftLabel, hj0, labelRep, oddLeftEnd]
    rw [← hjzero]
    exact reachable_of_mem_chain (left_chain j) (by simp [leftVertices])
      ((mem_leftVertices_iff j l).mpr hl) (by simp [leftVertices])
  · have hroot : labelRep hk (leftLabel j) = (predFin j hj0, (19 : Fin 28)) := by
      simp [leftLabel, hj0, labelRep, joinPredBlock, predFin]
    rw [hroot]
    exact reachable_left_join_root hj0 ((mem_leftVertices_iff j l).mpr hl)

lemma reachable_right_labelRep {k : ℕ} (hk : 1 ≤ k) (j : Fin k) (l : Fin 28)
    (hl : l.val ∈ rightLocals) :
    (graph0 k).Reachable (j, l) (labelRep hk (label k (j, l))) := by
  have hnotlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_right hl
  have hnotshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_right hl
  have hnotleft : ¬ l.val ∈ leftLocals := not_mem_left_of_mem_right hl
  have hlabel : label k (j, l) = rightLabel j := by
    simp [label, hl, hnotlong, hnotshort, hnotleft]
  rw [hlabel]
  by_cases hjend : j.val + 1 = k
  · have hjlast : j = lastFin hk := by
      apply Fin.ext
      simp [lastFin]
      omega
    simp [rightLabel, hjend, labelRep, oddRightEnd]
    rw [← hjlast]
    exact reachable_of_mem_chain (right_chain j) (by simp [rightVertices])
      ((mem_rightVertices_iff j l).mpr hl) (by simp [rightVertices])
  · have hroot : labelRep hk (rightLabel j) = (j, (19 : Fin 28)) := by
      simp [rightLabel, hjend, labelRep, joinPredBlock]
    rw [hroot]
    exact reachable_of_mem_chain (right_chain j) (by simp [rightVertices])
      ((mem_rightVertices_iff j l).mpr hl) (by simp [rightVertices])

lemma mem_rightLocals_of_not_other {l : Fin 28}
    (hlong : ¬ l.val ∈ longLocals) (hshort : ¬ l.val ∈ shortLocals)
    (hleft : ¬ l.val ∈ leftLocals) : l.val ∈ rightLocals := by
  fin_cases l <;> simp [longLocals, shortLocals, leftLocals, rightLocals] at hlong hshort hleft ⊢

lemma reachable_to_labelRep {k : ℕ} (hk : 1 ≤ k) (x : TFV k) :
    (graph0 k).Reachable x (labelRep hk (label k x)) := by
  rcases x with ⟨j, l⟩
  by_cases hlong : l.val ∈ longLocals
  · exact reachable_long_labelRep hk j l hlong
  · by_cases hshort : l.val ∈ shortLocals
    · exact reachable_short_labelRep hk j l hshort
    · by_cases hleft : l.val ∈ leftLocals
      · exact reachable_left_labelRep hk j l hleft
      · exact reachable_right_labelRep hk j l
          (mem_rightLocals_of_not_other hlong hshort hleft)

lemma label_eq_of_adj {k : ℕ} {x y : TFV k} (h : (graph0 k).Adj x y) :
    label k x = label k y := by
  rw [graph0_adj] at h
  rcases h with rfl | rfl
  · exact (label_neighborA x).symm
  · exact (label_neighborB x).symm

lemma label_eq_of_walk {k : ℕ} {x y : TFV k} (p : (graph0 k).Walk x y) :
    label k x = label k y := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (label_eq_of_adj hadj).trans ih

lemma reachable_of_label_eq {k : ℕ} (hk : 1 ≤ k) {x y : TFV k}
    (h : label k x = label k y) : (graph0 k).Reachable x y := by
  have hx := reachable_to_labelRep hk x
  have hy := reachable_to_labelRep hk y
  rw [h] at hx
  exact hx.trans hy.symm

def componentLabel (k : ℕ) : (graph0 k).ConnectedComponent → Label k :=
  SimpleGraph.ConnectedComponent.lift (label k) (fun _ _ p _ => label_eq_of_walk (k := k) p)

lemma componentLabel_mk (k : ℕ) (x : TFV k) :
    componentLabel k ((graph0 k).connectedComponentMk x) = label k x := rfl

lemma componentLabel_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (componentLabel k) := by
  intro c d hcd
  exact SimpleGraph.ConnectedComponent.ind₂ (fun x y hxy ↦ by
    apply SimpleGraph.ConnectedComponent.sound
    change label k x = label k y at hxy
    exact reachable_of_label_eq hk hxy) c d hcd

end TwoFactor
end AllieSpec

namespace AllieSpec
namespace TwoFactor

lemma rightLabel_joinPredBlock {k : ℕ} (q : Fin (k - 1)) :
    rightLabel (joinPredBlock q) = Sum.inr q := by
  have hq := q.isLt
  have hnot : ¬ q.val + 1 = k := by omega
  simp [rightLabel, joinPredBlock, hnot]

lemma leftLabel_joinSuccBlock {k : ℕ} (q : Fin (k - 1)) :
    leftLabel (joinSuccBlock q) = Sum.inr q := by
  have hq := q.isLt
  simp [leftLabel, joinSuccBlock]


lemma fst_of_mem_rightVertices {k : ℕ} {j : Fin k} {x : TFV k}
    (hx : x ∈ rightVertices j) : x.1 = j := by
  simp [rightVertices] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma fst_of_mem_leftVertices {k : ℕ} {j : Fin k} {x : TFV k}
    (hx : x ∈ leftVertices j) : x.1 = j := by
  simp [leftVertices] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

lemma rightVertices_card {k : ℕ} (j : Fin k) : (rightVertices j).toFinset.card = 5 := by
  simp [rightVertices]

lemma leftVertices_card {k : ℕ} (j : Fin k) : (leftVertices j).toFinset.card = 5 := by
  simp [leftVertices]

lemma joinPredBlock_ne_joinSuccBlock {k : ℕ} (q : Fin (k - 1)) :
    joinPredBlock q ≠ joinSuccBlock q := by
  intro h
  have hv := congrArg Fin.val h
  simp [joinPredBlock, joinSuccBlock] at hv

lemma right_leftVertices_disjoint {k : ℕ} (q : Fin (k - 1)) :
    Disjoint (rightVertices (joinPredBlock q)).toFinset
      (leftVertices (joinSuccBlock q)).toFinset := by
  rw [Finset.disjoint_left]
  intro x hxr hxl
  have hr : x.1 = joinPredBlock q := fst_of_mem_rightVertices (by simpa using hxr)
  have hl : x.1 = joinSuccBlock q := fst_of_mem_leftVertices (by simpa using hxl)
  exact joinPredBlock_ne_joinSuccBlock q (hr.symm.trans hl)

/-- The ten vertices in the even cycle carried by join `q`: five right-port vertices
in the predecessor block and five left-port vertices in the successor block. -/
def joinFiberFinset {k : ℕ} (q : Fin (k - 1)) : Finset (TFV k) :=
  (rightVertices (joinPredBlock q)).toFinset ∪ (leftVertices (joinSuccBlock q)).toFinset

lemma joinFiberFinset_card {k : ℕ} (q : Fin (k - 1)) :
    (joinFiberFinset q).card = 10 := by
  rw [joinFiberFinset, Finset.card_union_of_disjoint (right_leftVertices_disjoint q),
    rightVertices_card, leftVertices_card]

lemma mem_joinFiberFinset {k : ℕ} (q : Fin (k - 1)) (x : TFV k) :
    x ∈ joinFiberFinset q ↔
      x ∈ rightVertices (joinPredBlock q) ∨ x ∈ leftVertices (joinSuccBlock q) := by
  simp [joinFiberFinset]

lemma rightLabel_eq_join_iff {k : ℕ} (j : Fin k) (q : Fin (k - 1)) :
    rightLabel j = Sum.inr q ↔ j = joinPredBlock q := by
  constructor
  · intro h
    by_cases hend : j.val + 1 = k
    · simp [rightLabel, hend] at h
    · simp [rightLabel, hend] at h
      apply Fin.ext
      simp [joinPredBlock]
      exact congrArg Fin.val h
  · intro h
    subst h
    exact rightLabel_joinPredBlock q

lemma leftLabel_eq_join_iff {k : ℕ} (j : Fin k) (q : Fin (k - 1)) :
    leftLabel j = Sum.inr q ↔ j = joinSuccBlock q := by
  constructor
  · intro h
    by_cases hz : j.val = 0
    · simp [leftLabel, hz] at h
    · simp [leftLabel, hz] at h
      apply Fin.ext
      simp [joinSuccBlock]
      have hv : j.val - 1 = q.val := congrArg Fin.val h
      omega
  · intro h
    subst h
    exact leftLabel_joinSuccBlock q

lemma label_eq_join_iff_mem_paths {k : ℕ} (q : Fin (k - 1)) (j : Fin k) (l : Fin 28) :
    label k (j, l) = Sum.inr q ↔
      ((j, l) ∈ rightVertices (joinPredBlock q) ∨
        (j, l) ∈ leftVertices (joinSuccBlock q)) := by
  constructor
  · intro hlab
    by_cases hlong : l.val ∈ longLocals
    · have hl : label k (j, l) = Sum.inl (oddLong j) := by simp [label, hlong]
      rw [hl] at hlab
      contradiction
    · by_cases hshort : l.val ∈ shortLocals
      · have hn : ¬ l.val ∈ longLocals := not_mem_long_of_mem_short hshort
        have hl : label k (j, l) = Sum.inl (oddShort j) := by simp [label, hshort, hn]
        rw [hl] at hlab
        contradiction
      · by_cases hleft : l.val ∈ leftLocals
        · have hnlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_left hleft
          have hnshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_left hleft
          have hl : label k (j, l) = leftLabel j := by
            simp [label, hleft, hnlong, hnshort]
          rw [hl] at hlab
          have hj : j = joinSuccBlock q := (leftLabel_eq_join_iff j q).mp hlab
          right
          subst j
          exact (mem_leftVertices_iff (joinSuccBlock q) l).mpr hleft
        · have hright : l.val ∈ rightLocals :=
            mem_rightLocals_of_not_other hlong hshort hleft
          have hnlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_right hright
          have hnshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_right hright
          have hnleft : ¬ l.val ∈ leftLocals := not_mem_left_of_mem_right hright
          have hl : label k (j, l) = rightLabel j := by
            simp [label, hnlong, hnshort, hnleft]
          rw [hl] at hlab
          have hj : j = joinPredBlock q := (rightLabel_eq_join_iff j q).mp hlab
          left
          subst j
          exact (mem_rightVertices_iff (joinPredBlock q) l).mpr hright
  · intro hm
    rcases hm with hr | hl
    · have hj : j = joinPredBlock q := fst_of_mem_rightVertices hr
      subst j
      have hlocal : l.val ∈ rightLocals := (mem_rightVertices_iff (joinPredBlock q) l).mp hr
      have hnlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_right hlocal
      have hnshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_right hlocal
      have hnleft : ¬ l.val ∈ leftLocals := not_mem_left_of_mem_right hlocal
      have hlabel : label k (joinPredBlock q, l) = rightLabel (joinPredBlock q) := by
        simp [label, hnlong, hnshort, hnleft]
      rw [hlabel, rightLabel_joinPredBlock]
    · have hj : j = joinSuccBlock q := fst_of_mem_leftVertices hl
      subst j
      have hlocal : l.val ∈ leftLocals := (mem_leftVertices_iff (joinSuccBlock q) l).mp hl
      have hnlong : ¬ l.val ∈ longLocals := not_mem_long_of_mem_left hlocal
      have hnshort : ¬ l.val ∈ shortLocals := not_mem_short_of_mem_left hlocal
      have hlabel : label k (joinSuccBlock q, l) = leftLabel (joinSuccBlock q) := by
        simp [label, hlocal, hnlong, hnshort]
      rw [hlabel, leftLabel_joinSuccBlock]

lemma label_eq_join_iff_mem_joinFiberFinset {k : ℕ} (q : Fin (k - 1)) (x : TFV k) :
    label k x = Sum.inr q ↔ x ∈ joinFiberFinset q := by
  rcases x with ⟨j, l⟩
  rw [mem_joinFiberFinset]
  exact label_eq_join_iff_mem_paths q j l

lemma mem_supp_iff_label_eq {k : ℕ} (hk : 1 ≤ k) (x y : TFV k) :
    y ∈ ((graph0 k).connectedComponentMk x).supp ↔ label k y = label k x := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    exact h.elim fun p ↦ label_eq_of_walk p
  · intro h
    exact reachable_of_label_eq hk h

lemma supp_ncard_eq_ten_of_label_join {k : ℕ} (hk : 1 ≤ k) (x : TFV k) (q : Fin (k - 1))
    (hx : label k x = Sum.inr q) :
    ((graph0 k).connectedComponentMk x).supp.ncard = 10 := by
  have hsupp : ((graph0 k).connectedComponentMk x).supp = ↑(joinFiberFinset q) := by
    ext y
    rw [mem_supp_iff_label_eq hk x y, hx]
    exact label_eq_join_iff_mem_joinFiberFinset q y
  rw [hsupp]
  simp [joinFiberFinset_card q]

lemma even_supp_ncard_of_componentLabel_join {k : ℕ} (hk : 1 ≤ k)
    (c : (graph0 k).ConnectedComponent) (q : Fin (k - 1))
    (hc : componentLabel k c = Sum.inr q) : Even c.supp.ncard := by
  exact SimpleGraph.ConnectedComponent.ind (fun x hx ↦ by
    change label k x = Sum.inr q at hx
    rw [supp_ncard_eq_ten_of_label_join hk x q hx]
    exact ⟨5, rfl⟩) c hc

abbrev OddComponent (k : ℕ) :=
  {c : (graph0 k).ConnectedComponent // Odd c.supp.ncard}

lemma exists_oddLabel_of_odd_component {k : ℕ} (hk : 1 ≤ k) (c : OddComponent k) :
    ∃ ol : OddLabel k, componentLabel k c.1 = Sum.inl ol := by
  cases hcl : componentLabel k c.1 with
  | inl ol => exact ⟨ol, rfl⟩
  | inr q =>
      have heven : Even c.1.supp.ncard := even_supp_ncard_of_componentLabel_join hk c.1 q hcl
      exact False.elim ((Nat.not_even_iff_odd.mpr c.2) heven)

noncomputable def oddComponentOddLabel {k : ℕ} (hk : 1 ≤ k) (c : OddComponent k) : OddLabel k :=
  Classical.choose (exists_oddLabel_of_odd_component hk c)

lemma oddComponentOddLabel_spec {k : ℕ} (hk : 1 ≤ k) (c : OddComponent k) :
    componentLabel k c.1 = Sum.inl (oddComponentOddLabel hk c) :=
  Classical.choose_spec (exists_oddLabel_of_odd_component hk c)

lemma oddComponentOddLabel_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (oddComponentOddLabel hk) := by
  intro c d h
  apply Subtype.ext
  apply componentLabel_injective hk
  rw [oddComponentOddLabel_spec hk c, oddComponentOddLabel_spec hk d]
  exact congrArg Sum.inl h

lemma card_oddLabel (k : ℕ) : Nat.card (OddLabel k) = 2 * k + 2 := by
  simp [OddLabel]
  omega

lemma graph0_numOddComponents_le {k : ℕ} (hk : 1 ≤ k) :
    numOddComponents (graph0 k) ≤ 2 * k + 2 := by
  classical
  rw [numOddComponents, Set.ncard_ofPred]
  calc
    Nat.card {c : (graph0 k).ConnectedComponent // Odd c.supp.ncard} ≤ Nat.card (OddLabel k) :=
      Nat.card_le_card_of_injective _ (oddComponentOddLabel_injective hk)
    _ = 2 * k + 2 := card_oddLabel k

/-- Pull an odd component of the transported witness back to product coordinates. -/
noncomputable def oddComponentTransportInverse {k : ℕ}
    (c : {c : (graph k).ConnectedComponent // Odd c.supp.ncard}) : OddComponent k :=
  let e := (graphIso k).connectedComponentEquiv
  ⟨e.symm c.1, by
    have hs := Set.ncard_congr'
      (SimpleGraph.ConnectedComponent.isoEquivSupp (graphIso k) (e.symm c.1))
    rw [Equiv.apply_symm_apply] at hs
    rw [hs]
    exact c.2⟩

lemma oddComponentTransportInverse_injective {k : ℕ} :
    Function.Injective (oddComponentTransportInverse (k := k)) := by
  intro c d h
  apply Subtype.ext
  have hval := congrArg Subtype.val h
  exact ((graphIso k).connectedComponentEquiv.symm.injective hval)

lemma graph_numOddComponents_le_product {k : ℕ} (hk : 1 ≤ k) :
    numOddComponents (graph k) ≤ 2 * k + 2 := by
  classical
  rw [numOddComponents, Set.ncard_ofPred]
  calc
    Nat.card {c : (graph k).ConnectedComponent // Odd c.supp.ncard} ≤ Nat.card (OddLabel k) :=
      Nat.card_le_card_of_injective _
        ((oddComponentOddLabel_injective hk).comp oddComponentTransportInverse_injective)
    _ = 2 * k + 2 := card_oddLabel k

end TwoFactor
end AllieSpec
