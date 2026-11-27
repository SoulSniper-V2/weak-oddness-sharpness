import SnarkOddness.GraphCore

namespace SnarkOddness
namespace Connectivity

open GraphCore

/-- Connectedness in the undirected graph defined by its selected edges. -/
inductive Connected (edges : List Edge) : Nat → Nat → Prop where
  | refl (v) : Connected edges v v
  | edge {e : Edge} : e ∈ edges → Connected edges e.1 e.2
  | symm {u v} : Connected edges u v → Connected edges v u
  | trans {u v w} : Connected edges u v → Connected edges v w → Connected edges u w

theorem Connected.map {edges next : List Edge} {u v : Nat}
    (f : Nat → Nat) (preserves : ∀ e ∈ edges, (f e.1, f e.2) ∈ next)
    (h : Connected edges u v) : Connected next (f u) (f v) := by
  induction h with
  | refl u => exact .refl (f u)
  | edge he => exact .edge (preserves _ he)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Connected.mono {edges next : List Edge} {u v : Nat}
    (includes : ∀ e ∈ edges, e ∈ next)
    (h : Connected edges u v) : Connected next u v :=
  h.map id includes

def respects (edges : List Edge) (label : Nat → Nat) : Prop :=
  ∀ e ∈ edges, label e.1 = label e.2

theorem Connected.same_label {edges : List Edge} {label : Nat → Nat}
    (hr : respects edges label) {u v : Nat} (h : Connected edges u v) :
    label u = label v := by
  induction h with
  | refl => rfl
  | edge he => exact hr _ he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def merge (label : Nat → Nat) (e : Edge) (u : Nat) : Nat :=
  if label u = label e.1 then label e.2 else label u

def componentLabels : List Edge → Nat → Nat
  | [] => id
  | e :: tail => merge (componentLabels tail) e

theorem componentLabels_respects (edges : List Edge) : respects edges (componentLabels edges) := by
  induction edges with
  | nil => simp [respects]
  | cons e es ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [componentLabels, merge]
    · simp only [componentLabels, merge, ih f hf]

theorem connected_of_same_label {edges : List Edge} {u v : Nat}
    (h : componentLabels edges u = componentLabels edges v) : Connected edges u v := by
  induction edges generalizing u v with
  | nil =>
    change u = v at h
    subst v
    exact .refl u
  | cons e tail ih =>
    have lift (a b : Nat) (hab : componentLabels tail a = componentLabels tail b) :
        Connected (e :: tail) a b :=
      (ih hab).mono (fun _ he => List.mem_cons_of_mem _ he)
    have he : Connected (e :: tail) e.1 e.2 := .edge (by simp)
    by_cases hu : componentLabels tail u = componentLabels tail e.1 <;>
      by_cases hv : componentLabels tail v = componentLabels tail e.1 <;>
      simp [componentLabels, merge, hu, hv] at h
    · exact lift u v (hu.trans hv.symm)
    · exact .trans (lift u e.1 hu) (.trans he (lift e.2 v h))
    · exact .trans (lift u e.2 h) (.trans he.symm (lift e.1 v hv.symm))
    · exact lift u v h

/-- The algorithm merges exactly the components of the undirected edge relation. -/
theorem componentLabels_iff (edges : List Edge) (u v : Nat) :
    componentLabels edges u = componentLabels edges v ↔ Connected edges u v :=
  ⟨connected_of_same_label, Connected.same_label (componentLabels_respects edges)⟩

theorem connected_to_componentLabel (edges : List Edge) (v : Nat) :
    Connected edges v (componentLabels edges v) := by
  induction edges generalizing v with
  | nil => exact .refl v
  | cons e tail ih =>
    have lift (u : Nat) : Connected (e :: tail) u (componentLabels tail u) :=
      (ih u).mono (fun _ he => List.mem_cons_of_mem _ he)
    by_cases heq : componentLabels tail v = componentLabels tail e.1
    · simp only [componentLabels, merge, ite_eq_left heq]
      have h := (connected_of_same_label heq).mono
        (fun _ he => List.mem_cons_of_mem e he)
      exact .trans h (.trans (.edge (by simp)) (lift e.2))
    · simpa [componentLabels, merge, heq] using lift v

theorem componentLabel_is_root (edges : List Edge) (v : Nat) :
    componentLabels edges (componentLabels edges v) = componentLabels edges v :=
  ((componentLabels_iff edges v (componentLabels edges v)).2
    (connected_to_componentLabel edges v)).symm

theorem componentLabel_lt (edges : List Edge) (n v : Nat) (hv : v < n)
    (h : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) : componentLabels edges v < n := by
  induction edges generalizing v with
  | nil => exact hv
  | cons e tail ih =>
    have htail (f : Edge) (hf : f ∈ tail) : f.1 < n ∧ f.2 < n :=
      h f (List.mem_cons_of_mem _ hf)
    have he := h e (by simp)
    unfold componentLabels merge
    split
    · exact ih e.2 he.2 htail
    · exact ih v hv htail

/-- The array-backed implementation is used for certificate replay. -/
def componentTable (n : Nat) : List Edge → Array Nat
  | [] => (List.range n).toArray
  | e :: tail =>
    let previous := componentTable n tail
    let oldLabel := previous[e.1]?.getD 0
    let newLabel := previous[e.2]?.getD 0
    previous.map (fun value => if value = oldLabel then newLabel else value)

theorem componentTable_size (n : Nat) (edges : List Edge) :
    (componentTable n edges).size = n := by
  induction edges with
  | nil => simp [componentTable]
  | cons e tail ih => simp [componentTable, ih]

theorem componentTable_correct (n : Nat) (edges : List Edge) (v : Nat)
    (hv : v < n) (h : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    (componentTable n edges)[v]?.getD 0 = componentLabels edges v := by
  induction edges generalizing v with
  | nil => simp [componentTable, componentLabels, hv]
  | cons e tail ih =>
    have he := h e (by simp)
    have htail (f : Edge) (hf : f ∈ tail) : f.1 < n ∧ f.2 < n :=
      h f (List.mem_cons_of_mem _ hf)
    have hindex (u : Nat) (hu : u < n) : u < (componentTable n tail).size := by
      simpa [componentTable_size] using hu
    simp only [componentTable, Array.getElem?_map,
      Array.getElem?_eq_getElem (hindex v hv), Option.map_some, Option.getD_some,
      componentLabels, merge]
    rw [ih e.1 he.1 htail, ih e.2 he.2 htail]
    rw [← ih v hv htail]
    simp [Array.getElem?_eq_getElem (hindex v hv)]

def componentSize (edges : List Edge) (vertices : List Nat) (v : Nat) : Nat :=
  vertices.countP (fun u => decide (componentLabels edges u = componentLabels edges v))

def oddComponent (edges : List Edge) (vertices : List Nat) (v : Nat) : Prop :=
  componentSize edges vertices v % 2 = 1

instance (edges : List Edge) (vertices : List Nat) (v : Nat) :
    Decidable (oddComponent edges vertices v) :=
  inferInstanceAs (Decidable (componentSize edges vertices v % 2 = 1))

def sealed (edges : List Edge) (inside : Nat → Bool) : Prop :=
  ∀ e ∈ edges, inside e.1 = inside e.2

theorem Connected.stays_in_sealed {edges : List Edge} {inside : Nat → Bool}
    (hs : sealed edges inside) {u v : Nat} (h : Connected edges u v) :
    inside u = inside v := by
  induction h with
  | refl => rfl
  | edge he => exact hs _ he
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A component in a sealed vertex set is unchanged if all edges outside that
set are removed. This is why a closed component of a block survives a join. -/
theorem connected_filter_sealed {edges : List Edge} {inside : Nat → Bool}
    (hs : sealed edges inside) {u v : Nat} (hu : inside u = true) :
    Connected (edges.filter (fun e => inside e.1)) u v ↔ Connected edges u v := by
  constructor
  · intro h
    exact h.mono (fun _ he => (List.mem_filter.mp he).1)
  · intro h
    induction h with
    | refl u => exact .refl u
    | edge he =>
      exact .edge (List.mem_filter.mpr ⟨he, hu⟩)
    | symm h ih =>
      exact .symm (ih ((h.stays_in_sealed hs).trans hu))
    | trans left right ih₁ ih₂ =>
      exact .trans (ih₁ hu) (ih₂ ((left.stays_in_sealed hs).symm.trans hu))

/-- Removing all other vertices of a sealed set preserves the size of each of
its components, including singleton components. -/
theorem componentSize_filter_sealed (edges : List Edge) (vertices : List Nat)
    (inside : Nat → Bool) (hs : sealed edges inside) (v : Nat) (hv : inside v = true) :
    componentSize (edges.filter (fun e => inside e.1)) (vertices.filter inside) v =
      componentSize edges vertices v := by
  unfold componentSize
  rw [List.countP_filter]
  apply countP_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [componentLabels_iff, componentLabels_iff]
  constructor
  · intro ⟨hc, hu⟩
    exact (connected_filter_sealed hs hu).mp hc
  · intro hc
    have hu := (hc.stays_in_sealed hs).trans hv
    exact ⟨(connected_filter_sealed hs hu).mpr hc, hu⟩

/-- Adding edges away from a given component preserves that component. -/
theorem connected_of_no_touch (original expanded : List Edge) (r v : Nat)
    (hincludes : original ⊆ expanded)
    (haway : ∀ e ∈ expanded, e ∉ original →
      ¬ Connected original r e.1 ∧ ¬ Connected original r e.2) :
    Connected expanded r v ↔ Connected original r v := by
  let inside (u : Nat) := decide (componentLabels original r = componentLabels original u)
  have hseal : sealed expanded inside := by
    intro e he
    by_cases hold : e ∈ original
    · have heq := componentLabels_respects original e hold
      simp [inside, heq]
    · obtain ⟨hleft, hright⟩ := haway e he hold
      have hl : componentLabels original r ≠ componentLabels original e.1 :=
        fun h => hleft ((componentLabels_iff original r e.1).mp h)
      have hr : componentLabels original r ≠ componentLabels original e.2 :=
        fun h => hright ((componentLabels_iff original r e.2).mp h)
      simp [inside, hl, hr]
  constructor
  · intro hc
    have hsub : expanded.filter (fun e => inside e.1) ⊆ original := by
      intro e he
      obtain ⟨he, hin⟩ := List.mem_filter.mp he
      by_cases hold : e ∈ original
      · exact hold
      · have hh : componentLabels original r = componentLabels original e.1 := of_decide_eq_true hin
        exact False.elim ((haway e he hold).1 ((componentLabels_iff original r e.1).mp hh))
    exact ((connected_filter_sealed hseal (by simp [inside])).mpr hc).mono hsub
  · intro hc
    exact hc.mono hincludes

theorem componentSize_of_no_touch (original expanded : List Edge) (vs : List Nat) (r : Nat)
    (hincludes : original ⊆ expanded)
    (haway : ∀ e ∈ expanded, e ∉ original →
      ¬ Connected original r e.1 ∧ ¬ Connected original r e.2) :
    componentSize original vs r = componentSize expanded vs r := by
  unfold componentSize
  apply countP_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, componentLabels_iff]
  have h := connected_of_no_touch original expanded r u hincludes haway
  exact ⟨fun c => (h.mpr c.symm).symm, fun c => (h.mp c.symm).symm⟩

theorem connected_map_iff (edges : List Edge) (f inv : Nat → Nat)
    (hinv : ∀ n, inv (f n) = n) (u v : Nat) :
    Connected (edges.map (fun e => (f e.1, f e.2))) (f u) (f v) ↔ Connected edges u v := by
  constructor
  · intro h
    have hpreserves (e : Edge) (he : e ∈ edges.map (fun e => (f e.1, f e.2))) :
        (inv e.1, inv e.2) ∈ edges := by
      obtain ⟨src, hsrc, rfl⟩ := List.mem_map.mp he
      simpa only [hinv] using hsrc
    simpa only [hinv] using h.map inv hpreserves
  · intro h
    exact h.map f (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩)

theorem componentSize_map (edges : List Edge) (vertices : List Nat) (f inv : Nat → Nat)
    (hinv : ∀ n, inv (f n) = n) (r : Nat) :
    componentSize (edges.map (fun e => (f e.1, f e.2))) (vertices.map f) (f r) =
      componentSize edges vertices r := by
  unfold componentSize
  rw [List.countP_map]
  apply countP_congr
  intro u _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_def, decide_eq_true_eq, componentLabels_iff]
  exact connected_map_iff edges f inv hinv u r

def oddRoots (n : Nat) (edges : List Edge) : List Nat :=
  (List.range n).filter (fun v =>
    decide (componentLabels edges v = v) && decide (oddComponent edges (List.range n) v))

/-- A list of vertices in distinct odd components certifies a lower bound on
the actual number of odd components. -/
theorem oddRoots_lower_of_representatives (n : Nat) (edges : List Edge)
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (representatives : List Nat)
    (distinct : representatives.Pairwise (fun u v => ¬ Connected edges u v))
    (hodd : ∀ v ∈ representatives, v < n ∧ oddComponent edges (List.range n) v) :
    representatives.length ≤ (oddRoots n edges).length := by
  have hn : (representatives.map (componentLabels edges)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply distinct.imp
    intro u v h huv
    exact h ((componentLabels_iff edges u v).mp huv)
  have hsubset : representatives.map (componentLabels edges) ⊆ oddRoots n edges := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hbound, hcomp⟩ := hodd v hv
    have hroot := componentLabel_is_root edges v
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (componentLabel_lt edges n v hbound hfit), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true hroot, decide_eq_true ?_⟩
    simpa only [oddComponent, componentSize, hroot] using hcomp
  simpa only [List.length_map] using hn.length_le_of_subset hsubset

end Connectivity
end SnarkOddness
