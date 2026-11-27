import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import SnarkOddness.Connectivity

/-!
# List-edge models of finite simple graphs

The legacy kernel certificates reason about undirected graphs presented as lists of
natural-number edges.  This file is the one-way bridge used by the even-factor proof:
distinct odd list-components certify at least as many odd connected components of the
corresponding `SimpleGraph`.
-/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore

/-- Every unordered pair of distinct vertices of `Fin n`, exactly once and in increasing order. -/
def allSimpleEdges (n : Nat) : List Edge :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => decide (u < v)).map fun v => (u, v)

theorem mem_allSimpleEdges {n u v : Nat} :
    (u, v) ∈ allSimpleEdges n ↔ u < n ∧ v < n ∧ u < v := by
  constructor
  · intro h
    unfold allSimpleEdges at h
    rcases List.mem_flatMap.mp h with ⟨u', hu', hmem⟩
    rcases List.mem_map.mp hmem with ⟨v', hv', hp⟩
    cases hp
    obtain ⟨hvrange, hlt⟩ := List.mem_filter.mp hv'
    exact ⟨List.mem_range.mp hu', List.mem_range.mp hvrange, of_decide_eq_true hlt⟩
  · rintro ⟨hu, hv, huv⟩
    unfold allSimpleEdges
    apply List.mem_flatMap.mpr
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    apply List.mem_map.mpr
    refine ⟨v, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true huv⟩

theorem nodup_allSimpleEdges (n : Nat) : (allSimpleEdges n).Nodup := by
  unfold allSimpleEdges
  rw [List.nodup_flatMap]
  constructor
  · intro u hu
    exact (List.filter_sublist.nodup List.nodup_range).map <|
      Function.LeftInverse.injective (fun b => (rfl : (u, b).2 = b))
  · exact List.nodup_range.imp fun {u₁ u₂} hne x hx₁ hx₂ => by
      rcases List.mem_map.mp hx₁ with ⟨v₁, hv₁, h₁⟩
      rcases List.mem_map.mp hx₂ with ⟨v₂, hv₂, h₂⟩
      exact hne (congrArg Prod.fst (h₁.trans h₂.symm))

theorem allSimpleEdges_fit {n : Nat} :
    ∀ e ∈ allSimpleEdges n, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨u, v⟩ := e
  have h := (mem_allSimpleEdges).mp he
  exact ⟨h.1, h.2.1⟩

/-- Counting a natural predicate over `0, …, n-1` is the same as counting it over `Fin n`. -/
theorem countP_range_eq_card_fin_filter (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    (List.range n).countP (fun u => decide (p u)) =
      (Finset.univ.filter fun x : Fin n => p x.1).card := by
  have hcount : (List.range n).countP (fun u => decide (p u)) =
      ((Finset.range n).filter fun u => p u).card := by
    rw [← List.Nodup.card_eq_countP List.nodup_range]
    congr 1
    ext u
    simp
  rw [hcount]
  apply Finset.card_bij
    (fun u hu => ⟨u, Finset.mem_range.mp (Finset.mem_filter.mp hu).1⟩)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hu).2
  · intro u₁ hu₁ u₂ hu₂ h
    exact congrArg Fin.val h
  · intro x hx
    refine ⟨x.1, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · rfl

section GraphModel

variable {n : Nat} {G : SimpleGraph (Fin n)} {edges : List Edge}
variable (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
variable (hedge : ∀ u v : Fin n,
  G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges))

theorem connected_bounds_iff (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    ∀ {u v : Nat}, Connected edges u v → (u < n ↔ v < n) := by
  intro u v h
  induction h with
  | refl u => exact Iff.rfl
  | edge he =>
      obtain ⟨h₁, h₂⟩ := hfit _ he
      exact ⟨fun _ => h₂, fun _ => h₁⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listConnected_to_reachable
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)) :
    ∀ {u v : Nat}, Connected edges u v →
    ∀ (hu : u < n) (hv : v < n), G.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro u v h
  induction h with
  | refl u =>
      intro hu hv
      exact SimpleGraph.Reachable.rfl
  | @edge e he =>
      intro hu hv
      exact ((hedge ⟨e.1, hu⟩ ⟨e.2, hv⟩).mpr (Or.inl he)).reachable
  | symm h ih =>
      intro hu hv
      exact (ih hv hu).symm
  | @trans a b c hleft hright ih₁ ih₂ =>
      intro ha hc
      have hb : b < n := (connected_bounds_iff hfit hleft).mp ha
      exact (ih₁ ha hb).trans (ih₂ hb hc)

theorem reachable_to_listConnected
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges))
    {u v : Fin n} (h : G.Reachable u v) :
    Connected edges u.1 v.1 := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact Connected.refl _
  | cons hadj p ih =>
      rename_i x y z
      have hxy : Connected edges x.1 y.1 := by
        have hm := (hedge x y).mp hadj
        cases hm with
        | inl hmem => exact Connected.edge hmem
        | inr hmem => exact (Connected.edge hmem).symm
      exact hxy.trans ih

theorem listConnected_iff_reachable
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges))
    (u v : Fin n) :
    Connected edges u.1 v.1 ↔ G.Reachable u v := by
  constructor
  · intro h
    have h' := listConnected_to_reachable hfit hedge h u.2 v.2
    simpa using h'
  · exact reachable_to_listConnected hedge

theorem oddRoot_mem_properties {r : Nat} (hr : r ∈ oddRoots n edges) :
    r < n ∧ componentLabels edges r = r ∧ oddComponent edges (List.range n) r := by
  obtain ⟨hrange, hprop⟩ := List.mem_filter.mp hr
  have hprop' : decide (componentLabels edges r = r) = true ∧
      decide (oddComponent edges (List.range n) r) = true := by
    rwa [Bool.and_eq_true] at hprop
  obtain ⟨hself, hodd⟩ := hprop'
  exact ⟨List.mem_range.mp hrange, of_decide_eq_true hself, of_decide_eq_true hodd⟩

def oddRootVertex {r : Nat} (hr : r ∈ oddRoots n edges) : Fin n :=
  ⟨r, (oddRoot_mem_properties (edges := edges) hr).1⟩

theorem supp_ncard_eq_componentSize
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges))
    {r : Nat} (hr : r ∈ oddRoots n edges) :
    (G.connectedComponentMk (oddRootVertex (edges := edges) hr)).supp.ncard =
      componentSize edges (List.range n) r := by
  classical
  obtain ⟨hrlt, hrroot, hodd⟩ := oddRoot_mem_properties (n := n) (edges := edges) hr
  have hset : (G.connectedComponentMk (oddRootVertex (edges := edges) hr)).supp =
      {x : Fin n | componentLabels edges x.1 = r} := by
    ext x
    constructor
    · intro hx
      have hreach : G.Reachable x (oddRootVertex (edges := edges) hr) := by
        exact SimpleGraph.ConnectedComponent.exact hx
      have hc := (reachable_to_listConnected hedge hreach)
      have hlab := (componentLabels_iff edges x.1 r).mpr hc
      rwa [hrroot] at hlab
    · intro hx
      have hc : Connected edges x.1 r := by
        rw [← hrroot] at hx
        exact (componentLabels_iff edges x.1 r).mp hx
      have hreach := (listConnected_iff_reachable hfit hedge x
        (oddRootVertex (edges := edges) hr)).mp hc
      exact SimpleGraph.ConnectedComponent.sound hreach
  rw [hset]
  unfold componentSize
  rw [countP_range_eq_card_fin_filter]
  rw [← Nat.card_coe_set_eq]
  rw [Nat.card_eq_fintype_card]
  simpa [hrroot] using Fintype.card_subtype (fun x : Fin n => componentLabels edges x.1 = r)

theorem oddRoot_component_odd
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges))
    {r : Nat} (hr : r ∈ oddRoots n edges) :
    Odd ((G.connectedComponentMk (oddRootVertex (edges := edges) hr)).supp.ncard) := by
  obtain ⟨hrlt, hrroot, hodd⟩ := oddRoot_mem_properties (n := n) (edges := edges) hr
  rw [supp_ncard_eq_componentSize hfit hedge hr]
  exact Nat.odd_iff.mpr hodd

theorem oddRoots_length_le_numOddComponents
    (hfit : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (hedge : ∀ u v : Fin n,
      G.Adj u v ↔ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)) :
    (oddRoots n edges).length ≤ G.oddComponents.ncard := by
  classical
  let L := oddRoots n edges
  have hnodup : L.Nodup := by
    dsimp [L, oddRoots]
    exact List.filter_sublist.nodup List.nodup_range
  let f : Fin L.length → {c : G.ConnectedComponent // Odd c.supp.ncard} := fun i =>
    let r := L.get i
    have hrmem : r ∈ L := List.get_mem L i
    have hr : r ∈ oddRoots n edges := by simpa [L] using hrmem
    ⟨G.connectedComponentMk (oddRootVertex (edges := edges) hr),
      oddRoot_component_odd hfit hedge hr⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hcomp :
        G.connectedComponentMk (oddRootVertex (edges := edges)
          (show L.get i ∈ oddRoots n edges from by
            simpa [L] using List.get_mem L i)) =
        G.connectedComponentMk (oddRootVertex (edges := edges)
          (show L.get j ∈ oddRoots n edges from by
            simpa [L] using List.get_mem L j)) := by
      exact congrArg Subtype.val hij
    have hreach := SimpleGraph.ConnectedComponent.exact hcomp
    have hc := reachable_to_listConnected hedge hreach
    have hi := oddRoot_mem_properties (n := n) (edges := edges)
      (show L.get i ∈ oddRoots n edges from by simpa [L] using List.get_mem L i)
    have hj := oddRoot_mem_properties (n := n) (edges := edges)
      (show L.get j ∈ oddRoots n edges from by simpa [L] using List.get_mem L j)
    have hlab := (componentLabels_iff edges (L.get i) (L.get j)).mpr hc
    rw [hi.2.1, hj.2.1] at hlab
    exact (hnodup.get_inj_iff).mp hlab
  have hle := Nat.card_le_card_of_injective f hinj
  dsimp [L] at hle
  rw [Nat.card_fin] at hle
  exact hle

end GraphModel

end EvenFactor
end AllieSpec
