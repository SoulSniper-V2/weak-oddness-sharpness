import Mathlib.Combinatorics.SimpleGraph.Finite
import SnarkOddness.CutParity
import AllieSpec.EvenFactor.ListModel

/-! # Canonical edge lists of finite simple graphs. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The selected edges of a finite simple graph, using the canonical increasing orientation. -/
noncomputable def graphEdges (n : Nat) (G : SimpleGraph (Fin n)) : List Edge := by
  classical
  exact (allSimpleEdges n).filter fun e =>
    if h : e.1 < n ∧ e.2 < n then
      decide (G.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩)
    else false

theorem mem_graphEdges_pair {u v : Nat} (hu : u < n) (hv : v < n) :
    (u, v) ∈ graphEdges n G ↔
      u < v ∧ G.Adj (⟨u, hu⟩ : Fin n) (⟨v, hv⟩ : Fin n) := by
  classical
  unfold graphEdges
  constructor
  · intro hmem
    obtain ⟨hall, hsel⟩ := List.mem_filter.mp hmem
    have hb := (mem_allSimpleEdges).mp hall
    have hlt : u < v := hb.2.2
    have hcond := hsel
    rw [dif_pos ⟨hu, hv⟩] at hcond
    exact ⟨hlt, of_decide_eq_true hcond⟩
  · rintro ⟨hlt, hadj⟩
    apply List.mem_filter.mpr
    constructor
    · exact mem_allSimpleEdges.mpr ⟨hu, hv, hlt⟩
    · rw [dif_pos ⟨hu, hv⟩]
      exact decide_eq_true hadj


theorem CutParity_degree_eq_countP_incident (edges : List Edge) (x : Nat)
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2) :
    CutParity.degree edges x =
      edges.countP fun e => decide (e.1 = x ∨ e.2 = x) := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
      have heloop : e.1 ≠ e.2 := hloop e (by simp)
      have htail : ∀ f ∈ tail, f.1 ≠ f.2 := fun f hf => hloop f (by simp [hf])
      rw [CutParity.degree, CutParity.incidences, List.count_cons, List.count_cons,
        List.countP_cons]
      have hdeg : List.count x (CutParity.incidences tail) = CutParity.degree tail x := rfl
      rw [hdeg, ih htail]
      by_cases h1 : e.1 = x
      · by_cases h2 : e.2 = x
        · exact False.elim (heloop (h1.trans h2.symm))
        · simp [h1, h2]
      · by_cases h2 : e.2 = x
        · simp [h1, h2]
        · simp [h1, h2]

theorem graphEdges_fit :
    ∀ e ∈ graphEdges n G, e.1 < n ∧ e.2 < n := by
  intro e he
  exact allSimpleEdges_fit e (List.mem_filter.mp he).1

theorem graphEdges_nodup : (graphEdges n G).Nodup :=
  (nodup_allSimpleEdges n).filter _

theorem graphEdges_edge_iff (u v : Fin n) :
    G.Adj u v ↔ ((u.1, v.1) ∈ graphEdges n G ∨ (v.1, u.1) ∈ graphEdges n G) := by
  classical
  constructor
  · intro hadj
    have hne : u.1 ≠ v.1 := by
      intro huv
      exact hadj.ne (Fin.ext huv)
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · left
      exact (mem_graphEdges_pair u.2 v.2).mpr ⟨hlt, hadj⟩
    · contradiction
    · right
      exact (mem_graphEdges_pair v.2 u.2).mpr ⟨hgt, hadj.symm⟩
  · intro h
    cases h with
    | inl hmem =>
        exact ((mem_graphEdges_pair u.2 v.2).mp hmem).2
    | inr hmem =>
        exact ((mem_graphEdges_pair v.2 u.2).mp hmem).2.symm

theorem graphEdges_incident_count_eq_degree [DecidableRel G.Adj] {x : Nat} (hx : x < n) :
    ((graphEdges n G).countP fun e => decide (e.1 = x ∨ e.2 = x)) =
      G.degree ⟨x, hx⟩ := by
  classical
  let xv : Fin n := ⟨x, hx⟩
  let incidentSet :=
    (graphEdges n G).toFinset.filter fun e => e.1 = x ∨ e.2 = x
  have hcount : ((graphEdges n G).countP fun e => decide (e.1 = x ∨ e.2 = x)) =
      incidentSet.card := by
    dsimp [incidentSet]
    exact ((graphEdges_nodup (n := n) (G := G)).card_eq_countP).symm
  rw [hcount, ← SimpleGraph.card_neighborFinset_eq_degree]
  dsimp [xv]
  apply Finset.card_bij
    (fun e he =>
      let y := if e.1 = x then e.2 else e.1
      ⟨y, by
        change (if e.1 = x then e.2 else e.1) < n
        have he' := Finset.mem_filter.mp he
        have hemem : e ∈ graphEdges n G := by
          simpa using he'.1
        have hb := graphEdges_fit e hemem
        by_cases hfirst : e.1 = x
        · simpa [hfirst] using hb.2
        · have hsecond : e.2 = x := he'.2.resolve_left hfirst
          simpa [hfirst, hsecond] using hb.1⟩)
  · intro e he
    have he' := Finset.mem_filter.mp he
    have hemem : e ∈ graphEdges n G := by
      simpa using he'.1
    have hb := graphEdges_fit e hemem
    have hadj : G.Adj ⟨e.1, hb.1⟩ ⟨e.2, hb.2⟩ :=
      ((mem_graphEdges_pair (G := G) hb.1 hb.2).mp hemem).2
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hfirst : e.1 = x
    · have hstart : (⟨x, hx⟩ : Fin n) = ⟨e.1, hb.1⟩ := by
        exact Fin.ext hfirst.symm
      have hother : (⟨if e.1 = x then e.2 else e.1, by
          have hb' := graphEdges_fit e hemem
          by_cases hf : e.1 = x
          · simpa [hf] using hb'.2
          · have hs : e.2 = x := he'.2.resolve_left hf
            simpa [hf, hs] using hb'.1⟩ : Fin n) = ⟨e.2, hb.2⟩ := by
        exact Fin.ext (by simp [hfirst])
      rw [hstart, hother]
      exact hadj
    · have hsecond : e.2 = x := he'.2.resolve_left hfirst
      have hstart : (⟨x, hx⟩ : Fin n) = ⟨e.2, hb.2⟩ := by
        exact Fin.ext hsecond.symm
      have hother : (⟨if e.1 = x then e.2 else e.1, by
          have hb' := graphEdges_fit e hemem
          by_cases hf : e.1 = x
          · simpa [hf] using hb'.2
          · have hs : e.2 = x := he'.2.resolve_left hf
            simpa [hf, hs] using hb'.1⟩ : Fin n) = ⟨e.1, hb.1⟩ := by
        exact Fin.ext (by simp [hfirst])
      rw [hstart, hother]
      exact hadj.symm
  · intro e₁ he₁ e₂ he₂ hEq
    have hm₁ := Finset.mem_filter.mp he₁
    have hm₂ := Finset.mem_filter.mp he₂
    have hl₁ : e₁.1 < e₁.2 := by
      have hemem : e₁ ∈ graphEdges n G := by simpa using hm₁.1
      have hb := graphEdges_fit e₁ hemem
      exact ((mem_graphEdges_pair (G := G) hb.1 hb.2).mp hemem).1
    have hl₂ : e₂.1 < e₂.2 := by
      have hemem : e₂ ∈ graphEdges n G := by simpa using hm₂.1
      have hb := graphEdges_fit e₂ hemem
      exact ((mem_graphEdges_pair (G := G) hb.1 hb.2).mp hemem).1
    have hval : (if e₁.1 = x then e₁.2 else e₁.1) =
        (if e₂.1 = x then e₂.2 else e₂.1) := congrArg Fin.val hEq
    by_cases h₁ : e₁.1 = x <;> by_cases h₂ : e₂.1 = x
    · have hsec₁ : e₂.1 = x := h₂
      have hy : e₁.2 = e₂.2 := by simpa [h₁, h₂] using hval
      exact Prod.ext (h₁.trans h₂.symm) hy
    · have hsec₂ : e₂.2 = x := hm₂.2.resolve_left h₂
      have hy : e₁.2 = e₂.1 := by simpa [h₁, h₂] using hval
      omega
    · have hsec₁ : e₁.2 = x := hm₁.2.resolve_left h₁
      have hy : e₁.1 = e₂.2 := by simpa [h₁, h₂] using hval
      omega
    · have hsec₁ : e₁.2 = x := hm₁.2.resolve_left h₁
      have hsec₂ : e₂.2 = x := hm₂.2.resolve_left h₂
      have hy : e₁.1 = e₂.1 := by simpa [h₁, h₂] using hval
      exact Prod.ext hy (hsec₁.trans hsec₂.symm)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hne : x ≠ w.1 := by
      intro h
      exact hw.ne (Fin.ext h)
    rcases lt_trichotomy x w.1 with hlt | heq | hgt
    · refine ⟨(x, w.1), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · simpa using (mem_graphEdges_pair (G := G) hx w.2).mpr ⟨hlt, hw⟩
        · exact Or.inl rfl
      · simp
    · contradiction
    · refine ⟨(w.1, x), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · simpa using (mem_graphEdges_pair (G := G) w.2 hx).mpr ⟨hgt, hw.symm⟩
        · exact Or.inr rfl
      · have hwx : w.1 ≠ x := by omega
        simp [hwx]

theorem graphEdges_cutDegree_eq_degree [DecidableRel G.Adj] {x : Nat} (hx : x < n) :
    CutParity.degree (graphEdges n G) x = G.degree ⟨x, hx⟩ := by
  rw [CutParity_degree_eq_countP_incident]
  · exact graphEdges_incident_count_eq_degree (G := G) hx
  · intro e he
    have hb := graphEdges_fit (G := G) e he
    have hlt := ((mem_graphEdges_pair (G := G) hb.1 hb.2).mp he).1
    omega

theorem graphEdges_cutDegree_even [DecidableRel G.Adj] {x : Nat} (hx : x < n)
    (hdeg : Even (G.degree ⟨x, hx⟩)) :
    CutParity.degree (graphEdges n G) x % 2 = 0 := by
  rw [graphEdges_cutDegree_eq_degree (G := G) hx]
  exact Nat.even_iff.mp hdeg

end EvenFactor
end AllieSpec
