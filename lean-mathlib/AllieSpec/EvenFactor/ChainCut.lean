import AllieSpec.Chain
import AllieSpec.EvenFactor.GraphEdges

/-! # Cut structure of canonical edge lists of subgraphs of the chain. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore

theorem crossing_range_of_sorted (C u v : Nat) (huv : u < v) :
    CutParity.crossing (List.range C) (u, v) = true ↔ u < C ∧ C ≤ v := by
  unfold CutParity.crossing
  simp [List.mem_range]
  by_cases hu : u < C <;> by_cases hv : v < C <;> simp [hu, hv] <;> omega

theorem spec_deg_eq_degree {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : deg G v = G.degree v := by
  exact SimpleGraph.ncard_neighborSet G v


theorem div28_le_of_lt_boundary {x j : Nat} (h : x < 28 * (j + 1)) :
    x / 28 ≤ j := by
  have hx : x / 28 < j + 1 := by
    rw [Nat.div_lt_iff_lt_mul (show 0 < 28 by decide), Nat.mul_comm (j + 1) 28]
    exact h
  omega

theorem boundary_le_div28 {x j : Nat} (h : 28 * (j + 1) ≤ x) :
    j + 1 ≤ x / 28 := by
  by_contra hnot
  have hxdiv : x / 28 < j + 1 := Nat.lt_of_not_ge hnot
  have hxlt0 : x < (j + 1) * 28 :=
    (Nat.div_lt_iff_lt_mul (show 0 < 28 by decide)).mp hxdiv
  have hxlt : x < 28 * (j + 1) := by
    rwa [Nat.mul_comm (j + 1) 28] at hxlt0
  omega

/-- The two edges crossing a block-boundary cut of the chain, in canonical order. -/
def joinEdge19 (j : Nat) : Edge :=
  (28 * j + 19, 28 * (j + 1) + 1)

def joinEdge20 (j : Nat) : Edge :=
  (28 * j + 20, 28 * (j + 1) + 2)

theorem chain_crossing_edge_eq_join {k j u v : Nat}
    {H : SimpleGraph (Fin (28 * k))} [DecidableRel H.Adj]
    (hsub : H ≤ chainGraph k)
    (hmem : (u, v) ∈ graphEdges (28 * k) H)
    (hcross : CutParity.crossing (List.range (28 * (j + 1))) (u, v) = true) :
    (u, v) = joinEdge19 j ∨ (u, v) = joinEdge20 j := by
  have hb := graphEdges_fit (n := 28 * k) (G := H) (u, v) hmem
  have huv : u < v := ((mem_graphEdges_pair (n := 28 * k) (G := H) hb.1 hb.2).mp hmem).1
  have hadjH : H.Adj (⟨u, hb.1⟩ : Fin (28 * k)) (⟨v, hb.2⟩ : Fin (28 * k)) :=
    ((mem_graphEdges_pair (n := 28 * k) (G := H) hb.1 hb.2).mp hmem).2
  have hadjChain : (chainGraph k).Adj (⟨u, hb.1⟩ : Fin (28 * k)) (⟨v, hb.2⟩ : Fin (28 * k)) :=
    hsub hadjH
  obtain ⟨_, hrel⟩ := (chainGraph_adj k _ _).mp hadjChain
  have hcut : u < 28 * (j + 1) ∧ 28 * (j + 1) ≤ v :=
    (crossing_range_of_sorted _ _ _ huv).mp hcross
  have huDecomp : u = 28 * (u / 28) + u % 28 := (Nat.div_add_mod u 28).symm
  have hvDecomp : v = 28 * (v / 28) + v % 28 := (Nat.div_add_mod v 28).symm
  have huMod : u % 28 < 28 := Nat.mod_lt _ (by decide)
  have hvMod : v % 28 < 28 := Nat.mod_lt _ (by decide)
  have same_block_impossible {x y : Nat}
      (hcutxy : x < 28 * (j + 1) ∧ 28 * (j + 1) ≤ y)
      (hsame : x / 28 = y / 28) : False := by
    have hxle : x / 28 ≤ j := div28_le_of_lt_boundary hcutxy.1
    have hxD : x = 28 * (x / 28) + x % 28 := (Nat.div_add_mod x 28).symm
    have hyD : y = 28 * (y / 28) + y % 28 := (Nat.div_add_mod y 28).symm
    have hyM : y % 28 < 28 := Nat.mod_lt _ (by decide)
    omega
  rcases hrel with hforward | hreverse
  · rcases hforward with hinternal | hjoin
    · have hsame : u / 28 = v / 28 := hinternal.1
      exact False.elim (same_block_impossible hcut hsame)
    · obtain ⟨hvdiv0, hpair⟩ := hjoin
      have hvdiv : v / 28 = u / 28 + 1 := hvdiv0
      have hule : u / 28 ≤ j := div28_le_of_lt_boundary hcut.1
      have hvge : j + 1 ≤ v / 28 := boundary_le_div28 hcut.2
      have hdivu : u / 28 = j := by omega
      have hdivv : v / 28 = j + 1 := by omega
      rcases hpair with ⟨humod0, hvmod0⟩ | ⟨humod0, hvmod0⟩
      · have humod : u % 28 = 19 := humod0
        have hvmod : v % 28 = 1 := hvmod0
        left
        unfold joinEdge19
        exact Prod.ext (by omega) (by omega)
      · have humod : u % 28 = 20 := humod0
        have hvmod : v % 28 = 2 := hvmod0
        right
        unfold joinEdge20
        exact Prod.ext (by omega) (by omega)
  · rcases hreverse with hinternal | hjoin
    · have hsame0 : v / 28 = u / 28 := hinternal.1
      have hsame : u / 28 = v / 28 := hsame0.symm
      exact False.elim (same_block_impossible hcut hsame)
    · obtain ⟨hudiv0, hpair⟩ := hjoin
      have hudiv : u / 28 = v / 28 + 1 := hudiv0
      omega

theorem joinEdge19_crossing (j : Nat) :
    CutParity.crossing (List.range (28 * (j + 1))) (joinEdge19 j) = true := by
  have huv : (joinEdge19 j).1 < (joinEdge19 j).2 := by
    dsimp [joinEdge19]
    omega
  exact (crossing_range_of_sorted _ _ _ huv).mpr ⟨by dsimp [joinEdge19, joinEdge20]; omega, by dsimp [joinEdge19, joinEdge20]; omega⟩

theorem joinEdge20_crossing (j : Nat) :
    CutParity.crossing (List.range (28 * (j + 1))) (joinEdge20 j) = true := by
  have huv : (joinEdge20 j).1 < (joinEdge20 j).2 := by
    dsimp [joinEdge20]
    omega
  exact (crossing_range_of_sorted _ _ _ huv).mpr ⟨by dsimp [joinEdge19, joinEdge20]; omega, by dsimp [joinEdge19, joinEdge20]; omega⟩

theorem joinEdge19_ne_joinEdge20 (j : Nat) : joinEdge19 j ≠ joinEdge20 j := by
  unfold joinEdge19 joinEdge20
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1

theorem chain_join_edges_both_or_none {k j : Nat} (hj : j + 1 < k)
    {H : SimpleGraph (Fin (28 * k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    ((joinEdge19 j ∈ graphEdges (28 * k) H) ∧
      (joinEdge20 j ∈ graphEdges (28 * k) H)) ∨
    ((joinEdge19 j ∉ graphEdges (28 * k) H) ∧
      (joinEdge20 j ∉ graphEdges (28 * k) H)) := by
  classical
  let edges : List Edge := graphEdges (28 * k) H
  let vs : List Nat := List.range (28 * (j + 1))
  let S : Finset Edge := edges.toFinset.filter fun e =>
    CutParity.crossing vs e = true
  let P : Finset Edge := {joinEdge19 j, joinEdge20 j}
  have hcountcard : edges.countP (CutParity.crossing vs) = S.card := by
    dsimp [S]
    exact (List.Nodup.card_eq_countP
      (P := fun e => CutParity.crossing vs e = true)
      (graphEdges_nodup (n := 28 * k) (G := H))).symm
  have hSsub : S ⊆ P := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have hemem : e ∈ graphEdges (28 * k) H := by
      have : e ∈ edges.toFinset := he'.1
      simpa [edges] using this
    rcases e with ⟨u, v⟩
    have hcross : CutParity.crossing (List.range (28 * (j + 1))) (u, v) = true := by
      simpa [vs] using he'.2
    have hjoin := chain_crossing_edge_eq_join (k := k) (j := j) (u := u) (v := v)
      (H := H) hH.1 hemem hcross
    rcases hjoin with h19 | h20
    · simp [P, h19]
    · simp [P, h20]
  have hPcard : P.card = 2 := by
    dsimp [P]
    rw [Finset.card_pair (joinEdge19_ne_joinEdge20 j)]
  have hbound : edges.countP (CutParity.crossing vs) ≤ 2 := by
    rw [hcountcard]
    calc S.card ≤ P.card := Finset.card_le_card hSsub
      _ = 2 := hPcard
  have hn : vs.Nodup := by
    dsimp [vs]
    exact List.nodup_range
  have hdeg : ∀ v ∈ vs, CutParity.degree edges v % 2 = 0 := by
    intro v hv
    have hvltcut : v < 28 * (j + 1) := by
      have : v ∈ List.range (28 * (j + 1)) := by simpa [vs] using hv
      exact List.mem_range.mp this
    have hvlt : v < 28 * k := by omega
    have hEven : Even (H.degree ⟨v, hvlt⟩) := by
      have hspec := hH.2 ⟨v, hvlt⟩
      rwa [spec_deg_eq_degree H ⟨v, hvlt⟩] at hspec
    have h0 := graphEdges_cutDegree_even (n := 28 * k) (G := H) hvlt hEven
    simpa [edges] using h0
  have h02 := CutParity.two_link_cut vs edges hn hdeg hbound
  rcases h02 with hzero | htwo
  · right
    have hScard0 : S.card = 0 := by
      rw [← hcountcard, hzero]
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard0
    constructor
    · intro hmem
      have hs : joinEdge19 j ∈ S := by
        apply Finset.mem_filter.mpr
        constructor
        · simp [edges, hmem]
        · simpa [vs] using joinEdge19_crossing j
      rw [hSempty] at hs
      simp at hs
    · intro hmem
      have hs : joinEdge20 j ∈ S := by
        apply Finset.mem_filter.mpr
        constructor
        · simp [edges, hmem]
        · simpa [vs] using joinEdge20_crossing j
      rw [hSempty] at hs
      simp at hs
  · left
    have hScard2 : S.card = 2 := by
      rw [← hcountcard, htwo]
    have hEq : S = P := by
      apply Finset.eq_of_subset_of_card_le hSsub
      rw [hPcard, hScard2]
    constructor
    · have hs : joinEdge19 j ∈ S := by
        rw [hEq]
        simp [P]
      have hs' := Finset.mem_filter.mp hs
      have : joinEdge19 j ∈ edges.toFinset := hs'.1
      simpa [edges] using this
    · have hs : joinEdge20 j ∈ S := by
        rw [hEq]
        simp [P]
      have hs' := Finset.mem_filter.mp hs
      have : joinEdge20 j ∈ edges.toFinset := hs'.1
      simpa [edges] using this

end EvenFactor
end AllieSpec
