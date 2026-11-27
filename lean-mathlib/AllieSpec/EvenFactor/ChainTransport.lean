import AllieSpec.EvenFactor.ChainBlockEven
import Mathlib.Data.List.Nodup

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity FragmentOddness GraphCore

/-- Membership predicate for the `j`-th 28-vertex block in a chain. -/
def inChainBlock (j x : Nat) : Bool :=
  decide (28*j ≤ x ∧ x < 28*(j+1))

/-- Shift a block-local edge into the `j`-th block of a chain. -/
def shiftChainEdge (j : Nat) (e : Edge) : Edge :=
  (28*j + e.1, 28*j + e.2)

/-- The selected internal edges of block `j`, shifted into chain coordinates. -/
def shiftedUnrestoredBlockEdges (edges : List Edge) (j : Nat) : List Edge :=
  (unrestoredBlockEdges edges j).map (shiftChainEdge j)

theorem inChainBlock_shift (j x : Nat) (hx : x < 28) :
    inChainBlock j (28*j + x) = true := by
  rw [inChainBlock, decide_eq_true_eq]
  omega

theorem inChainBlock_eq_true_iff (j x : Nat) :
    inChainBlock j x = true ↔ 28*j ≤ x ∧ x < 28*(j+1) := by
  unfold inChainBlock
  rw [decide_eq_true_eq]

/-- The vertices of one chain block are exactly the shifted local vertices. -/
theorem chainBlock_vertices_perm (k j : Nat) (hj : j < k) :
    List.Perm ((List.range (28*k)).filter (inChainBlock j))
      ((List.range 28).map fun x => 28*j + x) := by
  have hfit : 28*j + 28 ≤ 28*k := by omega
  have h₁ : ((List.range (28*k)).filter (inChainBlock j)).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  have hinj : Function.Injective fun x : Nat => 28*j + x := by
    intro x y hxy
    change 28*j + x = 28*j + y at hxy
    omega
  have h₂ : ((List.range 28).map fun x => 28*j + x).Nodup :=
    (List.nodup_map_iff hinj).mpr List.nodup_range
  refine (List.perm_ext_iff_of_nodup h₁ h₂).mpr ?_
  intro x
  constructor
  · intro hx
    obtain ⟨hxn, hxp⟩ := List.mem_filter.mp hx
    have hb : 28*j ≤ x ∧ x < 28*(j+1) :=
      (inChainBlock_eq_true_iff j x).mp hxp
    refine List.mem_map.mpr ⟨x - 28*j, ?_, ?_⟩
    · exact List.mem_range.mpr (by omega)
    · omega
  · intro hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht28 : t < 28 := List.mem_range.mp ht
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩
    · omega
    · exact (inChainBlock_eq_true_iff j _).mpr ⟨by omega, by omega⟩

/-- Every shifted selected block edge is an edge of the original chain factor. -/
theorem shiftedUnrestoredBlock_subset (edges : List Edge) (j : Nat) :
    shiftedUnrestoredBlockEdges edges j ⊆ edges := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- Shifted block edges are sealed inside their own block. -/
theorem shiftedUnrestoredBlock_sealed (edges : List Edge) (j : Nat) :
    sealed (shiftedUnrestoredBlockEdges edges j) (inChainBlock j) := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hfits := hEdges_fit28 e (List.mem_filter.mp he).1
  have h1 := inChainBlock_shift j e.1 hfits.1
  have h2 := inChainBlock_shift j e.2 hfits.2
  change inChainBlock j (28*j + e.1) = inChainBlock j (28*j + e.2)
  rw [h1, h2]


theorem div28_eq_of_inChainBlock {j x : Nat} (hx : inChainBlock j x = true) :
    x / 28 = j := by
  have hb := (inChainBlock_eq_true_iff j x).mp hx
  omega

theorem mod28_eq_sub_of_inChainBlock {j x : Nat} (hx : inChainBlock j x = true) :
    x % 28 = x - 28*j := by
  have hb := (inChainBlock_eq_true_iff j x).mp hx
  omega

/-- Both endpoints of every shifted block edge lie inside that block. -/
theorem shiftedUnrestoredBlock_inside (edges : List Edge) (j : Nat) :
    ∀ e ∈ shiftedUnrestoredBlockEdges edges j,
      inChainBlock j e.1 = true ∧ inChainBlock j e.2 = true := by
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hfits := hEdges_fit28 e (List.mem_filter.mp he).1
  constructor
  · change inChainBlock j (28*j + e.1) = true
    exact inChainBlock_shift j e.1 hfits.1
  · change inChainBlock j (28*j + e.2) = true
    exact inChainBlock_shift j e.2 hfits.2

/-- Connectivity in the shifted block is exactly connectivity in the local block. -/
theorem shiftedUnrestored_connected_iff (edges : List Edge) (j r u : Nat) :
    Connected (shiftedUnrestoredBlockEdges edges j) (28*j + r) (28*j + u) ↔
      Connected (unrestoredBlockEdges edges j) r u := by
  unfold shiftedUnrestoredBlockEdges shiftChainEdge
  exact connected_map_iff (unrestoredBlockEdges edges j)
    (fun x => 28*j + x) (fun x => x - 28*j)
    (fun x => by omega) r u

/-- An edge of the global factor whose endpoints both lie in one block is the shift of
the corresponding local `hEdges` edge. -/
theorem mem_shiftedUnrestoredBlock_of_inChainBlock_edge {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) {u v : Nat}
    (he : (u, v) ∈ graphEdges (28*k) H)
    (hu : inChainBlock j u = true) (hv : inChainBlock j v = true) :
    (u, v) ∈ shiftedUnrestoredBlockEdges (graphEdges (28*k) H) j := by
  classical
  have huN : u < 28*k := (graphEdges_fit (n := 28*k) (G := H) (u, v) he).1
  have hvN : v < 28*k := (graphEdges_fit (n := 28*k) (G := H) (u, v) he).2
  obtain ⟨huv, hadjH⟩ := (mem_graphEdges_pair (n := 28*k) (G := H) huN hvN).mp he
  have hchain : (chainGraph k).Adj (⟨u, huN⟩ : Fin (28*k)) ⟨v, hvN⟩ := hH.1 hadjH
  have hdu : u / 28 = j := div28_eq_of_inChainBlock hu
  have hdv : v / 28 = j := div28_eq_of_inChainBlock hv
  have hmu : u % 28 = u - 28*j := mod28_eq_sub_of_inChainBlock hu
  have hmv : v % 28 = v - 28*j := mod28_eq_sub_of_inChainBlock hv
  have hmlt : u % 28 < v % 28 := by
    have hub := (inChainBlock_eq_true_iff j u).mp hu
    have hvb := (inChainBlock_eq_true_iff j v).mp hv
    omega
  have hlocalmem : (u - 28*j, v - 28*j) ∈ hEdges := by
    rcases (chainGraph_adj k _ _).mp hchain with ⟨hne, hor⟩
    rcases hor with hrel | hrelrev
    · rcases hrel with hin | hjoin
      · obtain ⟨hsame, hmem, -, -⟩ := hin
        simpa [hmu, hmv] using hmem
      · exfalso
        rcases hjoin with ⟨hforward, -⟩
        rw [hdu, hdv] at hforward
        omega
    · rcases hrelrev with hin | hjoin
      · obtain ⟨hsame, hmem, -, -⟩ := hin
        have hltmods : v % 28 < u % 28 := by
          simpa using hEdge_lt hmem
        omega
      · exfalso
        rcases hjoin with ⟨hbackward, -⟩
        rw [hdu, hdv] at hbackward
        omega
  let e0 : Edge := (u - 28*j, v - 28*j)
  have hshift_eq : (28*j + e0.1, 28*j + e0.2) = (u, v) := by
    have hub := (inChainBlock_eq_true_iff j u).mp hu
    have hvb := (inChainBlock_eq_true_iff j v).mp hv
    ext <;> dsimp [e0] <;> omega
  have hsel : chainBlockSelect (graphEdges (28*k) H) j e0 = true := by
    apply decide_eq_true
    rw [hshift_eq]
    exact he
  have hold : e0 ∈ unrestoredBlockEdges (graphEdges (28*k) H) j :=
    List.mem_filter.mpr ⟨hlocalmem, hsel⟩
  apply List.mem_map.mpr
  refine ⟨e0, hold, ?_⟩
  exact hshift_eq


/-- An edge leaving block `j` to the right is one of the two edges of join `j`. -/
theorem edge_eq_right_join_of_in_out_block {k j u v : Nat}
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hsub : H ≤ chainGraph k)
    (he : (u, v) ∈ graphEdges (28*k) H)
    (hu : inChainBlock j u = true) (hv : inChainBlock j v = false) :
    (u, v) = joinEdge19 j ∨ (u, v) = joinEdge20 j := by
  have hb := graphEdges_fit (n := 28*k) (G := H) (u, v) he
  have huv : u < v := ((mem_graphEdges_pair (n := 28*k) (G := H) hb.1 hb.2).mp he).1
  have hub := (inChainBlock_eq_true_iff j u).mp hu
  have hvnot : ¬ (28*j ≤ v ∧ v < 28*(j+1)) := by
    intro h
    have : inChainBlock j v = true := (inChainBlock_eq_true_iff j v).mpr h
    rw [this] at hv
    contradiction
  have hcrit : u < 28*(j+1) ∧ 28*(j+1) ≤ v := by
    constructor
    · exact hub.2
    · by_contra hltnot
      have hlt : v < 28*(j+1) := Nat.lt_of_not_ge hltnot
      exact hvnot ⟨by omega, hlt⟩
  have hcross : CutParity.crossing (List.range (28*(j+1))) (u, v) = true :=
    (crossing_range_of_sorted _ _ _ huv).mpr hcrit
  exact chain_crossing_edge_eq_join (k := k) (j := j) (u := u) (v := v)
    (H := H) hsub he hcross

/-- An edge entering block `j` from the left is one of the two edges of join `j-1`. -/
theorem edge_eq_left_join_of_out_in_block {k j u v : Nat}
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hsub : H ≤ chainGraph k) (hpos : 0 < j)
    (he : (u, v) ∈ graphEdges (28*k) H)
    (hu : inChainBlock j u = false) (hv : inChainBlock j v = true) :
    (u, v) = joinEdge19 (j-1) ∨ (u, v) = joinEdge20 (j-1) := by
  have hb := graphEdges_fit (n := 28*k) (G := H) (u, v) he
  have huv : u < v := ((mem_graphEdges_pair (n := 28*k) (G := H) hb.1 hb.2).mp he).1
  have hubnot : ¬ (28*j ≤ u ∧ u < 28*(j+1)) := by
    intro h
    have : inChainBlock j u = true := (inChainBlock_eq_true_iff j u).mpr h
    rw [this] at hu
    contradiction
  have hvb := (inChainBlock_eq_true_iff j v).mp hv
  have hult : u < 28*j := by
    by_contra hge0
    have hge : 28*j ≤ u := Nat.le_of_not_gt hge0
    have hlt : u < 28*(j+1) := by omega
    exact hubnot ⟨hge, hlt⟩
  have hcrit0 : u < 28*j ∧ 28*j ≤ v := ⟨hult, hvb.1⟩
  have hceq : 28*((j-1)+1) = 28*j := by omega
  have hcross0 : CutParity.crossing (List.range (28*j)) (u, v) = true :=
    (crossing_range_of_sorted _ _ _ huv).mpr hcrit0
  have hcross : CutParity.crossing (List.range (28*((j-1)+1))) (u, v) = true := by
    rwa [hceq]
  exact chain_crossing_edge_eq_join (k := k) (j := j-1) (u := u) (v := v)
    (H := H) hsub he hcross

/-- Stable representatives avoid both endpoints of an active left port restoration. -/
theorem stable_avoid_left_port {k j r : Nat} {edges : List Edge}
    (hstable : ∀ e ∈ addedPortEdges k edges j,
      ¬ Connected (unrestoredBlockEdges edges j) r e.1 ∧
        ¬ Connected (unrestoredBlockEdges edges j) r e.2)
    (hleft : chainLeftActive edges j = true) :
    ¬ Connected (unrestoredBlockEdges edges j) r 1 ∧
      ¬ Connected (unrestoredBlockEdges edges j) r 2 := by
  have hmem : (1, 2) ∈ addedPortEdges k edges j := by
    simp [addedPortEdges, hleft]
  exact hstable (1, 2) hmem

/-- Stable representatives avoid both endpoints of an active right port restoration. -/
theorem stable_avoid_right_port {k j r : Nat} {edges : List Edge}
    (hstable : ∀ e ∈ addedPortEdges k edges j,
      ¬ Connected (unrestoredBlockEdges edges j) r e.1 ∧
        ¬ Connected (unrestoredBlockEdges edges j) r e.2)
    (hright : chainRightActive k edges j = true) :
    ¬ Connected (unrestoredBlockEdges edges j) r 19 ∧
      ¬ Connected (unrestoredBlockEdges edges j) r 20 := by
  have hmem : (19, 20) ∈ addedPortEdges k edges j := by
    simp [addedPortEdges, hright]
  exact hstable (19, 20) hmem


/-- If an edge of the full factor is not one of the shifted internal block edges, then
both its endpoints lie outside a stable component of that shifted block.  Internal edges
are impossible by completeness; boundary edges are impossible because the stable component
avoids the corresponding restored port endpoints. -/
theorem stable_edge_away_from_shifted_component {k j r u v : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H)
    (hr : r < 28)
    (hstable : ∀ e ∈ addedPortEdges k (graphEdges (28*k) H) j,
      ¬ Connected (unrestoredBlockEdges (graphEdges (28*k) H) j) r e.1 ∧
        ¬ Connected (unrestoredBlockEdges (graphEdges (28*k) H) j) r e.2)
    (he : (u, v) ∈ graphEdges (28*k) H)
    (henot : (u, v) ∉ shiftedUnrestoredBlockEdges (graphEdges (28*k) H) j) :
    ¬ Connected (shiftedUnrestoredBlockEdges (graphEdges (28*k) H) j) (28*j + r) u ∧
      ¬ Connected (shiftedUnrestoredBlockEdges (graphEdges (28*k) H) j) (28*j + r) v := by
  classical
  let E : List Edge := graphEdges (28*k) H
  let localEdges : List Edge := unrestoredBlockEdges E j
  let shifted : List Edge := shiftedUnrestoredBlockEdges E j
  let R : Nat := 28*j + r
  have hsealed : sealed shifted (inChainBlock j) := by
    dsimp [shifted, E]
    exact shiftedUnrestoredBlock_sealed E j
  have hRin : inChainBlock j R = true := by
    dsimp [R]
    exact inChainBlock_shift j r hr
  have no_conn_out (x : Nat) (hx : inChainBlock j x = false) :
      ¬ Connected shifted R x := by
    intro hc
    have hb := hc.stays_in_sealed hsealed
    rw [hRin, hx] at hb
    contradiction
  have no_conn_shift_of_local (x : Nat) (hx : x < 28)
      (hno : ¬ Connected localEdges r x) :
      ¬ Connected shifted R (28*j + x) := by
    intro hc
    have hc0 : Connected shifted (28*j + r) (28*j + x) := by
      simpa [R] using hc
    have hiff := shiftedUnrestored_connected_iff E j r x
    exact hno ((hiff.mp hc0))
  have hEhe : (u, v) ∈ E := by simpa [E] using he
  have hEnot : (u, v) ∉ shiftedUnrestoredBlockEdges E j := by
    simpa [E] using henot
  cases hu : inChainBlock j u <;> cases hv : inChainBlock j v
  · exact ⟨no_conn_out u hu, no_conn_out v hv⟩
  · -- left boundary: `u` is outside and `v` is inside block `j`
    have hbfit := graphEdges_fit (n := 28*k) (G := H) (u, v) he
    have huv : u < v := ((mem_graphEdges_pair (n := 28*k) (G := H) hbfit.1 hbfit.2).mp he).1
    have hvb := (inChainBlock_eq_true_iff j v).mp hv
    have hubnot : ¬ (28*j ≤ u ∧ u < 28*(j+1)) := by
      intro hinside
      have : inChainBlock j u = true := (inChainBlock_eq_true_iff j u).mpr hinside
      rw [this] at hu
      contradiction
    have hult : u < 28*j := by
      by_contra hge0
      have hge : 28*j ≤ u := Nat.le_of_not_gt hge0
      exact hubnot ⟨hge, by omega⟩
    have hpos : 0 < j := by omega
    have hjoin := edge_eq_left_join_of_out_in_block (k := k) (j := j) (u := u) (v := v)
      (H := H) hH.1 hpos he hu hv
    have hjface : (j - 1) + 1 < k := by omega
    rcases hjoin with hp | hp
    · have hmem19 : joinEdge19 (j - 1) ∈ graphEdges (28*k) H := by
        simpa [hp] using he
      have hleft : chainLeftActive (graphEdges (28*k) H) j = true := by
        apply decide_eq_true
        exact ⟨hpos, hmem19⟩
      obtain ⟨hno1, -⟩ := stable_avoid_left_port (k := k) (j := j) (r := r)
        (edges := graphEdges (28*k) H) hstable hleft
      have hv1 : v = 28*((j - 1) + 1) + 1 := congrArg Prod.snd hp
      have hv1' : v = 28*j + 1 := by omega
      have hnotv0 : ¬ Connected shifted R (28*j + 1) := by
        apply no_conn_shift_of_local 1 (by decide)
        simpa [localEdges, E] using hno1
      have hnotv : ¬ Connected shifted R v := by
        simpa [hv1'] using hnotv0
      exact ⟨no_conn_out u hu, by simpa [shifted, R] using hnotv⟩
    · have hmem20 : joinEdge20 (j - 1) ∈ graphEdges (28*k) H := by
        simpa [hp] using he
      have hmem19 : joinEdge19 (j - 1) ∈ graphEdges (28*k) H := by
        rcases chain_join_edges_both_or_none (k := k) (j := j - 1) hjface (H := H) hH with hboth | hnone
        · exact hboth.1
        · exact False.elim (hnone.2 hmem20)
      have hleft : chainLeftActive (graphEdges (28*k) H) j = true := by
        apply decide_eq_true
        exact ⟨hpos, hmem19⟩
      obtain ⟨-, hno2⟩ := stable_avoid_left_port (k := k) (j := j) (r := r)
        (edges := graphEdges (28*k) H) hstable hleft
      have hv2 : v = 28*((j - 1) + 1) + 2 := congrArg Prod.snd hp
      have hv2' : v = 28*j + 2 := by omega
      have hnotv0 : ¬ Connected shifted R (28*j + 2) := by
        apply no_conn_shift_of_local 2 (by decide)
        simpa [localEdges, E] using hno2
      have hnotv : ¬ Connected shifted R v := by
        simpa [hv2'] using hnotv0
      exact ⟨no_conn_out u hu, by simpa [shifted, R] using hnotv⟩
  · -- right boundary: `u` is inside and `v` is outside block `j`
    have hbfit := graphEdges_fit (n := 28*k) (G := H) (u, v) he
    have huv : u < v := ((mem_graphEdges_pair (n := 28*k) (G := H) hbfit.1 hbfit.2).mp he).1
    have hub := (inChainBlock_eq_true_iff j u).mp hu
    have hvnot : ¬ (28*j ≤ v ∧ v < 28*(j+1)) := by
      intro hinside
      have : inChainBlock j v = true := (inChainBlock_eq_true_iff j v).mpr hinside
      rw [this] at hv
      contradiction
    have hvge : 28*(j+1) ≤ v := by
      by_contra hlt0
      have hlt : v < 28*(j+1) := Nat.lt_of_not_ge hlt0
      exact hvnot ⟨by omega, hlt⟩
    have hjnext : j + 1 < k := by omega
    have hjoin := edge_eq_right_join_of_in_out_block (k := k) (j := j) (u := u) (v := v)
      (H := H) hH.1 he hu hv
    rcases hjoin with hp | hp
    · have hmem19 : joinEdge19 j ∈ graphEdges (28*k) H := by
        simpa [hp] using he
      have hright : chainRightActive k (graphEdges (28*k) H) j = true := by
        apply decide_eq_true
        exact ⟨hjnext, hmem19⟩
      obtain ⟨hno19, -⟩ := stable_avoid_right_port (k := k) (j := j) (r := r)
        (edges := graphEdges (28*k) H) hstable hright
      have hu19 : u = 28*j + 19 := congrArg Prod.fst hp
      have hnotu0 : ¬ Connected shifted R (28*j + 19) := by
        apply no_conn_shift_of_local 19 (by decide)
        simpa [localEdges, E] using hno19
      have hnotu : ¬ Connected shifted R u := by
        simpa [hu19] using hnotu0
      exact ⟨by simpa [shifted, R] using hnotu, no_conn_out v hv⟩
    · have hmem20 : joinEdge20 j ∈ graphEdges (28*k) H := by
        simpa [hp] using he
      have hmem19 : joinEdge19 j ∈ graphEdges (28*k) H := by
        rcases chain_join_edges_both_or_none (k := k) (j := j) hjnext (H := H) hH with hboth | hnone
        · exact hboth.1
        · exact False.elim (hnone.2 hmem20)
      have hright : chainRightActive k (graphEdges (28*k) H) j = true := by
        apply decide_eq_true
        exact ⟨hjnext, hmem19⟩
      obtain ⟨-, hno20⟩ := stable_avoid_right_port (k := k) (j := j) (r := r)
        (edges := graphEdges (28*k) H) hstable hright
      have hu20 : u = 28*j + 20 := congrArg Prod.fst hp
      have hnotu0 : ¬ Connected shifted R (28*j + 20) := by
        apply no_conn_shift_of_local 20 (by decide)
        simpa [localEdges, E] using hno20
      have hnotu : ¬ Connected shifted R u := by
        simpa [hu20] using hnotu0
      exact ⟨by simpa [shifted, R] using hnotu, no_conn_out v hv⟩
  · -- both endpoints inside: then the edge is itself one of the shifted internal edges
    have hinside := mem_shiftedUnrestoredBlock_of_inChainBlock_edge (k := k) (j := j) hj
      (H := H) hH he hu hv
    exact False.elim (hEnot (by simpa [E] using hinside))

/-- Transport a stable odd component of one unrestored block into the full chain factor.
The component is unchanged: internal edges already belong to the block, while every
crossing edge touches only restored-port endpoints that the stable component avoids. -/
theorem stable_block_component_in_chain {k j r : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H)
    (hr : r < 28)
    (hodd : oddComponent (unrestoredBlockEdges (graphEdges (28*k) H) j) (List.range 28) r)
    (hstable : ∀ e ∈ addedPortEdges k (graphEdges (28*k) H) j,
      ¬ Connected (unrestoredBlockEdges (graphEdges (28*k) H) j) r e.1 ∧
        ¬ Connected (unrestoredBlockEdges (graphEdges (28*k) H) j) r e.2) :
    let E : List Edge := graphEdges (28*k) H
    let shifted : List Edge := shiftedUnrestoredBlockEdges E j
    let R : Nat := 28*j + r
    oddComponent E (List.range (28*k)) R ∧
      (∀ v, Connected E R v ↔ Connected shifted R v) ∧
      (∀ v, Connected E R v → inChainBlock j v = true) := by
  classical
  let E : List Edge := graphEdges (28*k) H
  let localEdges : List Edge := unrestoredBlockEdges E j
  let shifted : List Edge := shiftedUnrestoredBlockEdges E j
  let R : Nat := 28*j + r
  have hsealed : sealed shifted (inChainBlock j) := by
    dsimp [shifted]
    exact shiftedUnrestoredBlock_sealed E j
  have hinside : ∀ e ∈ shifted, inChainBlock j e.1 = true ∧ inChainBlock j e.2 = true := by
    dsimp [shifted]
    exact shiftedUnrestoredBlock_inside E j
  have hRin : inChainBlock j R = true := by
    dsimp [R]
    exact inChainBlock_shift j r hr
  have hincludes : shifted ⊆ E := by
    dsimp [shifted]
    exact shiftedUnrestoredBlock_subset E j
  have haway : ∀ e ∈ E, e ∉ shifted →
      ¬ Connected shifted R e.1 ∧ ¬ Connected shifted R e.2 := by
    intro e heE henot
    rcases e with ⟨u, v⟩
    have heE' : (u, v) ∈ graphEdges (28*k) H := by simpa [E] using heE
    have henot' : (u, v) ∉ shiftedUnrestoredBlockEdges (graphEdges (28*k) H) j := by
      simpa [E, shifted] using henot
    have h := stable_edge_away_from_shifted_component (k := k) (j := j) (r := r) hj
      (H := H) hH hr hstable heE' henot'
    simpa [shifted, R, E] using h
  have hconn : ∀ v, Connected E R v ↔ Connected shifted R v := by
    intro v
    exact connected_of_no_touch shifted E R v hincludes haway
  have hsize_transport :
      componentSize shifted (List.range (28*k)) R =
        componentSize E (List.range (28*k)) R :=
    componentSize_of_no_touch shifted E (List.range (28*k)) R hincludes haway
  have hfilt :=
    componentSize_filter_sealed shifted (List.range (28*k)) (inChainBlock j) hsealed R hRin
  have hedgeset : ∀ e, e ∈ shifted.filter (fun e => inChainBlock j e.1) ↔ e ∈ shifted := by
    intro e
    constructor
    · intro he
      exact (List.mem_filter.mp he).1
    · intro he
      exact List.mem_filter.mpr ⟨he, (hinside e he).1⟩
  have hcomp_eq := componentSize_of_edgeSet_eq
    ((List.range (28*k)).filter (inChainBlock j)) R
    (es := shifted.filter (fun e => inChainBlock j e.1)) (fs := shifted) hedgeset
  rw [hcomp_eq] at hfilt
  have hperm := chainBlock_vertices_perm k j hj
  have hcountperm :
      componentSize shifted ((List.range (28*k)).filter (inChainBlock j)) R =
        componentSize shifted ((List.range 28).map fun x => 28*j + x) R := by
    unfold componentSize
    exact List.Perm.countP_eq (fun u => decide (componentLabels shifted u = componentLabels shifted R)) hperm
  have hmap :
      componentSize shifted ((List.range 28).map fun x => 28*j + x) R =
        componentSize localEdges (List.range 28) r := by
    dsimp [shifted, localEdges, R, shiftedUnrestoredBlockEdges, shiftChainEdge]
    exact componentSize_map (unrestoredBlockEdges E j) (List.range 28)
      (fun x => 28*j + x) (fun x => x - 28*j) (fun x => by omega) r
  have hlocal_full :
      componentSize shifted (List.range (28*k)) R =
        componentSize localEdges (List.range 28) r :=
    hfilt.symm.trans (hcountperm.trans hmap)
  have hoddshift : oddComponent shifted (List.range (28*k)) R := by
    unfold oddComponent at hodd ⊢
    rw [hlocal_full]
    simpa [localEdges, E] using hodd
  have hoddE : oddComponent E (List.range (28*k)) R := by
    unfold oddComponent
    rw [← hsize_transport]
    exact hoddshift
  have hclosed : ∀ v, Connected E R v → inChainBlock j v = true := by
    intro v hvE
    have hvshift : Connected shifted R v := (hconn v).mp hvE
    have hb := hvshift.stays_in_sealed hsealed
    rw [hRin] at hb
    exact hb.symm
  exact ⟨hoddE, hconn, hclosed⟩


end EvenFactor
end AllieSpec
