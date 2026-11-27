import AllieSpec.EvenFactor.ChainRestore
import AllieSpec.Basic.Cubic

/-! # Local evenness of virtually restored chain blocks. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore FragmentOddness

/-- If every neighbor of `v` occurs in a nodup candidate list, the degree is the
count of selected candidates. -/
theorem deg_eq_countP_of_candidates {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (l : List V)
    (hcand : ∀ w, G.Adj v w → w ∈ l) (hnod : l.Nodup) :
    deg G v = l.countP (fun w => decide (G.Adj v w)) := by
  classical
  let lf := l.filter (fun w => decide (G.Adj v w))
  have hiff : ∀ w, w ∈ lf ↔ G.Adj v w := by
    intro w
    constructor
    · intro hw
      exact of_decide_eq_true (List.mem_filter.mp hw).2
    · intro hw
      exact List.mem_filter.mpr ⟨hcand w hw, decide_eq_true hw⟩
  have hlen := deg_eq_length_of_neighborList G v lf hiff (hnod.filter _)
  rw [List.countP_eq_length_filter]
  exact hlen

/-- Membership of a shifted block edge in the canonical global edge list is the
same as adjacency of its shifted endpoints. -/
theorem chainBlockSelect_eq_adj {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (e : Edge) (he : e ∈ hEdges) :
    chainBlockSelect (graphEdges (28*k) H) j e = true ↔
      H.Adj (⟨28*j+e.1, by have hb := hEdges_fit28 e he; omega⟩ : Fin (28*k))
        ⟨28*j+e.2, by have hb := hEdges_fit28 e he; omega⟩ := by
  classical
  have hb := hEdges_fit28 e he
  have hlt : e.1 < e.2 := hEdge_lt he
  constructor
  · intro hs
    have hmem : (28*j+e.1, 28*j+e.2) ∈ graphEdges (28*k) H :=
      of_decide_eq_true hs
    exact ((mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*j+e.1) (v := 28*j+e.2) (by omega) (by omega)).mp hmem).2
  · intro hadj
    apply decide_eq_true
    exact (mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*j+e.1) (v := 28*j+e.2) (by omega) (by omega)).mpr ⟨by omega, hadj⟩

theorem decide_adj_eq_chainBlockSelect_forward {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (e : Edge) (he : e ∈ hEdges) :
    decide (H.Adj (⟨28*j+e.1, by have hb := hEdges_fit28 e he; omega⟩ : Fin (28*k))
        ⟨28*j+e.2, by have hb := hEdges_fit28 e he; omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j e := by
  apply Bool.eq_iff_iff.mpr
  have h := chainBlockSelect_eq_adj (k := k) (j := j) hj (H := H) e he
  simp at h ⊢
  exact h.symm

theorem decide_adj_eq_chainBlockSelect_backward {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (e : Edge) (he : e ∈ hEdges) :
    decide (H.Adj (⟨28*j+e.2, by have hb := hEdges_fit28 e he; omega⟩ : Fin (28*k))
        ⟨28*j+e.1, by have hb := hEdges_fit28 e he; omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j e := by
  apply Bool.eq_iff_iff.mpr
  have h := chainBlockSelect_eq_adj (k := k) (j := j) hj (H := H) e he
  simp at h ⊢
  constructor
  · intro ha
    exact h.mpr ha.symm
  · intro hs
    exact (h.mp hs).symm

/-- Canonical membership of a forward join edge is adjacency of its endpoints. -/
theorem mem_joinEdge19_iff_adj {k i : Nat} (hi : i + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj] :
    joinEdge19 i ∈ graphEdges (28*k) H ↔
      H.Adj (⟨28*i+19, by omega⟩ : Fin (28*k)) ⟨28*(i+1)+1, by omega⟩ := by
  unfold joinEdge19
  constructor
  · intro hm
    exact ((mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*i+19) (v := 28*(i+1)+1) (by omega) (by omega)).mp hm).2
  · intro hadj
    exact (mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*i+19) (v := 28*(i+1)+1) (by omega) (by omega)).mpr ⟨by omega, hadj⟩

theorem mem_joinEdge20_iff_adj {k i : Nat} (hi : i + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj] :
    joinEdge20 i ∈ graphEdges (28*k) H ↔
      H.Adj (⟨28*i+20, by omega⟩ : Fin (28*k)) ⟨28*(i+1)+2, by omega⟩ := by
  unfold joinEdge20
  constructor
  · intro hm
    exact ((mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*i+20) (v := 28*(i+1)+2) (by omega) (by omega)).mp hm).2
  · intro hadj
    exact (mem_graphEdges_pair (n := 28*k) (G := H)
      (u := 28*i+20) (v := 28*(i+1)+2) (by omega) (by omega)).mpr ⟨by omega, hadj⟩

/-- The missing left port cannot occur as an internal selected edge of a later block. -/
theorem chainBlockSelect_leftPort_false {k j : Nat} (hj : j < k) (hpos : 0 < j)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    chainBlockSelect (graphEdges (28*k) H) j (1,2) = false := by
  cases hsel : chainBlockSelect (graphEdges (28*k) H) j (1,2)
  · rfl
  · exfalso
    have hadjH := (chainBlockSelect_eq_adj (k := k) (j := j) hj (H := H) (1,2) (by decide)).mp hsel
    exact chain_not_adj_left_port k j hj hpos (hH.1 hadjH)

/-- The missing right port cannot occur as an internal selected edge of a nonfinal block. -/
theorem chainBlockSelect_rightPort_false {k j : Nat} (hj : j < k) (hright : j + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    chainBlockSelect (graphEdges (28*k) H) j (19,20) = false := by
  cases hsel : chainBlockSelect (graphEdges (28*k) H) j (19,20)
  · rfl
  · exfalso
    have hadjH := (chainBlockSelect_eq_adj (k := k) (j := j) hj (H := H) (19,20) (by decide)).mp hsel
    exact chain_not_adj_right_port k j hj hright (hH.1 hadjH)

theorem decide_adj_leftJoin19_eq_chainLeftActive {k j : Nat} (hj : j < k) (hpos : 0 < j)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj] :
    decide (H.Adj (⟨28*j+1, by omega⟩ : Fin (28*k)) ⟨28*(j-1)+19, by omega⟩) =
      chainLeftActive (graphEdges (28*k) H) j := by
  classical
  unfold chainLeftActive
  apply decide_eq_decide.mpr
  constructor
  · intro hadj
    refine ⟨hpos, ?_⟩
    have hmiff := mem_joinEdge19_iff_adj (k := k) (i := j-1) (by omega) (H := H)
    apply hmiff.mpr
    have htarget : (⟨28*((j-1)+1)+1, by omega⟩ : Fin (28*k)) =
        ⟨28*j+1, by omega⟩ := by
      apply Fin.ext
      change 28*((j-1)+1)+1 = 28*j+1
      omega
    rw [htarget]
    exact hadj.symm
  · intro hact
    have hmiff := mem_joinEdge19_iff_adj (k := k) (i := j-1) (by omega) (H := H)
    have hadj := hmiff.mp hact.2
    have htarget : (⟨28*((j-1)+1)+1, by omega⟩ : Fin (28*k)) =
        ⟨28*j+1, by omega⟩ := by
      apply Fin.ext
      change 28*((j-1)+1)+1 = 28*j+1
      omega
    rw [htarget] at hadj
    exact hadj.symm

theorem decide_adj_leftJoin20_eq_chainLeftActive {k j : Nat} (hj : j < k) (hpos : 0 < j)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    decide (H.Adj (⟨28*j+2, by omega⟩ : Fin (28*k)) ⟨28*(j-1)+20, by omega⟩) =
      chainLeftActive (graphEdges (28*k) H) j := by
  classical
  unfold chainLeftActive
  apply decide_eq_decide.mpr
  constructor
  · intro hadj
    refine ⟨hpos, ?_⟩
    have hmiff := mem_joinEdge20_iff_adj (k := k) (i := j-1) (by omega) (H := H)
    have htarget : (⟨28*((j-1)+1)+2, by omega⟩ : Fin (28*k)) =
        ⟨28*j+2, by omega⟩ := by
      apply Fin.ext
      change 28*((j-1)+1)+2 = 28*j+2
      omega
    have hm20 : joinEdge20 (j-1) ∈ graphEdges (28*k) H := by
      apply hmiff.mpr
      rw [htarget]
      exact hadj.symm
    rcases chain_join_edges_both_or_none (k := k) (j := j-1) (by omega) (H := H) hH with
      ⟨h19, h20⟩ | ⟨hno19, hno20⟩
    · exact h19
    · exact False.elim (hno20 hm20)
  · intro hact
    rcases chain_join_edges_both_or_none (k := k) (j := j-1) (by omega) (H := H) hH with
      ⟨h19, h20⟩ | ⟨hno19, hno20⟩
    · have hmiff := mem_joinEdge20_iff_adj (k := k) (i := j-1) (by omega) (H := H)
      have hadj := hmiff.mp h20
      have htarget : (⟨28*((j-1)+1)+2, by omega⟩ : Fin (28*k)) =
          ⟨28*j+2, by omega⟩ := by
        apply Fin.ext
        change 28*((j-1)+1)+2 = 28*j+2
        omega
      rw [htarget] at hadj
      exact hadj.symm
    · exact False.elim (hno19 hact.2)

theorem decide_adj_rightJoin19_eq_chainRightActive {k j : Nat} (hright : j + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj] :
    decide (H.Adj (⟨28*j+19, by omega⟩ : Fin (28*k)) ⟨28*(j+1)+1, by omega⟩) =
      chainRightActive k (graphEdges (28*k) H) j := by
  classical
  unfold chainRightActive
  apply decide_eq_decide.mpr
  constructor
  · intro hadj
    exact ⟨hright, (mem_joinEdge19_iff_adj (k := k) (i := j) hright (H := H)).mpr hadj⟩
  · intro hact
    exact (mem_joinEdge19_iff_adj (k := k) (i := j) hright (H := H)).mp hact.2

theorem decide_adj_rightJoin20_eq_chainRightActive {k j : Nat} (hright : j + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    decide (H.Adj (⟨28*j+20, by omega⟩ : Fin (28*k)) ⟨28*(j+1)+2, by omega⟩) =
      chainRightActive k (graphEdges (28*k) H) j := by
  classical
  unfold chainRightActive
  apply decide_eq_decide.mpr
  constructor
  · intro hadj
    refine ⟨hright, ?_⟩
    have hm20 : joinEdge20 j ∈ graphEdges (28*k) H :=
      (mem_joinEdge20_iff_adj (k := k) (i := j) hright (H := H)).mpr hadj
    rcases chain_join_edges_both_or_none (k := k) (j := j) hright (H := H) hH with
      ⟨h19, h20⟩ | ⟨hno19, hno20⟩
    · exact h19
    · exact False.elim (hno20 hm20)
  · intro hact
    rcases chain_join_edges_both_or_none (k := k) (j := j) hright (H := H) hH with
      ⟨h19, h20⟩ | ⟨hno19, hno20⟩
    · exact (mem_joinEdge20_iff_adj (k := k) (i := j) hright (H := H)).mp h20
    · exact False.elim (hno19 hact.2)

theorem restoredBlock_degree_eq_deg_x0 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 0 =
    deg H (⟨28*j, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+1, by omega⟩, ⟨28*j+5, by omega⟩, ⟨28*j+13, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 0 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+1, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,1) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (0,1) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+5, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,5) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (0,5) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+13, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,13) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (0,13) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 0 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,1)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,5)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,13)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,1)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,5)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,13)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x3 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 3 =
    deg H (⟨28*j+3, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+3, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+2, by omega⟩, ⟨28*j+8, by omega⟩, ⟨28*j+27, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 3 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+2, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (2,3) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (2,3) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+8, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (3,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (3,8) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+27, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (3,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (3,27) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 3 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,3)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,27)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,3)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,27)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x4 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 4 =
    deg H (⟨28*j+4, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+4, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+6, by omega⟩, ⟨28*j+7, by omega⟩, ⟨28*j+18, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 4 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+6, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,6) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (4,6) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+7, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (4,7) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+18, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,18) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (4,18) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 4 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,18)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,18)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x5 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 5 =
    deg H (⟨28*j+5, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+5, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j, by omega⟩, ⟨28*j+7, by omega⟩, ⟨28*j+8, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 5 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,5) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (0,5) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+7, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (5,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (5,7) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+8, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (5,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (5,8) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 5 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,5)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,8)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,5)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,8)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x6 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 6 =
    deg H (⟨28*j+6, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+6, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+1, by omega⟩, ⟨28*j+4, by omega⟩, ⟨28*j+8, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 6 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+1, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (1,6) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (1,6) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+4, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,6) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (4,6) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+8, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (6,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (6,8) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 6 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (1,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (6,8)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (1,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (6,8)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x7 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 7 =
    deg H (⟨28*j+7, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+7, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+2, by omega⟩, ⟨28*j+4, by omega⟩, ⟨28*j+5, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 7 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+2, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (2,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (2,7) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+4, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (4,7) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+5, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (5,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (5,7) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 7 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,7)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,7)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x8 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 8 =
    deg H (⟨28*j+8, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+8, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+3, by omega⟩, ⟨28*j+5, by omega⟩, ⟨28*j+6, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 8 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+3, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (3,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (3,8) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+5, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (5,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (5,8) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+6, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (6,8) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (6,8) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 8 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (6,8)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (5,8)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (6,8)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x9 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 9 =
    deg H (⟨28*j+9, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+9, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+10, by omega⟩, ⟨28*j+14, by omega⟩, ⟨28*j+22, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 9 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+10, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,10) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (9,10) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+14, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,14) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (9,14) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+22, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,22) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (9,22) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 9 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,10)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,14)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,22)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,10)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,14)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,22)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x10 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 10 =
    deg H (⟨28*j+10, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+10, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+9, by omega⟩, ⟨28*j+11, by omega⟩, ⟨28*j+15, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 10 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+9, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,10) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (9,10) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+11, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (10,11) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (10,11) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+15, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (10,15) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (10,15) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 10 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,10)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,11)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,15)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,10)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,11)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,15)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x11 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 11 =
    deg H (⟨28*j+11, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+11, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+10, by omega⟩, ⟨28*j+12, by omega⟩, ⟨28*j+16, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 11 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+10, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (10,11) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (10,11) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+12, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (11,12) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (11,12) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+16, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (11,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (11,16) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 11 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,11)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,12)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,16)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,11)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,12)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,16)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x12 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 12 =
    deg H (⟨28*j+12, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+12, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+11, by omega⟩, ⟨28*j+17, by omega⟩, ⟨28*j+27, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 12 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+11, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (11,12) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (11,12) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+17, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (12,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (12,17) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+27, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (12,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (12,27) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 12 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,12)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,27)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,12)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,27)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x13 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 13 =
    deg H (⟨28*j+13, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+13, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j, by omega⟩, ⟨28*j+15, by omega⟩, ⟨28*j+16, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 13 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,13) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (0,13) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+15, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (13,15) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (13,15) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+16, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (13,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (13,16) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 13 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,13)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,16)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,13)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,16)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x14 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 14 =
    deg H (⟨28*j+14, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+14, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+9, by omega⟩, ⟨28*j+16, by omega⟩, ⟨28*j+17, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 14 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+9, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,14) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (9,14) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+16, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (14,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (14,16) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+17, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (14,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (14,17) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 14 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,14)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,17)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,14)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,17)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x15 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 15 =
    deg H (⟨28*j+15, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+15, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+10, by omega⟩, ⟨28*j+13, by omega⟩, ⟨28*j+17, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 15 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+10, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (10,15) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (10,15) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+13, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (13,15) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (13,15) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+17, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (15,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (15,17) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 15 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (15,17)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (10,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,15)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (15,17)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x16 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 16 =
    deg H (⟨28*j+16, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+16, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+11, by omega⟩, ⟨28*j+13, by omega⟩, ⟨28*j+14, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 16 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+11, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (11,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (11,16) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+13, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (13,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (13,16) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+14, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (14,16) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (14,16) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 16 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,16)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (11,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (13,16)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,16)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x17 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 17 =
    deg H (⟨28*j+17, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+17, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+12, by omega⟩, ⟨28*j+14, by omega⟩, ⟨28*j+15, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 17 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+12, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (12,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (12,17) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+14, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (14,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (14,17) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+15, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (15,17) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (15,17) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 17 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (15,17)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (14,17)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (15,17)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x18 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 18 =
    deg H (⟨28*j+18, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+18, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+4, by omega⟩, ⟨28*j+19, by omega⟩, ⟨28*j+23, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 18 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+4, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (4,18) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (4,18) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+19, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (18,19) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (18,19) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+23, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (18,23) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (18,23) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 18 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,18)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,23)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (4,18)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,23)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x21 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 21 =
    deg H (⟨28*j+21, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+21, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+20, by omega⟩, ⟨28*j+26, by omega⟩, ⟨28*j+27, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 21 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+20, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,21) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (20,21) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+26, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (21,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (21,26) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+27, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (21,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (21,27) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 21 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,27)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,27)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x22 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 22 =
    deg H (⟨28*j+22, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+22, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+9, by omega⟩, ⟨28*j+24, by omega⟩, ⟨28*j+25, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 22 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+9, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (9,22) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (9,22) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+24, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (22,24) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (22,24) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+25, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (22,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (22,25) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 22 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,22)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,25)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (9,22)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,25)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x23 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 23 =
    deg H (⟨28*j+23, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+23, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+18, by omega⟩, ⟨28*j+25, by omega⟩, ⟨28*j+26, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 23 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+18, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (18,23) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (18,23) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+25, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (23,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (23,25) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+26, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (23,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (23,26) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 23 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,23)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,26)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,23)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,26)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x24 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 24 =
    deg H (⟨28*j+24, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+24, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+19, by omega⟩, ⟨28*j+22, by omega⟩, ⟨28*j+26, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 24 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+19, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (19,24) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (19,24) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+22, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (22,24) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (22,24) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+26, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (24,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (24,26) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 24 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (24,26)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (24,26)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x25 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 25 =
    deg H (⟨28*j+25, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+25, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+20, by omega⟩, ⟨28*j+22, by omega⟩, ⟨28*j+23, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 25 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+20, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (20,25) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+22, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (22,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (22,25) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+23, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (23,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (23,25) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 25 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,25)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (22,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,25)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x26 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 26 =
    deg H (⟨28*j+26, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+26, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+21, by omega⟩, ⟨28*j+23, by omega⟩, ⟨28*j+24, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 26 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+21, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (21,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (21,26) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+23, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (23,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (23,26) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+24, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (24,26) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (24,26) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 26 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (24,26)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (23,26)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (24,26)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x27 {k j : Nat} (hj : j < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 27 =
    deg H (⟨28*j+27, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+27, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+3, by omega⟩, ⟨28*j+12, by omega⟩, ⟨28*j+21, by omega⟩]
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    obtain ⟨y, hybase, hy28, hwy⟩ := chain_neighbor_nonport k j 27 hj (by decide)
      (by unfold nonPort; decide) w hchain
    simp [baseNeighbors] at hybase
    rcases hybase with rfl | rfl | rfl
    · simp [l, hwy]
    · simp [l, hwy]
    · simp [l, hwy]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨28*j+3, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (3,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (3,27) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+12, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (12,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (12,27) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+21, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (21,27) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (21,27) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 27 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,27)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,27)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,27)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (3,27)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (12,27)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (21,27)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x1_middle {k j : Nat} (hj : j < k) (hpos : 0 < j)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 1 =
    deg H (⟨28*j+1, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+1, by omega⟩
  let C : Fin (28*k) := ⟨28*(j-1)+19, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j, by omega⟩, ⟨28*j+6, by omega⟩, C]
  have honly0 := honly_left_middle k j 1 0 6 2 19 hj hpos (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 1 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (chain_not_adj_left_port k j hj hpos)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l, C]
  have hnod : l.Nodup := by
    simp [l, C, Fin.ext_iff]
    omega
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hportfalse := chainBlockSelect_leftPort_false (k := k) (j := j) hj hpos (H := H) hH
  have h1 : decide (H.Adj X ⟨28*j, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (0,1) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (0,1) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+6, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (1,6) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (1,6) (by decide)
  have h3 : decide (H.Adj X C) = chainLeftActive (graphEdges (28*k) H) j := by
    simpa [X, C] using decide_adj_leftJoin19_eq_chainLeftActive (k := k) (j := j) hj hpos (H := H)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 1 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,1)) +
      boolBit (chainLeftActive (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (1,6)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hportfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (0,1)) +
      boolBit (chainLeftActive (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (1,6)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x2_middle {k j : Nat} (hj : j < k) (hpos : 0 < j)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 2 =
    deg H (⟨28*j+2, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+2, by omega⟩
  let C : Fin (28*k) := ⟨28*(j-1)+20, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+3, by omega⟩, ⟨28*j+7, by omega⟩, C]
  have honly0 := honly_left_middle k j 2 3 7 1 20 hj hpos (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 2 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (fun h => chain_not_adj_left_port k j hj hpos h.symm)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l, C]
  have hnod : l.Nodup := by
    simp [l, C, Fin.ext_iff]
    omega
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hportfalse := chainBlockSelect_leftPort_false (k := k) (j := j) hj hpos (H := H) hH
  have h1 : decide (H.Adj X ⟨28*j+3, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (2,3) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (2,3) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+7, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (2,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (2,7) (by decide)
  have h3 : decide (H.Adj X C) = chainLeftActive (graphEdges (28*k) H) j := by
    simpa [X, C] using decide_adj_leftJoin20_eq_chainLeftActive (k := k) (j := j) hj hpos (H := H) hH
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 2 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,3)) +
      boolBit (chainLeftActive (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,7)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hportfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,3)) +
      boolBit (chainLeftActive (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (2,7)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x19_middle {k j : Nat} (hj : j < k) (hright : j + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 19 =
    deg H (⟨28*j+19, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+19, by omega⟩
  let C : Fin (28*k) := ⟨28*(j+1)+1, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+18, by omega⟩, ⟨28*j+24, by omega⟩, C]
  have honly0 := honly_right_middle k j 19 18 24 20 1 hj hright (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 19 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (chain_not_adj_right_port k j hj hright)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l, C]
  have hnod : l.Nodup := by
    simp [l, C, Fin.ext_iff]
    omega
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hportfalse := chainBlockSelect_rightPort_false (k := k) (j := j) hj hright (H := H) hH
  have h1 : decide (H.Adj X ⟨28*j+18, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (18,19) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (18,19) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+24, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (19,24) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (19,24) (by decide)
  have h3 : decide (H.Adj X C) = chainRightActive k (graphEdges (28*k) H) j := by
    simpa [X, C] using decide_adj_rightJoin19_eq_chainRightActive (k := k) (j := j) hright (H := H)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 19 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainRightActive k (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hportfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainRightActive k (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x20_middle {k j : Nat} (hj : j < k) (hright : j + 1 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 20 =
    deg H (⟨28*j+20, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+20, by omega⟩
  let C : Fin (28*k) := ⟨28*(j+1)+2, by omega⟩
  let l : List (Fin (28*k)) := [⟨28*j+21, by omega⟩, ⟨28*j+25, by omega⟩, C]
  have honly0 := honly_right_middle k j 20 21 25 19 2 hj hright (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 20 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (fun h => chain_not_adj_right_port k j hj hright h.symm)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l, C]
  have hnod : l.Nodup := by
    simp [l, C, Fin.ext_iff]
    omega
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hportfalse := chainBlockSelect_rightPort_false (k := k) (j := j) hj hright (H := H) hH
  have h1 : decide (H.Adj X ⟨28*j+21, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,21) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (20,21) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+25, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (20,25) (by decide)
  have h3 : decide (H.Adj X C) = chainRightActive k (graphEdges (28*k) H) j := by
    simpa [X, C] using decide_adj_rightJoin20_eq_chainRightActive (k := k) (j := j) hright (H := H) hH
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 20 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainRightActive k (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hportfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainRightActive k (graphEdges (28*k) H) j) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x1_zero {k : Nat} (hk : 0 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) 0)) 1 =
    deg H (⟨1, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨1, by omega⟩
  let l : List (Fin (28*k)) :=
    [⟨0, by omega⟩, ⟨6, by omega⟩, ⟨2, by omega⟩]
  have honly0 := honly_left_zero k 1 0 6 2 hk (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 1 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨0, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (0,1) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := 0) hk (H := H) (0,1) (by decide)
  have h2 : decide (H.Adj X ⟨6, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (1,6) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := 0) hk (H := H) (1,6) (by decide)
  have h3 : decide (H.Adj X ⟨2, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (1,2) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := 0) hk (H := H) (1,2) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) 0)) 1 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (0,1)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,2)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, chainLeftActive]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (0,1)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,6)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,2)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x2_zero {k : Nat} (hk : 0 < k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) 0)) 2 =
    deg H (⟨2, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨2, by omega⟩
  let l : List (Fin (28*k)) :=
    [⟨3, by omega⟩, ⟨7, by omega⟩, ⟨1, by omega⟩]
  have honly0 := honly_left_zero k 2 3 7 1 hk (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 2 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have h1 : decide (H.Adj X ⟨3, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (2,3) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := 0) hk (H := H) (2,3) (by decide)
  have h2 : decide (H.Adj X ⟨7, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (2,7) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := 0) hk (H := H) (2,7) (by decide)
  have h3 : decide (H.Adj X ⟨1, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) 0 (1,2) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := 0) hk (H := H) (1,2) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) 0)) 2 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (2,3)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (2,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,2)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, chainLeftActive]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (2,3)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (2,7)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) 0 (1,2)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x19_last {k j : Nat} (hj : j < k) (hlast : j + 1 = k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 19 =
    deg H (⟨28*j+19, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+19, by omega⟩
  let l : List (Fin (28*k)) :=
    [⟨28*j+18, by omega⟩, ⟨28*j+24, by omega⟩, ⟨28*j+20, by omega⟩]
  have honly0 := honly_right_last k j 19 18 24 20 hj hlast (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 19 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hnotright : ¬ j + 1 < k := by omega
  have hrfalse : chainRightActive k (graphEdges (28*k) H) j = false := by
    simp [chainRightActive, hnotright]
  have h1 : decide (H.Adj X ⟨28*j+18, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (18,19) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (18,19) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+24, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (19,24) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (19,24) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+20, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (19,20) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (19,20) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 19 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,20)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hrfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (18,19)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,24)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,20)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

theorem restoredBlock_degree_eq_deg_x20_last {k j : Nat} (hj : j < k) (hlast : j + 1 = k)
    {H : SimpleGraph (Fin (28*k))} [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 20 =
    deg H (⟨28*j+20, by omega⟩ : Fin (28*k)) := by
  classical
  let X : Fin (28*k) := ⟨28*j+20, by omega⟩
  let l : List (Fin (28*k)) :=
    [⟨28*j+21, by omega⟩, ⟨28*j+25, by omega⟩, ⟨28*j+19, by omega⟩]
  have honly0 := honly_right_last k j 20 21 25 19 hj hlast (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 20 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have hcand : ∀ w, H.Adj X w → w ∈ l := by
    intro w hw
    have hchain : (chainGraph k).Adj X w := hH.1 hw
    have ho := honly0 w hchain
    rcases ho with rfl | rfl | rfl <;> simp [l]
  have hnod : l.Nodup := by
    simp [l, Fin.ext_iff]
  have hdeg := deg_eq_countP_of_candidates H X l hcand hnod
  have hnotright : ¬ j + 1 < k := by omega
  have hrfalse : chainRightActive k (graphEdges (28*k) H) j = false := by
    simp [chainRightActive, hnotright]
  have h1 : decide (H.Adj X ⟨28*j+21, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,21) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (20,21) (by decide)
  have h2 : decide (H.Adj X ⟨28*j+25, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (20,25) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_forward (k := k) (j := j) hj (H := H) (20,25) (by decide)
  have h3 : decide (H.Adj X ⟨28*j+19, by omega⟩) =
      chainBlockSelect (graphEdges (28*k) H) j (19,20) := by
    simpa [X] using decide_adj_eq_chainBlockSelect_backward (k := k) (j := j) hj (H := H) (19,20) (by decide)
  have hlocal :
      FragmentOddness.degree
        (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) 20 =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,20)) := by
    unfold FragmentOddness.degree boolBit
    rw [List.countP_filter]
    unfold hEdges
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [restoredBlockSelect, hrfalse]
    omega
  have hcount :
      l.countP (fun w => decide (H.Adj X w)) =
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,21)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (20,25)) +
      boolBit (chainBlockSelect (graphEdges (28*k) H) j (19,20)) := by
    simp only [l]
    repeat rw [List.countP_cons]
    rw [List.countP_nil]
    simp [h1, h2, h3, boolBit]
    omega
  rw [hdeg, hcount]
  exact hlocal

/-- Every vertex of a virtually restored block has even degree.  At an inactive
interface neither the crossing edge nor the virtual port edge contributes; at an active
interface the selected crossing edge is exactly replaced by the corresponding virtual
port edge. -/
theorem restoredBlock_even_degree (k j : Nat) (hj : j < k)
    (H : SimpleGraph (Fin (28*k))) [DecidableRel H.Adj]
    (hH : IsEvenFactor (chainGraph k) H) :
    ∀ v, v < 28 → FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k (graphEdges (28*k) H) j)) v % 2 = 0 := by
  intro v hv
  interval_cases v
  · have hdeq := restoredBlock_degree_eq_deg_x0 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · by_cases hpos : 0 < j
    · have hdeq := restoredBlock_degree_eq_deg_x1_middle hj hpos hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
    · have hj0 : j = 0 := by omega
      subst j
      have hdeq := restoredBlock_degree_eq_deg_x1_zero (k := k) hj (H := H) hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
  · by_cases hpos : 0 < j
    · have hdeq := restoredBlock_degree_eq_deg_x2_middle hj hpos hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
    · have hj0 : j = 0 := by omega
      subst j
      have hdeq := restoredBlock_degree_eq_deg_x2_zero (k := k) hj (H := H) hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x3 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x4 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x5 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x6 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x7 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x8 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x9 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x10 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x11 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x12 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x13 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x14 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x15 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x16 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x17 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x18 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · by_cases hright : j + 1 < k
    · have hdeq := restoredBlock_degree_eq_deg_x19_middle hj hright hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
    · have hlast : j + 1 = k := by omega
      have hdeq := restoredBlock_degree_eq_deg_x19_last hj hlast hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
  · by_cases hright : j + 1 < k
    · have hdeq := restoredBlock_degree_eq_deg_x20_middle hj hright hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
    · have hlast : j + 1 = k := by omega
      have hdeq := restoredBlock_degree_eq_deg_x20_last hj hlast hH
      rw [hdeq]
      exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x21 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x22 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x23 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x24 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x25 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x26 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)
  · have hdeq := restoredBlock_degree_eq_deg_x27 hj hH
    rw [hdeq]
    exact Nat.even_iff.mp (hH.2 _)

end EvenFactor
end AllieSpec
