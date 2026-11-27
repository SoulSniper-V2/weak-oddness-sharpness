import AllieSpec.Basic.Conn

open SnarkOddness
open SnarkOddness.Resistance

/-! Cubic-degree infrastructure for the chain witness. -/


namespace AllieSpec

lemma test_deg3 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (honly : ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c) :
    deg G v = 3 := by
  have hset : G.neighborSet v = {a,b,c} := by
    ext w
    constructor
    · intro hw
      have hw' := honly w (by simpa [SimpleGraph.mem_neighborSet] using hw)
      simp [hw']
    · intro hw
      simp at hw
      rcases hw with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
  rw [deg, hset]
  simp [Set.ncard_insert_of_notMem, Set.ncard_pair, hab, hac, hbc]

end AllieSpec

namespace AllieSpec

def baseNeighbors : Nat → List Nat
  | 0 => [1, 5, 13]
  | 1 => [0, 2, 6]
  | 2 => [1, 3, 7]
  | 3 => [2, 8, 27]
  | 4 => [6, 7, 18]
  | 5 => [0, 7, 8]
  | 6 => [1, 4, 8]
  | 7 => [2, 4, 5]
  | 8 => [3, 5, 6]
  | 9 => [10, 14, 22]
  | 10 => [9, 11, 15]
  | 11 => [10, 12, 16]
  | 12 => [11, 17, 27]
  | 13 => [0, 15, 16]
  | 14 => [9, 16, 17]
  | 15 => [10, 13, 17]
  | 16 => [11, 13, 14]
  | 17 => [12, 14, 15]
  | 18 => [4, 19, 23]
  | 19 => [18, 20, 24]
  | 20 => [19, 21, 25]
  | 21 => [20, 26, 27]
  | 22 => [9, 24, 25]
  | 23 => [18, 25, 26]
  | 24 => [19, 22, 26]
  | 25 => [20, 22, 23]
  | 26 => [21, 23, 24]
  | 27 => [3, 12, 21]
  | _ => []

def baseCorrectCheck : Bool :=
  (List.range 28).all fun x =>
    (List.range 28).all fun y =>
      decide ((y ∈ baseNeighbors x) ↔ ((x, y) ∈ hEdges ∨ (y, x) ∈ hEdges))

theorem baseCorrectCheck_true : baseCorrectCheck = true := by
  decide +kernel

theorem baseNeighbors_correct {x y : Nat} (hx : x < 28) (hy : y < 28) :
    y ∈ baseNeighbors x ↔ ((x, y) ∈ hEdges ∨ (y, x) ∈ hEdges) := by
  have h1 := List.all_eq_true.mp baseCorrectCheck_true x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
  exact of_decide_eq_true h2

def basePropsCheck : Bool :=
  (List.range 28).all fun x =>
    decide ((baseNeighbors x).length = 3 ∧ (baseNeighbors x).Nodup)

theorem basePropsCheck_true : basePropsCheck = true := by
  decide +kernel

theorem baseNeighbors_props {x : Nat} (hx : x < 28) :
    (baseNeighbors x).length = 3 ∧ (baseNeighbors x).Nodup := by
  have h := List.all_eq_true.mp basePropsCheck_true x (List.mem_range.mpr hx)
  exact of_decide_eq_true h

def baseBoundCheck : Bool :=
  (List.range 28).all fun x =>
    (baseNeighbors x).all fun y => decide (y < 28)

theorem baseBoundCheck_true : baseBoundCheck = true := by
  decide +kernel

theorem baseNeighbors_bound {x y : Nat} (hx : x < 28) (hy : y ∈ baseNeighbors x) :
    y < 28 := by
  have h := List.all_eq_true.mp baseBoundCheck_true x (List.mem_range.mpr hx)
  exact of_decide_eq_true (List.all_eq_true.mp h y hy)

def shiftFinList (k i : Nat) (hi : i < k) (xs : List Nat)
    (hxs : ∀ y ∈ xs, y < 28) : List (Fin (28 * k)) :=
  xs.pmap (fun y hy => ⟨28 * i + y, by omega⟩) hxs

theorem length_shiftFinList (k i : Nat) (hi : i < k) (xs : List Nat)
    (hxs : ∀ y ∈ xs, y < 28) :
    (shiftFinList k i hi xs hxs).length = xs.length := by
  simp [shiftFinList]

theorem nodup_shiftFinList (k i : Nat) (hi : i < k) (xs : List Nat)
    (hxs : ∀ y ∈ xs, y < 28) (hn : xs.Nodup) :
    (shiftFinList k i hi xs hxs).Nodup := by
  unfold shiftFinList
  apply List.Nodup.pmap ?_ hn
  intro a ha b hb h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem mem_shiftFinList (k i : Nat) (hi : i < k) (xs : List Nat)
    (hxs : ∀ y ∈ xs, y < 28) {w : Fin (28 * k)} :
    w ∈ shiftFinList k i hi xs hxs ↔
      ∃ y, ∃ hy : y ∈ xs,
        w = ⟨28 * i + y, by
          have hy28 : y < 28 := hxs y hy
          omega⟩ := by
  constructor
  · intro hw
    rcases (List.mem_pmap.mp hw) with ⟨y, hy, hwy⟩
    exact ⟨y, hy, hwy.symm⟩
  · intro h
    rcases h with ⟨y, hy, rfl⟩
    exact List.mem_pmap_of_mem hy

theorem deg_eq_length_of_neighborList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (l : List V)
    (hiff : ∀ w, w ∈ l ↔ G.Adj v w) (hnod : l.Nodup) :
    deg G v = l.length := by
  have hset : G.neighborSet v = (l.toFinset : Set V) := by
    ext w
    constructor
    · intro hw
      exact List.mem_toFinset.mpr ((hiff w).mpr hw)
    · intro hw
      have hm : w ∈ l := by simpa using hw
      exact (hiff w).mp hm
  rw [deg, hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod]

end AllieSpec

namespace AllieSpec

open SnarkOddness
open SnarkOddness.Resistance
open SnarkOddness.Connectivity

theorem block_div (i x : Nat) (hx : x < 28) : (28 * i + x) / 28 = i := by
  rw [Nat.mul_add_div (show 0 < 28 by decide) i x, Nat.div_eq_of_lt hx, Nat.add_zero]

theorem block_mod (i x : Nat) (hx : x < 28) : (28 * i + x) % 28 = x := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

def nonPort (x : Nat) : Prop := x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 19 ∧ x ≠ 20

def nonportInternalCheck (s : Shape) : Bool :=
  hEdges.all fun e =>
    decide (e = (1, 2) ∨ e = (19, 20)) || (internalEdges s).contains e

theorem nonportInternalCheck_true (s : Shape) : nonportInternalCheck s = true := by
  cases s <;> decide +kernel

theorem nonport_hEdge_mem_internal (s : Shape) {e : ℕ × ℕ}
    (he : e ∈ hEdges) (hnl : e ≠ (1, 2)) (hnr : e ≠ (19, 20)) :
    e ∈ internalEdges s := by
  have h := List.all_eq_true.mp (nonportInternalCheck_true s) e he
  rcases Bool.or_eq_true_iff.mp h with hp | hc
  · have hp' := of_decide_eq_true hp
    rcases hp' with rfl | rfl
    · exact False.elim (hnl rfl)
    · exact False.elim (hnr rfl)
  · exact List.contains_iff_mem.mp hc

theorem chain_base_neighbor_adj (k i x y : Nat) (hi : i < k)
    (hx : x < 28) (hy : y < 28) (hbase : y ∈ baseNeighbors x) (hnon : nonPort x) :
    (chainGraph k).Adj ⟨28 * i + x, by omega⟩ ⟨28 * i + y, by omega⟩ := by
  rcases (baseNeighbors_correct hx hy).mp hbase with hf | hr
  · have hnl : (x, y) ≠ (1, 2) := by
      intro hp
      exact hnon.1 (congrArg Prod.fst hp)
    have hnr : (x, y) ≠ (19, 20) := by
      intro hp
      exact hnon.2.2.1 (congrArg Prod.fst hp)
    have hemem := nonport_hEdge_mem_internal (blockShape k i) hf hnl hnr
    have hxy := internalEdge_lt (blockShape k i) hemem
    exact chain_internal_adj k i x y hi hx hy hxy hemem
  · have hnl : (y, x) ≠ (1, 2) := by
      intro hp
      exact hnon.2.1 (congrArg Prod.snd hp)
    have hnr : (y, x) ≠ (19, 20) := by
      intro hp
      exact hnon.2.2.2 (congrArg Prod.snd hp)
    have hemem := nonport_hEdge_mem_internal (blockShape k i) hr hnl hnr
    have hxy := internalEdge_lt (blockShape k i) hemem
    exact (chain_internal_adj k i y x hi hy hx hxy hemem).symm

theorem chain_neighbor_nonport (k i x : Nat) (hi : i < k)
    (hx : x < 28) (hnon : nonPort x) (w : Fin (28 * k))
    (hadj : (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w) :
    ∃ y, ∃ hybase : y ∈ baseNeighbors x, ∃ hy28 : y < 28,
      w = ⟨28 * i + y, by omega⟩ := by
  have hdivu := block_div i x hx
  have hmodu := block_mod i x hx
  have h := (chainGraph_adj k _ _).mp hadj
  rcases h with ⟨hne, hor⟩
  rcases hor with hrel | hrel
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      let y : Nat := w.val % 28
      have hy : y < 28 := Nat.mod_lt _ (by decide)
      have hwdiv : w.val / 28 = i := by
        rw [hdivu] at hsame
        exact hsame.symm
      have hmemxy : (x, y) ∈ hEdges := by
        simpa [hmodu, y] using hmem
      have hybase : y ∈ baseNeighbors x :=
        (baseNeighbors_correct hx hy).mpr (Or.inl hmemxy)
      have hwde : w.val = 28 * i + y := by
        have hd := Nat.div_add_mod w.val 28
        rw [hwdiv] at hd
        exact hd.symm
      exact ⟨y, hybase, hy, Fin.ext hwde⟩
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
      · have hxe : x = 19 := by simpa [hmodu] using hx19
        exact False.elim (hnon.2.2.1 hxe)
      · have hxe : x = 20 := by simpa [hmodu] using hx20
        exact False.elim (hnon.2.2.2 hxe)
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      let y : Nat := w.val % 28
      have hy : y < 28 := Nat.mod_lt _ (by decide)
      have hwdiv : w.val / 28 = i := by
        rw [hdivu] at hsame
        exact hsame
      have hmemyx : (y, x) ∈ hEdges := by
        simpa [hmodu, y] using hmem
      have hybase : y ∈ baseNeighbors x :=
        (baseNeighbors_correct hx hy).mpr (Or.inr hmemyx)
      have hwde : w.val = 28 * i + y := by
        have hd := Nat.div_add_mod w.val 28
        rw [hwdiv] at hd
        exact hd.symm
      exact ⟨y, hybase, hy, Fin.ext hwde⟩
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
      · have hxe : x = 1 := by simpa [hmodu] using hx1
        exact False.elim (hnon.1 hxe)
      · have hxe : x = 2 := by simpa [hmodu] using hx2
        exact False.elim (hnon.2.1 hxe)

theorem chain_cubic_nonport (k i x : Nat) (hi : i < k)
    (hx : x < 28) (hnon : nonPort x) :
    deg (chainGraph k) (⟨28 * i + x, by omega⟩ : Fin (28 * k)) = 3 := by
  have hbprops := baseNeighbors_props hx
  have hbound : ∀ y ∈ baseNeighbors x, y < 28 := fun y hy => baseNeighbors_bound hx hy
  let l : List (Fin (28 * k)) := shiftFinList k i hi (baseNeighbors x) hbound
  have hiff : ∀ w, w ∈ l ↔
      (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w := by
    intro w
    constructor
    · intro hw
      rcases (mem_shiftFinList k i hi (baseNeighbors x) hbound).mp hw with ⟨y, hy, rfl⟩
      exact chain_base_neighbor_adj k i x y hi hx (baseNeighbors_bound hx hy) hy hnon
    · intro ha
      rcases chain_neighbor_nonport k i x hi hx hnon w ha with ⟨y, hybase, hy28, hw⟩
      exact (mem_shiftFinList k i hi (baseNeighbors x) hbound).mpr ⟨y, hybase, hw⟩
  have hnod : l.Nodup := by
    dsimp [l]
    exact nodup_shiftFinList k i hi (baseNeighbors x) hbound hbprops.2
  have hdeg0 := deg_eq_length_of_neighborList (chainGraph k)
    (⟨28 * i + x, by omega⟩ : Fin (28 * k)) l hiff hnod
  have hlen : l.length = 3 := by
    dsimp [l]
    rw [length_shiftFinList, hbprops.1]
  exact hdeg0.trans hlen

end AllieSpec

namespace AllieSpec

def hEdgesSortedCheck : Bool :=
  hEdges.all fun e => decide (e.1 < e.2)

theorem hEdgesSortedCheck_true : hEdgesSortedCheck = true := by
  decide +kernel

theorem hEdge_lt {e : ℕ × ℕ} (he : e ∈ hEdges) : e.1 < e.2 := by
  exact of_decide_eq_true (List.all_eq_true.mp hEdgesSortedCheck_true e he)

theorem chain_base_neighbor_adj_avoid (k i x y : Nat) (hi : i < k)
    (hx : x < 28) (hy : y < 28) (hbase : y ∈ baseNeighbors x)
    (hfl : (x, y) ≠ (1, 2)) (hfr : (x, y) ≠ (19, 20))
    (hrl : (y, x) ≠ (1, 2)) (hrr : (y, x) ≠ (19, 20)) :
    (chainGraph k).Adj ⟨28 * i + x, by omega⟩ ⟨28 * i + y, by omega⟩ := by
  rcases (baseNeighbors_correct hx hy).mp hbase with hf | hr
  · have hemem := nonport_hEdge_mem_internal (blockShape k i) hf hfl hfr
    have hxy := internalEdge_lt (blockShape k i) hemem
    exact chain_internal_adj k i x y hi hx hy hxy hemem
  · have hemem := nonport_hEdge_mem_internal (blockShape k i) hr hrl hrr
    have hxy := internalEdge_lt (blockShape k i) hemem
    exact (chain_internal_adj k i y x hi hy hx hxy hemem).symm

theorem chain_join_prev19_adj1 (k i : Nat) (hi : i < k) (hpos : 0 < i) :
    (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ ⟨28 * (i - 1) + 19, by omega⟩ := by
  have hj := chain_join_adj19 k (i - 1) (by omega)
  have ht : (⟨28 * ((i - 1) + 1) + 1, by omega⟩ : Fin (28 * k)) =
      ⟨28 * i + 1, by omega⟩ := by
    apply Fin.ext
    change 28 * ((i - 1) + 1) + 1 = 28 * i + 1
    omega
  rw [ht] at hj
  exact hj.symm

theorem chain_join_prev20_adj2 (k i : Nat) (hi : i < k) (hpos : 0 < i) :
    (chainGraph k).Adj ⟨28 * i + 2, by omega⟩ ⟨28 * (i - 1) + 20, by omega⟩ := by
  have hj := chain_join_adj20 k (i - 1) (by omega)
  have ht : (⟨28 * ((i - 1) + 1) + 2, by omega⟩ : Fin (28 * k)) =
      ⟨28 * i + 2, by omega⟩ := by
    apply Fin.ext
    change 28 * ((i - 1) + 1) + 2 = 28 * i + 2
    omega
  rw [ht] at hj
  exact hj.symm

end AllieSpec

namespace AllieSpec

theorem fin_block_lt (w : Fin (28 * k)) : w.val / 28 < k := by
  have hw := w.isLt
  rw [Nat.div_lt_iff_lt_mul (show 0 < 28 by decide)]
  omega

theorem fin_eq_block (w : Fin (28 * k)) {i y : Nat}
    (hdiv : w.val / 28 = i) (hmod : w.val % 28 = y) :
    w = ⟨28 * i + y, by
      have hd := Nat.div_add_mod w.val 28
      rw [hdiv, hmod] at hd
      omega⟩ := by
  apply Fin.ext
  change w.val = 28 * i + y
  have hd := Nat.div_add_mod w.val 28
  rw [hdiv, hmod] at hd
  omega

theorem chain_neighbor_cases (k i x : Nat) (hi : i < k) (hx : x < 28)
    (w : Fin (28 * k))
    (hadj : (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w) :
    (∃ y, y ∈ baseNeighbors x ∧ w.val / 28 = i ∧ w.val % 28 = y) ∨
    (w.val / 28 = i + 1 ∧
      ((x = 19 ∧ w.val % 28 = 1) ∨ (x = 20 ∧ w.val % 28 = 2))) ∨
    (w.val / 28 + 1 = i ∧
      ((w.val % 28 = 19 ∧ x = 1) ∨ (w.val % 28 = 20 ∧ x = 2))) := by
  have hdivu := block_div i x hx
  have hmodu := block_mod i x hx
  have h := (chainGraph_adj k _ _).mp hadj
  rcases h with ⟨hne, hor⟩
  rcases hor with hrel | hrel
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      refine Or.inl ⟨w.val % 28, ?_, ?_, rfl⟩
      · have hy : w.val % 28 < 28 := Nat.mod_lt _ (by decide)
        have hm : (x, w.val % 28) ∈ hEdges := by simpa [hmodu] using hmem
        exact (baseNeighbors_correct hx hy).mpr (Or.inl hm)
      · rw [hdivu] at hsame
        exact hsame.symm
    · rcases hjoin with ⟨hblock, hport⟩
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [hdivu] at hblock
        exact hblock
      · simpa [hmodu] using hport
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      refine Or.inl ⟨w.val % 28, ?_, ?_, rfl⟩
      · have hy : w.val % 28 < 28 := Nat.mod_lt _ (by decide)
        have hm : (w.val % 28, x) ∈ hEdges := by simpa [hmodu] using hmem
        exact (baseNeighbors_correct hx hy).mpr (Or.inr hm)
      · rw [hdivu] at hsame
        exact hsame
    · rcases hjoin with ⟨hblock, hport⟩
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [hdivu] at hblock
        exact hblock.symm
      · simpa [hmodu] using hport

theorem chain_not_adj_left_port (k i : Nat) (hi : i < k) (hpos : 0 < i) :
    ¬ (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ ⟨28 * i + 2, by omega⟩ := by
  intro hadj
  have hdivu := block_div i 1 (by decide)
  have hmodu := block_mod i 1 (by decide)
  have hdivp := block_div i 2 (by decide)
  have hmodp := block_mod i 2 (by decide)
  have h := (chainGraph_adj k _ _).mp hadj
  rcases h with ⟨hne, hor⟩
  rcases hor with hrel | hrel
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      have hp : ((⟨28 * i + 1, by omega⟩ : Fin (28 * k)).val % 28,
          (⟨28 * i + 2, by omega⟩ : Fin (28 * k)).val % 28) = (1, 2) := by
        rw [hmodu, hmodp]
      exact hnl ⟨hp, by rw [hdivu]; exact hpos⟩
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
      · have hxe : 1 = 19 := by simpa [hmodu] using hx19
        omega
      · have hxe : 1 = 20 := by simpa [hmodu] using hx20
        omega
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      have hm : (2, 1) ∈ hEdges := by simpa [hmodp, hmodu] using hmem
      have hlt := hEdge_lt hm
      omega
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨hw19, -⟩ | ⟨hw20, -⟩
      · have hwe : 2 = 19 := by simpa [hmodp] using hw19
        omega
      · have hwe : 2 = 20 := by simpa [hmodp] using hw20
        omega

theorem chain_not_adj_right_port (k i : Nat) (hi : i < k) (hright : i + 1 < k) :
    ¬ (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ ⟨28 * i + 20, by omega⟩ := by
  intro hadj
  have hdivu := block_div i 19 (by decide)
  have hmodu := block_mod i 19 (by decide)
  have hdivp := block_div i 20 (by decide)
  have hmodp := block_mod i 20 (by decide)
  have h := (chainGraph_adj k _ _).mp hadj
  rcases h with ⟨hne, hor⟩
  rcases hor with hrel | hrel
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      have hp : ((⟨28 * i + 19, by omega⟩ : Fin (28 * k)).val % 28,
          (⟨28 * i + 20, by omega⟩ : Fin (28 * k)).val % 28) = (19, 20) := by
        rw [hmodu, hmodp]
      exact hnr ⟨hp, by rw [hdivu]; exact hright⟩
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨-, hw1⟩ | ⟨-, hw2⟩
      · have hwe : 20 = 1 := by simpa [hmodp] using hw1
        omega
      · have hwe : 20 = 2 := by simpa [hmodp] using hw2
        omega
  · unfold chainRel at hrel
    rcases hrel with hin | hjoin
    · rcases hin with ⟨hsame, hmem, hnl, hnr⟩
      have hm : (20, 19) ∈ hEdges := by simpa [hmodp, hmodu] using hmem
      have hlt := hEdge_lt hm
      omega
    · rcases hjoin with ⟨hblock, hport⟩
      rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
      · have hxe : 19 = 1 := by simpa [hmodu] using hx1
        omega
      · have hxe : 19 = 2 := by simpa [hmodu] using hx2
        omega

theorem same_block_fin_ne {k i x y : Nat} (hi : i < k) (hx : x < 28) (hy : y < 28)
    (hxy : x ≠ y) :
    (⟨28 * i + x, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * i + y, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  change 28 * i + x = 28 * i + y at hv
  omega

theorem prev_block_fin_ne {k i x q : Nat} (hi : i < k) (hpos : 0 < i)
    (hx : x < 28) (hq : q < 28) :
    (⟨28 * i + x, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * (i - 1) + q, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  change 28 * i + x = 28 * (i - 1) + q at hv
  omega

theorem next_block_fin_ne {k i x q : Nat} (hi : i < k) (hright : i + 1 < k)
    (hx : x < 28) (hq : q < 28) :
    (⟨28 * i + x, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * (i + 1) + q, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  change 28 * i + x = 28 * (i + 1) + q at hv
  omega

theorem honly_left_middle (k i x a b p q : Nat) (hi : i < k) (hpos : 0 < i)
    (hx : x < 28) (ha : a < 28) (hb : b < 28) (hp : p < 28) (hq : q < 28)
    (hcases : ∀ y, y ∈ baseNeighbors x → y = a ∨ y = b ∨ y = p)
    (hmiss : ¬ (chainGraph k).Adj ⟨28 * i + x, by omega⟩ ⟨28 * i + p, by omega⟩)
    (hnoforward : x ≠ 19 ∧ x ≠ 20)
    (hbackchar : ∀ m, ((m = 19 ∧ x = 1) ∨ (m = 20 ∧ x = 2)) → m = q) :
    ∀ w, (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w →
      w = ⟨28 * i + a, by omega⟩ ∨ w = ⟨28 * i + b, by omega⟩ ∨
        w = ⟨28 * (i - 1) + q, by omega⟩ := by
  intro w hadj
  have hx28 : x < 28 := hx
  rcases chain_neighbor_cases k i x hi hx w hadj with hin | hf | hb
  · rcases hin with ⟨y, hybase, hdiv, hmod⟩
    have hy : y < 28 := baseNeighbors_bound hx hybase
    rcases hcases y hybase with hya | hyb | hyp
    · have hw := fin_eq_block w hdiv (by simpa [hya] using hmod)
      exact Or.inl hw
    · have hw := fin_eq_block w hdiv (by simpa [hyb] using hmod)
      exact Or.inr (Or.inl hw)
    · have hw := fin_eq_block w hdiv (by simpa [hyp] using hmod)
      rw [← hw] at hmiss
      exact False.elim (hmiss hadj)
  · rcases hf with ⟨hdiv, hport⟩
    rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
    · exact False.elim (hnoforward.1 hx19)
    · exact False.elim (hnoforward.2 hx20)
  · rcases hb with ⟨hdivplus, hport⟩
    have hqmem : w.val % 28 = q := hbackchar _ hport
    have hdivprev : w.val / 28 = i - 1 := by omega
    have hw := fin_eq_block w hdivprev hqmem
    exact Or.inr (Or.inr hw)

end AllieSpec


namespace AllieSpec

theorem honly_right_middle (k i x a b p q : Nat) (hi : i < k) (hright : i + 1 < k)
    (hx : x < 28) (ha : a < 28) (hb : b < 28) (hp : p < 28) (hq : q < 28)
    (hcases : ∀ y, y ∈ baseNeighbors x → y = a ∨ y = b ∨ y = p)
    (hmiss : ¬ (chainGraph k).Adj ⟨28 * i + x, by omega⟩ ⟨28 * i + p, by omega⟩)
    (hnoback : x ≠ 1 ∧ x ≠ 2)
    (hfwdchar : ∀ m, ((x = 19 ∧ m = 1) ∨ (x = 20 ∧ m = 2)) → m = q) :
    ∀ w, (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w →
      w = ⟨28 * i + a, by omega⟩ ∨ w = ⟨28 * i + b, by omega⟩ ∨
        w = ⟨28 * (i + 1) + q, by omega⟩ := by
  intro w hadj
  rcases chain_neighbor_cases k i x hi hx w hadj with hin | hf | hb
  · rcases hin with ⟨y, hybase, hdiv, hmod⟩
    have hy : y < 28 := baseNeighbors_bound hx hybase
    rcases hcases y hybase with hya | hyb | hyp
    · have hw := fin_eq_block w hdiv (by simpa [hya] using hmod)
      exact Or.inl hw
    · have hw := fin_eq_block w hdiv (by simpa [hyb] using hmod)
      exact Or.inr (Or.inl hw)
    · have hw := fin_eq_block w hdiv (by simpa [hyp] using hmod)
      rw [← hw] at hmiss
      exact False.elim (hmiss hadj)
  · rcases hf with ⟨hdiv, hport⟩
    have hqmem : w.val % 28 = q := hfwdchar _ hport
    have hw := fin_eq_block w hdiv hqmem
    exact Or.inr (Or.inr hw)
  · rcases hb with ⟨hdivplus, hport⟩
    rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
    · exact False.elim (hnoback.1 hx1)
    · exact False.elim (hnoback.2 hx2)

end AllieSpec

namespace AllieSpec

theorem honly_left_zero (k x a b p : Nat) (hk : 0 < k) (hx : x < 28)
    (ha : a < 28) (hb : b < 28) (hp : p < 28)
    (hcases : ∀ y, y ∈ baseNeighbors x → y = a ∨ y = b ∨ y = p)
    (hnoforward : x ≠ 19 ∧ x ≠ 20) :
    ∀ w, (chainGraph k).Adj ⟨x, by omega⟩ w →
      w = ⟨a, by omega⟩ ∨ w = ⟨b, by omega⟩ ∨ w = ⟨p, by omega⟩ := by
  intro w hadj0
  have hadj : (chainGraph k).Adj ⟨28 * 0 + x, by omega⟩ w := by
    simpa using hadj0
  rcases chain_neighbor_cases k 0 x hk hx w hadj with hin | hf | hb
  · rcases hin with ⟨y, hybase, hdiv, hmod⟩
    have hy : y < 28 := baseNeighbors_bound hx hybase
    rcases hcases y hybase with hya | hyb | hyp
    · have hw := fin_eq_block w hdiv (by simpa [hya] using hmod)
      exact Or.inl (by simpa using hw)
    · have hw := fin_eq_block w hdiv (by simpa [hyb] using hmod)
      exact Or.inr (Or.inl (by simpa using hw))
    · have hw := fin_eq_block w hdiv (by simpa [hyp] using hmod)
      exact Or.inr (Or.inr (by simpa using hw))
  · rcases hf with ⟨hdiv, hport⟩
    rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
    · exact False.elim (hnoforward.1 hx19)
    · exact False.elim (hnoforward.2 hx20)
  · rcases hb with ⟨hdivplus, hport⟩
    omega

theorem honly_right_last (k i x a b p : Nat) (hi : i < k) (hlast : i + 1 = k)
    (hx : x < 28) (ha : a < 28) (hb : b < 28) (hp : p < 28)
    (hcases : ∀ y, y ∈ baseNeighbors x → y = a ∨ y = b ∨ y = p)
    (hnoback : x ≠ 1 ∧ x ≠ 2) :
    ∀ w, (chainGraph k).Adj ⟨28 * i + x, by omega⟩ w →
      w = ⟨28 * i + a, by omega⟩ ∨ w = ⟨28 * i + b, by omega⟩ ∨
        w = ⟨28 * i + p, by omega⟩ := by
  intro w hadj
  rcases chain_neighbor_cases k i x hi hx w hadj with hin | hf | hb
  · rcases hin with ⟨y, hybase, hdiv, hmod⟩
    have hy : y < 28 := baseNeighbors_bound hx hybase
    rcases hcases y hybase with hya | hyb | hyp
    · have hw := fin_eq_block w hdiv (by simpa [hya] using hmod)
      exact Or.inl hw
    · have hw := fin_eq_block w hdiv (by simpa [hyb] using hmod)
      exact Or.inr (Or.inl hw)
    · have hw := fin_eq_block w hdiv (by simpa [hyp] using hmod)
      exact Or.inr (Or.inr hw)
  · rcases hf with ⟨hdiv, hport⟩
    have hwlt := fin_block_lt w
    omega
  · rcases hb with ⟨hdivplus, hport⟩
    rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
    · exact False.elim (hnoback.1 hx1)
    · exact False.elim (hnoback.2 hx2)

end AllieSpec


namespace AllieSpec

theorem chain_cubic_x1_middle (k i : Nat) (hi : i < k) (hpos : 0 < i) :
    deg (chainGraph k) (⟨28 * i + 1, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 0, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 6, by omega⟩
  let C : Fin (28 * k) := ⟨28 * (i - 1) + 19, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 0 6 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @prev_block_fin_ne k i 0 19 hi hpos (by decide) (by decide)
  have hBC : B ≠ C := @prev_block_fin_ne k i 6 19 hi hpos (by decide) (by decide)
  have hA : (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 1 0 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 1 6 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ C := by
    simpa [C] using chain_join_prev19_adj1 k i hi hpos
  have honly0 := honly_left_middle k i 1 0 6 2 19 hi hpos (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 1 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (chain_not_adj_left_port k i hi hpos)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 1, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x2_middle (k i : Nat) (hi : i < k) (hpos : 0 < i) :
    deg (chainGraph k) (⟨28 * i + 2, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 3, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 7, by omega⟩
  let C : Fin (28 * k) := ⟨28 * (i - 1) + 20, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 3 7 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @prev_block_fin_ne k i 3 20 hi hpos (by decide) (by decide)
  have hBC : B ≠ C := @prev_block_fin_ne k i 7 20 hi hpos (by decide) (by decide)
  have hA : (chainGraph k).Adj ⟨28 * i + 2, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 2 3 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 2, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 2 7 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 2, by omega⟩ C := by
    simpa [C] using chain_join_prev20_adj2 k i hi hpos
  have honly0 := honly_left_middle k i 2 3 7 1 20 hi hpos (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 2 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (fun h => chain_not_adj_left_port k i hi hpos h.symm)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 2, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x19_middle (k i : Nat) (hi : i < k) (hright : i + 1 < k) :
    deg (chainGraph k) (⟨28 * i + 19, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 18, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 24, by omega⟩
  let C : Fin (28 * k) := ⟨28 * (i + 1) + 1, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 18 24 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @next_block_fin_ne k i 18 1 hi hright (by decide) (by decide)
  have hBC : B ≠ C := @next_block_fin_ne k i 24 1 hi hright (by decide) (by decide)
  have hA : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 19 18 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 19 24 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ C := by
    simpa [C] using chain_join_adj19 k i hright
  have honly0 := honly_right_middle k i 19 18 24 20 1 hi hright (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 19 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (chain_not_adj_right_port k i hi hright)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x20_middle (k i : Nat) (hi : i < k) (hright : i + 1 < k) :
    deg (chainGraph k) (⟨28 * i + 20, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 21, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 25, by omega⟩
  let C : Fin (28 * k) := ⟨28 * (i + 1) + 2, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 21 25 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @next_block_fin_ne k i 21 2 hi hright (by decide) (by decide)
  have hBC : B ≠ C := @next_block_fin_ne k i 25 2 hi hright (by decide) (by decide)
  have hA : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 20 21 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 20 25 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ C := by
    simpa [C] using chain_join_adj20 k i hright
  have honly0 := honly_right_middle k i 20 21 25 19 2 hi hright (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 20 from hy)
      simp [baseNeighbors] at hc
      tauto)
    (fun h => chain_not_adj_right_port k i hi hright h.symm)
    ⟨by decide, by decide⟩
    (by
      intro m hm
      rcases hm with hm | hm <;> omega)
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x1_zero (k : Nat) (hk : 0 < k) :
    deg (chainGraph k) (⟨1, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨0, by omega⟩
  let B : Fin (28 * k) := ⟨6, by omega⟩
  let C : Fin (28 * k) := ⟨2, by omega⟩
  have hAB : A ≠ B := by intro h; have hv := congrArg Fin.val h; simp [A, B] at hv
  have hAC : A ≠ C := by intro h; have hv := congrArg Fin.val h; simp [A, C] at hv
  have hBC : B ≠ C := by intro h; have hv := congrArg Fin.val h; simp [B, C] at hv
  have hleftfalse : left (blockShape k 0) = false := by
    by_cases hk1 : k = 1 <;> simp [blockShape, hk1, left]
  have hportmem : (1, 2) ∈ internalEdges (blockShape k 0) :=
    (leftPort_mem_iff _).mpr hleftfalse
  have hA : (chainGraph k).Adj ⟨1, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k 0 1 0 hk (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨1, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k 0 1 6 hk (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨1, by omega⟩ C := by
    have hh := chain_internal_adj k 0 1 2 hk (by decide) (by decide) (by decide) hportmem
    simpa [C] using hh
  have honly0 := honly_left_zero k 1 0 6 2 hk (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 1 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have honly : ∀ w, (chainGraph k).Adj ⟨1, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x2_zero (k : Nat) (hk : 0 < k) :
    deg (chainGraph k) (⟨2, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨3, by omega⟩
  let B : Fin (28 * k) := ⟨7, by omega⟩
  let C : Fin (28 * k) := ⟨1, by omega⟩
  have hAB : A ≠ B := by intro h; have hv := congrArg Fin.val h; simp [A, B] at hv
  have hAC : A ≠ C := by intro h; have hv := congrArg Fin.val h; simp [A, C] at hv
  have hBC : B ≠ C := by intro h; have hv := congrArg Fin.val h; simp [B, C] at hv
  have hleftfalse : left (blockShape k 0) = false := by
    by_cases hk1 : k = 1 <;> simp [blockShape, hk1, left]
  have hportmem : (1, 2) ∈ internalEdges (blockShape k 0) :=
    (leftPort_mem_iff _).mpr hleftfalse
  have hA : (chainGraph k).Adj ⟨2, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k 0 2 3 hk (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨2, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k 0 2 7 hk (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨2, by omega⟩ C := by
    have hh := chain_internal_adj k 0 1 2 hk (by decide) (by decide) (by decide) hportmem
    simpa [C] using hh.symm
  have honly0 := honly_left_zero k 2 3 7 1 hk (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 2 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have honly : ∀ w, (chainGraph k).Adj ⟨2, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x19_last (k i : Nat) (hi : i < k) (hlast : i + 1 = k) :
    deg (chainGraph k) (⟨28 * i + 19, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 18, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 24, by omega⟩
  let C : Fin (28 * k) := ⟨28 * i + 20, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 18 24 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @same_block_fin_ne k i 18 20 hi (by decide) (by decide) (by decide)
  have hBC : B ≠ C := @same_block_fin_ne k i 24 20 hi (by decide) (by decide) (by decide)
  have hrightfalse : right (blockShape k i) = false := by
    by_cases hk1 : k = 1
    · simp [blockShape, hk1, right]
    · have hi0ne : i ≠ 0 := by
        intro hi0
        apply hk1
        omega
      simp [blockShape, hk1, hlast, hi0ne, right]
  have hportmem : (19, 20) ∈ internalEdges (blockShape k i) :=
    (rightPort_mem_iff _).mpr hrightfalse
  have hA : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 19 18 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 19 24 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ C := by
    have hh := chain_internal_adj k i 19 20 hi (by decide) (by decide) (by decide) hportmem
    simpa [C] using hh
  have honly0 := honly_right_last k i 19 18 24 20 hi hlast (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 19 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

theorem chain_cubic_x20_last (k i : Nat) (hi : i < k) (hlast : i + 1 = k) :
    deg (chainGraph k) (⟨28 * i + 20, by omega⟩ : Fin (28 * k)) = 3 := by
  let A : Fin (28 * k) := ⟨28 * i + 21, by omega⟩
  let B : Fin (28 * k) := ⟨28 * i + 25, by omega⟩
  let C : Fin (28 * k) := ⟨28 * i + 19, by omega⟩
  have hAB : A ≠ B := @same_block_fin_ne k i 21 25 hi (by decide) (by decide) (by decide)
  have hAC : A ≠ C := @same_block_fin_ne k i 21 19 hi (by decide) (by decide) (by decide)
  have hBC : B ≠ C := @same_block_fin_ne k i 25 19 hi (by decide) (by decide) (by decide)
  have hrightfalse : right (blockShape k i) = false := by
    by_cases hk1 : k = 1
    · simp [blockShape, hk1, right]
    · have hi0ne : i ≠ 0 := by
        intro hi0
        apply hk1
        omega
      simp [blockShape, hk1, hlast, hi0ne, right]
  have hportmem : (19, 20) ∈ internalEdges (blockShape k i) :=
    (rightPort_mem_iff _).mpr hrightfalse
  have hA : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ A := by
    simpa [A] using chain_base_neighbor_adj_avoid k i 20 21 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hB : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ B := by
    simpa [B] using chain_base_neighbor_adj_avoid k i 20 25 hi (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hC : (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ C := by
    have hh := chain_internal_adj k i 19 20 hi (by decide) (by decide) (by decide) hportmem
    simpa [C] using hh.symm
  have honly0 := honly_right_last k i 20 21 25 19 hi hlast (by decide) (by decide) (by decide) (by decide)
    (by
      intro y hy
      have hc := (show y ∈ baseNeighbors 20 from hy)
      simp [baseNeighbors] at hc
      tauto)
    ⟨by decide, by decide⟩
  have honly : ∀ w, (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ w →
      w = A ∨ w = B ∨ w = C := by
    intro w hw
    simpa [A, B, C] using honly0 w hw
  exact test_deg3 (chainGraph k) _ A B C hAB hAC hBC hA hB hC honly

end AllieSpec


namespace AllieSpec

theorem chain_cubic_proof (k : Nat) (hk : 1 ≤ k) : IsCubic (chainGraph k) := by
  intro v
  rcases v with ⟨n, hn⟩
  have hvcan : (⟨n, hn⟩ : Fin (28 * k)) =
      ⟨28 * (n / 28) + n % 28, by
        have hd := Nat.div_add_mod n 28
        omega⟩ := by
    apply Fin.ext
    change n = 28 * (n / 28) + n % 28
    exact (Nat.div_add_mod n 28).symm
  rw [hvcan]
  have hi : n / 28 < k := by
    rw [Nat.div_lt_iff_lt_mul (show 0 < 28 by decide)]
    omega
  have hx : n % 28 < 28 := Nat.mod_lt _ (by decide)
  by_cases h1 : n % 28 = 1
  · have hvx : (⟨28 * (n / 28) + n % 28, by
        have hd := Nat.div_add_mod n 28
        omega⟩ : Fin (28 * k)) = ⟨28 * (n / 28) + 1, by omega⟩ := by
      apply Fin.ext
      change 28 * (n / 28) + n % 28 = 28 * (n / 28) + 1
      omega
    rw [hvx]
    by_cases hi0 : n / 28 = 0
    · simpa [hi0] using chain_cubic_x1_zero k (by omega)
    · exact chain_cubic_x1_middle k (n / 28) hi (Nat.pos_of_ne_zero hi0)
  · by_cases h2 : n % 28 = 2
    · have hvx : (⟨28 * (n / 28) + n % 28, by
          have hd := Nat.div_add_mod n 28
          omega⟩ : Fin (28 * k)) = ⟨28 * (n / 28) + 2, by omega⟩ := by
        apply Fin.ext
        change 28 * (n / 28) + n % 28 = 28 * (n / 28) + 2
        omega
      rw [hvx]
      by_cases hi0 : n / 28 = 0
      · simpa [hi0] using chain_cubic_x2_zero k (by omega)
      · exact chain_cubic_x2_middle k (n / 28) hi (Nat.pos_of_ne_zero hi0)
    · by_cases h19 : n % 28 = 19
      · have hvx : (⟨28 * (n / 28) + n % 28, by
            have hd := Nat.div_add_mod n 28
            omega⟩ : Fin (28 * k)) = ⟨28 * (n / 28) + 19, by omega⟩ := by
          apply Fin.ext
          change 28 * (n / 28) + n % 28 = 28 * (n / 28) + 19
          omega
        rw [hvx]
        by_cases hlast : n / 28 + 1 = k
        · exact chain_cubic_x19_last k (n / 28) hi hlast
        · have hright : n / 28 + 1 < k := by omega
          exact chain_cubic_x19_middle k (n / 28) hi hright
      · by_cases h20 : n % 28 = 20
        · have hvx : (⟨28 * (n / 28) + n % 28, by
              have hd := Nat.div_add_mod n 28
              omega⟩ : Fin (28 * k)) = ⟨28 * (n / 28) + 20, by omega⟩ := by
            apply Fin.ext
            change 28 * (n / 28) + n % 28 = 28 * (n / 28) + 20
            omega
          rw [hvx]
          by_cases hlast : n / 28 + 1 = k
          · exact chain_cubic_x20_last k (n / 28) hi hlast
          · have hright : n / 28 + 1 < k := by omega
            exact chain_cubic_x20_middle k (n / 28) hi hright
        · have hnp : nonPort (n % 28) :=
            ⟨fun h => h1 h, fun h => h2 h, fun h => h19 h, fun h => h20 h⟩
          exact chain_cubic_nonport k (n / 28) (n % 28) hi hx hnp

end AllieSpec
