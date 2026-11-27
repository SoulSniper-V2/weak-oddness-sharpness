import AllieSpec.Chain
import SnarkOddness.BlockGeometry

/-! Connectivity and bridgelessness infrastructure for the chain witness. -/

namespace AllieSpec

def blockShape (k i : ℕ) : SnarkOddness.Resistance.Shape :=
  if k = 1 then .single
  else if i = 0 then .cap
  else if i + 1 = k then .final
  else .middle

theorem internalEdges_subset_hEdges (s : SnarkOddness.Resistance.Shape) :
    ∀ e ∈ SnarkOddness.Resistance.internalEdges s, e ∈ AllieSpec.hEdges := by
  have h : (SnarkOddness.Resistance.internalEdges s).all
      (fun e => AllieSpec.hEdges.contains e) = true := by
    cases s <;> decide +kernel
  intro e he
  have he' := List.contains_iff_mem.mp (List.all_eq_true.mp h e he)
  exact he'

theorem internalEdge_bounds (s : SnarkOddness.Resistance.Shape)
    {e : ℕ × ℕ} (he : e ∈ SnarkOddness.Resistance.internalEdges s) :
    e.1 < 28 ∧ e.2 < 28 := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (SnarkOddness.BlockGeometry.local_edges_fit s) e he)

theorem internalEdge_lt (s : SnarkOddness.Resistance.Shape)
    {e : ℕ × ℕ} (he : e ∈ SnarkOddness.Resistance.internalEdges s) :
    e.1 < e.2 := by
  have h : (SnarkOddness.Resistance.internalEdges s).all
      (fun e => decide (e.1 < e.2)) = true := by
    cases s <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

theorem internalEdges_nodup (s : SnarkOddness.Resistance.Shape) :
    (SnarkOddness.Resistance.internalEdges s).Nodup := by
  cases s <;> decide

theorem leftPort_mem_iff (s : SnarkOddness.Resistance.Shape) :
    (1, 2) ∈ SnarkOddness.Resistance.internalEdges s ↔
      SnarkOddness.Resistance.left s = false := by
  cases s <;> decide

theorem rightPort_mem_iff (s : SnarkOddness.Resistance.Shape) :
    (19, 20) ∈ SnarkOddness.Resistance.internalEdges s ↔
      SnarkOddness.Resistance.right s = false := by
  cases s <;> decide

end AllieSpec

namespace AllieSpec

open SnarkOddness
open SnarkOddness.Resistance
open SnarkOddness.Connectivity

theorem blockShape_left_true_of_pos {k i : Nat} (hi : i < k) (h0 : 0 < i) :
    left (blockShape k i) = true := by
  unfold blockShape
  split_ifs with hk1 hi0 hlast
  · omega
  · omega
  · rfl
  · rfl

theorem blockShape_right_true_of_not_last {k i : Nat} (hi : i < k) (hlast : i + 1 < k) :
    right (blockShape k i) = true := by
  unfold blockShape
  split_ifs with hk1 hi0 hend
  · omega
  · rfl
  · omega
  · rfl

theorem connected_bounds_iff {edges : List GraphCore.Edge}
    (hb : ∀ e ∈ edges, e.1 < 28 ∧ e.2 < 28) {u v : Nat}
    (h : Connected edges u v) : u < 28 ↔ v < 28 := by
  induction h with
  | refl u => exact Iff.rfl
  | @edge e he =>
      have hh := hb e he
      exact ⟨fun _ => hh.2, fun _ => hh.1⟩
  | symm h ih => exact ih.symm
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem chain_internal_adj (k i x y : Nat) (hi : i < k)
    (hx : x < 28) (hy : y < 28) (hxy : x < y)
    (he : (x, y) ∈ internalEdges (blockShape k i)) :
    (chainGraph k).Adj ⟨28 * i + x, by omega⟩ ⟨28 * i + y, by omega⟩ := by
  have hdivx : (28 * i + x) / 28 = i := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) i x, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hdivy : (28 * i + y) / 28 = i := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) i y, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmodx : (28 * i + x) % 28 = x := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have hmody : (28 * i + y) % 28 = y := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hne : (⟨28 * i + x, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * i + y, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  refine (chainGraph_adj k _ _).mpr ⟨hne, Or.inl ?_⟩
  unfold chainRel
  left
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdivx, hdivy]
  · simpa [hmodx, hmody] using internalEdges_subset_hEdges (blockShape k i) (x, y) he
  · intro hbad
    rcases hbad with ⟨hpair, hpos⟩
    rw [hmodx, hmody] at hpair
    rw [hdivx] at hpos
    rw [hpair] at he
    have hleft := blockShape_left_true_of_pos hi hpos
    have hfalse := (leftPort_mem_iff (blockShape k i)).mp he
    simp [hleft] at hfalse
  · intro hbad
    rcases hbad with ⟨hpair, hpos⟩
    rw [hmodx, hmody] at hpair
    rw [hdivx] at hpos
    rw [hpair] at he
    have hright := blockShape_right_true_of_not_last hi hpos
    have hfalse := (rightPort_mem_iff (blockShape k i)).mp he
    simp [hright] at hfalse

theorem chain_internal_deleted_adj (k i x y : Nat) (hi : i < k)
    (hx : x < 28) (hy : y < 28) (hxy : x < y)
    (he : (x, y) ∈ internalEdges (blockShape k i))
    (a b : Fin (28 * k))
    (hneBanned : (x, y) ≠ (min a.val b.val - 28 * i, max a.val b.val - 28 * i)) :
    ((chainGraph k).deleteEdges {s(a, b)}).Adj
      ⟨28 * i + x, by omega⟩ ⟨28 * i + y, by omega⟩ := by
  have adj := chain_internal_adj k i x y hi hx hy hxy he
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨adj, ?_⟩
  intro hs
  have hs' : s((⟨28 * i + x, by omega⟩ : Fin (28 * k)), ⟨28 * i + y, by omega⟩) = s(a, b) := by
    simpa using hs
  rw [Sym2.eq_iff] at hs'
  rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    simp at hv1 hv2
    have hp : (x, y) = (min a.val b.val - 28 * i, max a.val b.val - 28 * i) := by
      rw [Prod.ext_iff]
      constructor <;> omega
    exact hneBanned hp
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    simp at hv1 hv2
    have hp : (x, y) = (min a.val b.val - 28 * i, max a.val b.val - 28 * i) := by
      rw [Prod.ext_iff]
      constructor <;> omega
    exact hneBanned hp

theorem chain_local_reachable_delete (k i r q : Nat) (hi : i < k)
    (hr : r < 28) (hq : q < 28) (a b : Fin (28 * k)) :
    ((chainGraph k).deleteEdges {s(a, b)}).Reachable
      ⟨28 * i + r, by omega⟩ ⟨28 * i + q, by omega⟩ := by
  let bannedLocal : GraphCore.Edge :=
    (min a.val b.val - 28 * i, max a.val b.val - 28 * i)
  let edges : List GraphCore.Edge := (internalEdges (blockShape k i)).erase bannedLocal
  have hconn : Connected edges r q := by
    simpa [edges, bannedLocal] using
      (SnarkOddness.BlockGeometry.no_internal_bridge (blockShape k i) bannedLocal r q hr hq)
  have hbound : ∀ e ∈ edges, e.1 < 28 ∧ e.2 < 28 := by
    intro e he
    exact internalEdge_bounds (blockShape k i) (List.mem_of_mem_erase he)
  have transport : ∀ {u v : Nat}, Connected edges u v →
      ∀ hu : u < 28, ∀ hv : v < 28,
        ((chainGraph k).deleteEdges {s(a, b)}).Reachable
          ⟨28 * i + u, by omega⟩ ⟨28 * i + v, by omega⟩ := by
    intro u v h
    induction h with
    | refl u =>
        intro hu hv
        exact SimpleGraph.Reachable.refl _
    | @edge e he =>
        intro hu hv
        rcases e with ⟨x, y⟩
        have hemem : (x, y) ∈ internalEdges (blockShape k i) := List.mem_of_mem_erase he
        have hn : (internalEdges (blockShape k i)).Nodup :=
          internalEdges_nodup (blockShape k i)
        have hne : (x, y) ≠ bannedLocal := (hn.mem_erase_iff.mp he).1
        have hb := internalEdge_bounds (blockShape k i) hemem
        have hxy := internalEdge_lt (blockShape k i) hemem
        exact SimpleGraph.Adj.reachable
          (chain_internal_deleted_adj k i x y hi hb.1 hb.2 hxy hemem a b hne)
    | symm h ih =>
        intro hu hv
        exact (ih hv hu).symm
    | @trans u v w h1 h2 ih1 ih2 =>
        intro hu hv
        have hmid : v < 28 := (connected_bounds_iff hbound h1).mp hu
        exact (ih1 hu hmid).trans (ih2 hmid hv)
  exact transport hconn hr hq

end AllieSpec

namespace AllieSpec

open SnarkOddness
open SnarkOddness.Resistance
open SnarkOddness.Connectivity

theorem chain_join_adj19 (k i : Nat) (hi : i + 1 < k) :
    (chainGraph k).Adj ⟨28 * i + 19, by omega⟩ ⟨28 * (i + 1) + 1, by omega⟩ := by
  have hdivu : (28 * i + 19) / 28 = i := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) i 19, Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hdivv : (28 * (i + 1) + 1) / 28 = i + 1 := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) (i + 1) 1, Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hmodu : (28 * i + 19) % 28 = 19 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hmodv : (28 * (i + 1) + 1) % 28 = 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hne : (⟨28 * i + 19, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * (i + 1) + 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  refine (chainGraph_adj k _ _).mpr ⟨hne, Or.inl ?_⟩
  unfold chainRel
  right
  constructor
  · rw [hdivv, hdivu]
  · left
    constructor <;> simp [hmodu, hmodv]

theorem chain_join_adj20 (k i : Nat) (hi : i + 1 < k) :
    (chainGraph k).Adj ⟨28 * i + 20, by omega⟩ ⟨28 * (i + 1) + 2, by omega⟩ := by
  have hdivu : (28 * i + 20) / 28 = i := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) i 20, Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hdivv : (28 * (i + 1) + 2) / 28 = i + 1 := by
    rw [Nat.mul_add_div (show 0 < 28 by decide) (i + 1) 2, Nat.div_eq_of_lt (by decide), Nat.add_zero]
  have hmodu : (28 * i + 20) % 28 = 20 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hmodv : (28 * (i + 1) + 2) % 28 = 2 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
  have hne : (⟨28 * i + 20, by omega⟩ : Fin (28 * k)) ≠ ⟨28 * (i + 1) + 2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  refine (chainGraph_adj k _ _).mpr ⟨hne, Or.inl ?_⟩
  unfold chainRel
  right
  constructor
  · rw [hdivv, hdivu]
  · right
    constructor <;> simp [hmodu, hmodv]

theorem chain_reachable_zero_delete_aux (k : Nat) (hk : 1 ≤ k) (a b : Fin (28 * k)) :
    ∀ i r (hi : i < k) (hr : r < 28),
      ((chainGraph k).deleteEdges {s(a, b)}).Reachable
        ⟨0, by omega⟩ ⟨28 * i + r, by omega⟩ := by
  intro i
  induction i with
  | zero =>
      intro r hi hr
      simpa using chain_local_reachable_delete k 0 0 r hi (by decide) hr a b
  | succ i ih =>
      intro r hi hr
      let u0 : Fin (28 * k) := ⟨28 * i + 19, by omega⟩
      let v0 : Fin (28 * k) := ⟨28 * (i + 1) + 1, by omega⟩
      let u1 : Fin (28 * k) := ⟨28 * i + 20, by omega⟩
      let v1 : Fin (28 * k) := ⟨28 * (i + 1) + 2, by omega⟩
      by_cases hfirst : s(u0, v0) = s(a, b)
      · have hsecond_neq : s(u1, v1) ≠ s(a, b) := by
          intro hsec
          have hdiag : s(u0, v0) = s(u1, v1) := hfirst.trans hsec.symm
          rw [Sym2.eq_iff] at hdiag
          rcases hdiag with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · have hv := congrArg Fin.val hA
            simp [u0, u1] at hv
          · have hv := congrArg Fin.val hA
            simp [u0, v1] at hv
            omega
        have hp : ((chainGraph k).deleteEdges {s(a, b)}).Reachable ⟨0, by omega⟩ u1 :=
          ih 20 (by omega) (by decide)
        have hcross : ((chainGraph k).deleteEdges {s(a, b)}).Adj u1 v1 := by
          rw [SimpleGraph.deleteEdges_adj]
          constructor
          · simpa [u1, v1] using chain_join_adj20 k i hi
          · intro hs
            exact hsecond_neq (by simpa using hs)
        have hloc := chain_local_reachable_delete k (i + 1) 2 r hi (by decide) hr a b
        exact (hp.trans hcross.reachable).trans hloc
      · have hp : ((chainGraph k).deleteEdges {s(a, b)}).Reachable ⟨0, by omega⟩ u0 :=
          ih 19 (by omega) (by decide)
        have hcross : ((chainGraph k).deleteEdges {s(a, b)}).Adj u0 v0 := by
          rw [SimpleGraph.deleteEdges_adj]
          constructor
          · simpa [u0, v0] using chain_join_adj19 k i hi
          · intro hs
            exact hfirst (by simpa using hs)
        have hloc := chain_local_reachable_delete k (i + 1) 1 r hi (by decide) hr a b
        exact (hp.trans hcross.reachable).trans hloc

theorem chain_reachable_zero_delete (k : Nat) (hk : 1 ≤ k) (a b x : Fin (28 * k)) :
    ((chainGraph k).deleteEdges {s(a, b)}).Reachable ⟨0, by omega⟩ x := by
  let i : Nat := x.val / 28
  let r : Nat := x.val % 28
  have hi : i < k := by
    have hx := x.isLt
    rw [Nat.div_lt_iff_lt_mul (show 0 < 28 by decide)]
    omega
  have hr : r < 28 := Nat.mod_lt _ (by decide)
  have hdecomp : x.val = 28 * i + r := by
    exact (Nat.div_add_mod x.val 28).symm
  have h0 := chain_reachable_zero_delete_aux k hk a b i r hi hr
  have hxfin : (⟨28 * i + r, by omega⟩ : Fin (28 * k)) = x := Fin.ext hdecomp.symm
  rw [hxfin] at h0
  exact h0

theorem chain_connected_proof (k : Nat) (hk : 1 ≤ k) : (chainGraph k).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let z : Fin (28 * k) := ⟨0, by omega⟩
  refine ⟨z, fun x => ?_⟩
  have h := chain_reachable_zero_delete k hk z z x
  exact h.mono (SimpleGraph.deleteEdges_le _)

theorem chain_bridgeless_proof (k : Nat) (hk : 1 ≤ k) : IsBridgeless (chainGraph k) := by
  intro u v huv
  have hzu := chain_reachable_zero_delete k hk u v u
  have hzv := chain_reachable_zero_delete k hk u v v
  exact hzu.symm.trans hzv

end AllieSpec
