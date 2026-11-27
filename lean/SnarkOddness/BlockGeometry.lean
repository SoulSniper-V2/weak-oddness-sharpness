import SnarkOddness.Connectivity
import SnarkOddness.Resistance

namespace SnarkOddness
namespace BlockGeometry

open Connectivity Resistance GraphCore

def fitsBlock (edges : List Edge) : Bool :=
  edges.all fun e => decide (e.1 < 28 ∧ e.2 < 28)

def allSameComponent (edges : List Edge) : Bool :=
  let labels := componentTable 28 edges
  (List.range 28).all fun v => decide (labels[v]?.getD 0 = labels[0]?.getD 0)

theorem local_edges_fit (s : Shape) : fitsBlock (internalEdges s) = true := by
  cases s <;> decide

theorem connected_of_test (edges : List Edge) (hfit : fitsBlock edges = true)
    (hcheck : allSameComponent edges = true) (u v : Nat) (hu : u < 28) (hv : v < 28) :
    Connected edges u v := by
  have hbound (e : Edge) (he : e ∈ edges) : e.1 < 28 ∧ e.2 < 28 :=
    of_decide_eq_true (List.all_eq_true.mp hfit e he)
  have h (w : Nat) (hw : w < 28) : componentLabels edges w = componentLabels edges 0 := by
    have htest := of_decide_eq_true (List.all_eq_true.mp hcheck w (List.mem_range.mpr hw))
    simpa only [componentTable_correct 28 edges w hw hbound,
      componentTable_correct 28 edges 0 (by decide) hbound] using htest
  exact (componentLabels_iff edges u v).mp ((h u hu).trans (h v hv).symm)

def middleEdges : List Edge := internalEdges .middle

def walkOK (edges : List Edge) : List Nat → Bool
  | u :: v :: rest => edges.contains (min u v, max u v) && walkOK edges (v :: rest)
  | _ => true

theorem walk_connected (edges : List Edge) (path : List Nat) (h : walkOK edges path = true) :
    Connected edges (path.headD 0) (path.getLastD 0) := by
  induction path with
  | nil => exact .refl 0
  | cons u tail ih =>
    cases tail with
    | nil => exact .refl u
    | cons v rest =>
      have hstep := (Bool.and_eq_true _ _).mp h
      have he : (min u v, max u v) ∈ edges := List.contains_iff_mem.mp hstep.1
      have huv : Connected edges u v := by
        by_cases hle : u ≤ v
        · have he' : (u, v) ∈ edges := by simpa [Nat.min_eq_left hle, Nat.max_eq_right hle] using he
          exact .edge he'
        · have hvu : v ≤ u := by omega
          have he' : (v, u) ∈ edges := by simpa [Nat.min_eq_right hvu, Nat.max_eq_left hvu] using he
          exact .symm (.edge he')
      simpa [List.getLastD_cons] using Connected.trans huv (ih hstep.2)

/- The routes correspond to lexicographic edge order in the doubly cut block.
The certificate test uses their endpoints, so neither ordering is trusted. -/
def alternateRoutes : List (List Nat) :=
  [[0,5,8,6,1], [0,1,6,8,5], [0,5,8,3,27,12,11,16,13], [1,0,5,8,6],
   [2,7,5,8,3], [2,3,8,5,7], [3,2,7,5,8], [3,2,7,4,18,23,26,21,27],
   [4,7,5,8,6], [4,6,8,5,7], [4,6,8,3,27,21,26,23,18], [5,8,3,2,7],
   [5,0,1,6,8], [6,1,0,5,8], [9,14,16,11,10], [9,10,11,16,14],
   [9,10,11,12,27,21,20,25,22], [10,15,17,12,11], [10,11,16,13,15],
   [11,16,14,17,12], [11,10,15,13,16], [12,11,16,14,17],
   [12,11,10,9,22,24,26,21,27], [13,16,14,17,15], [13,15,17,14,16],
   [14,9,10,11,16], [14,9,10,15,17], [15,10,11,12,17],
   [18,23,26,24,19], [18,19,24,26,23], [19,18,23,26,24], [20,25,23,26,21],
   [20,21,26,23,25], [21,20,25,23,26], [21,20,25,22,9,10,11,12,27],
   [22,25,23,26,24], [22,24,26,23,25], [23,26,21,20,25], [23,18,19,24,26],
   [24,19,18,23,26]]

def routesChecked : Bool :=
  middleEdges.all fun e => alternateRoutes.any fun path =>
    decide (path.headD 0 = e.1 ∧ path.getLastD 0 = e.2) &&
    walkOK (middleEdges.erase e) path

theorem routes_checked : routesChecked = true := by decide

theorem middle_connected (u v : Nat) (hu : u < 28) (hv : v < 28) :
    Connected middleEdges u v :=
  connected_of_test middleEdges (local_edges_fit .middle) (by decide +kernel) u v hu hv

theorem middle_subset (s : Shape) : middleEdges ⊆ internalEdges s := by
  have h : middleEdges.all (fun e => (internalEdges s).contains e) = true := by
    cases s <;> decide
  intro e he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h e he)

theorem Connected.replace {a b : List Edge} {u v : Nat}
    (h : Connected a u v) (links : ∀ e ∈ a, Connected b e.1 e.2) : Connected b u v := by
  induction h with
  | refl u => exact .refl u
  | edge he => exact links _ he
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- All four block shapes are connected after deleting any one internal edge. -/
theorem no_internal_bridge (s : Shape) (e : Edge)
    (u v : Nat) (hu : u < 28) (hv : v < 28) :
    Connected ((internalEdges s).erase e) u v := by
  apply Connected.replace (middle_connected u v hu hv)
  intro f hf
  by_cases hfe : f = e
  · subst f
    have h := List.all_eq_true.mp routes_checked e hf
    obtain ⟨path, _, hpath⟩ := List.any_eq_true.mp h
    obtain ⟨hends, hwalk⟩ := (Bool.and_eq_true _ _).mp hpath
    obtain ⟨hstart, hfinish⟩ := of_decide_eq_true hends
    have conn := walk_connected (middleEdges.erase e) path hwalk
    rw [hstart, hfinish] at conn
    apply conn.mono
    intro edge hedge
    have hn : middleEdges.Nodup := by decide
    obtain ⟨hne, hmid⟩ := hn.mem_erase_iff.mp hedge
    exact (List.mem_erase_of_ne hne).mpr (middle_subset s hmid)
  · exact .edge ((List.mem_erase_of_ne hfe).mpr (middle_subset s hf))

def blocks (offset : Nat) : List Shape → List Edge
  | [] => []
  | s :: rest =>
    (internalEdges s).map (shift offset) ++
      (if rest.isEmpty then [] else [(offset + 19, offset + 29), (offset + 20, offset + 30)]) ++
      blocks (offset + 28) rest

def deleteEdge (edges : List Edge) (banned : Edge) : List Edge :=
  edges.filter (fun e => decide (e ≠ banned))

private theorem block_connection (offset : Nat) (s : Shape) (rest : List Shape)
    (banned : Edge) (u v : Nat) (hu : u < 28) (hv : v < 28) :
    Connected (deleteEdge (blocks offset (s :: rest)) banned) (u + offset) (v + offset) := by
  let localBanned : Edge := (banned.1 - offset, banned.2 - offset)
  have hc := no_internal_bridge s localBanned u v hu hv
  apply hc.map (· + offset)
  intro e he
  have hmem := List.mem_of_mem_erase he
  have hne : shift offset e ≠ banned := by
    intro h
    have htarget : e = localBanned := by
      rcases e with ⟨a, b⟩
      change (a + offset, b + offset) = banned at h
      change (a, b) = (banned.1 - offset, banned.2 - offset)
      rw [← h]
      simp
    have hn : (internalEdges s).Nodup := by cases s <;> decide
    exact (hn.mem_erase_iff.mp he).1 htarget
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hne⟩
  have hmap : shift offset e ∈ (internalEdges s).map (shift offset) :=
    List.mem_map.mpr ⟨e, hmem, rfl⟩
  simp only [blocks, List.mem_append]
  exact Or.inl (Or.inl hmap)

/-- Every vertex in any block can reach the first block, even after deleting
any chosen edge from the assembled chain. -/
theorem chain_survives_edge_deletion (shapes : List Shape) (offset : Nat)
    (banned : Edge) (i v : Nat) (hi : i < shapes.length) (hv : v < 28) :
    Connected (deleteEdge (blocks offset shapes) banned) offset (offset + 28 * i + v) := by
  induction shapes generalizing offset i v with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simpa [Nat.add_comm] using block_connection offset s rest banned 0 v (by decide) hv
    | succ i =>
      have hindex : i < rest.length := by simpa using hi
      have hnonempty : rest.isEmpty = false := by
        cases rest <;> simp_all
      have embed {u w : Nat} (h : Connected (deleteEdge (blocks (offset + 28) rest) banned) u w) :
          Connected (deleteEdge (blocks offset (s :: rest)) banned) u w := by
        apply h.mono
        intro e he
        obtain ⟨he, hd⟩ := List.mem_filter.mp he
        exact List.mem_filter.mpr ⟨by simp [blocks, he], hd⟩
      let side := if banned = (offset + 19, offset + 29) then 1 else 0
      let connector : Edge := (offset + 19 + side, offset + 29 + side)
      have hlink : connector ∈ deleteEdge (blocks offset (s :: rest)) banned := by
        apply List.mem_filter.mpr
        by_cases heq : banned = (offset + 19, offset + 29)
        · subst banned
          constructor
          · simp [blocks, hnonempty, connector, side]
          · apply decide_eq_true
            intro hh
            have hf := congrArg Prod.fst hh
            simp [connector, side] at hf
        · constructor
          · simp [blocks, hnonempty, connector, side, heq]
          · exact decide_eq_true (by simpa [connector, side, heq] using Ne.symm heq)
      have hside : side ≤ 1 := by
        unfold side
        split <;> omega
      have hfirst := block_connection offset s rest banned 0 (19 + side) (by decide) (by omega)
      have hlast := embed (ih (offset + 28) i v hindex hv)
      have hsecond := embed (ih (offset + 28) 0 (1 + side) (by omega) (by omega))
      have hlink' : Connected (deleteEdge (blocks offset (s :: rest)) banned)
          (offset + 19 + side) (offset + 29 + side) := .edge hlink
      have hfirst' : Connected (deleteEdge (blocks offset (s :: rest)) banned)
          offset (offset + 19 + side) := by
        simpa only [Nat.zero_add, show 19 + side + offset = offset + 19 + side by omega] using hfirst
      have hsecond' : Connected (deleteEdge (blocks offset (s :: rest)) banned)
          (offset + 28) (offset + 29 + side) := by
        simpa only [show offset + 28 + 28 * 0 + (1 + side) = offset + 29 + side by omega] using hsecond
      have h := Connected.trans hfirst' (Connected.trans hlink' (Connected.trans hsecond'.symm hlast))
      simpa only [show offset + 28 + 28 * i + v = offset + 28 * (i + 1) + v by omega] using h

end BlockGeometry
end SnarkOddness
