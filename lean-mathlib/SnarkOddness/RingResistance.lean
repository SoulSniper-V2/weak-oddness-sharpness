import SnarkOddness.Resistance

/-
Explicit rings of vertex-disjoint punctured Petersen graphs.

The colour convention is the partial-colouring convention already used in
`Resistance.lean`: colours `1,2,3` are real colours and colour `0` marks an
edge deleted before colouring.  Thus a positive zero count in a copy is exactly
an unavoidable internal deleted edge.
-/

namespace SnarkOddness
namespace RingResistance

open Resistance GraphCore

def normEdge (u v : Nat) : Edge := (min u v, max u v)

/-- Flattened vertices: copy `i` uses vertices `9*i`, ..., `9*i+8`.
Its three terminal vertices are local `0,3,4`, as in `Resistance.fragment`. -/
def ringCopyEdges : Nat → List Edge
  | 0 => []
  | n + 1 => ringCopyEdges n ++ fragmentAt (9 * n)

def ringJoinEdges (b : Nat) : List Edge :=
  ((List.range b).map fun i => normEdge (9 * i + 3) (9 * ((i + 1) % b))) ++
  ((List.range (b / 2)).map fun i => normEdge (9 * i + 4) (9 * (i + b / 2) + 4))

def ringEdges (b : Nat) : List Edge :=
  ringCopyEdges b ++ ringJoinEdges b

def copyInRing (b i : Nat) : Bool :=
  (fragmentAt (9 * i)).all fun e => (ringEdges b).contains e

theorem copyInRing_subset {b i : Nat} (h : copyInRing b i = true) :
    ∀ e ∈ fragmentAt (9 * i), e ∈ ringEdges b := by
  intro e he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h e he)

theorem copy_in_ring2 (i : Nat) (hi : i < 2) : copyInRing 2 i = true := by
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;> decide +kernel

theorem copy_in_ring4 (i : Nat) (hi : i < 4) : copyInRing 4 i = true := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel

theorem copy_in_ring6 (i : Nat) (hi : i < 6) : copyInRing 6 i = true := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Any proper partial colouring induces a zero-marked (deleted) edge inside
copy `i` of an explicit ring.  This is the copywise resistance lower bound. -/
theorem zero_in_copy_of_proper_subset (es : List Edge) (c : Coloring) (i : Nat)
    (hp : proper es c = true)
    (hs : ∀ e ∈ fragmentAt (9 * i), e ∈ es) :
    ∃ e ∈ fragmentAt (9 * i), c e = 0 := by
  have hpos : 1 ≤ zeros (fragmentAt (9 * i)) c := fragment_cost c (9 * i) hp hs
  rcases (List.countP_pos_iff.mp hpos) with ⟨e, he, hz⟩
  exact ⟨e, he, of_decide_eq_true hz⟩

theorem zero_in_ring2_copy (i : Nat) (hi : i < 2) (c : Coloring)
    (hp : proper (ringEdges 2) c = true) :
    ∃ e ∈ fragmentAt (9 * i), c e = 0 :=
  zero_in_copy_of_proper_subset (ringEdges 2) c i hp
    (copyInRing_subset (copy_in_ring2 i hi))

theorem zero_in_ring4_copy (i : Nat) (hi : i < 4) (c : Coloring)
    (hp : proper (ringEdges 4) c = true) :
    ∃ e ∈ fragmentAt (9 * i), c e = 0 :=
  zero_in_copy_of_proper_subset (ringEdges 4) c i hp
    (copyInRing_subset (copy_in_ring4 i hi))

theorem zero_in_ring6_copy (i : Nat) (hi : i < 6) (c : Coloring)
    (hp : proper (ringEdges 6) c = true) :
    ∃ e ∈ fragmentAt (9 * i), c e = 0 :=
  zero_in_copy_of_proper_subset (ringEdges 6) c i hp
    (copyInRing_subset (copy_in_ring6 i hi))

/-- Counting the disjoint copies gives the explicit resistance lower bounds. -/
theorem ring2_resistance_lower (c : Coloring) (hp : proper (ringEdges 2) c = true) :
    2 ≤ zeros (ringEdges 2) c := by
  have h₀ := fragment_cost c 0 hp (copyInRing_subset (copy_in_ring2 0 (by omega)))
  have h₁ := fragment_cost c 9 hp (copyInRing_subset (copy_in_ring2 1 (by omega)))
  have hcount : zeros (ringEdges 2) c =
      zeros (fragmentAt 0) c + zeros (fragmentAt 9) c +
        zeros (ringJoinEdges 2) c := by
    simp [zeros, ringEdges, ringCopyEdges, ringJoinEdges, List.countP_append]
    omega
  omega

theorem ring4_resistance_lower (c : Coloring) (hp : proper (ringEdges 4) c = true) :
    4 ≤ zeros (ringEdges 4) c := by
  have h₀ := fragment_cost c 0 hp (copyInRing_subset (copy_in_ring4 0 (by omega)))
  have h₁ := fragment_cost c 9 hp (copyInRing_subset (copy_in_ring4 1 (by omega)))
  have h₂ := fragment_cost c 18 hp (copyInRing_subset (copy_in_ring4 2 (by omega)))
  have h₃ := fragment_cost c 27 hp (copyInRing_subset (copy_in_ring4 3 (by omega)))
  have hcount : zeros (ringEdges 4) c =
      zeros (fragmentAt 0) c + zeros (fragmentAt 9) c +
        zeros (fragmentAt 18) c + zeros (fragmentAt 27) c +
        zeros (ringJoinEdges 4) c := by
    simp [zeros, ringEdges, ringCopyEdges, ringJoinEdges, List.countP_append]
    omega
  omega

theorem ring6_resistance_lower (c : Coloring) (hp : proper (ringEdges 6) c = true) :
    6 ≤ zeros (ringEdges 6) c := by
  have h₀ := fragment_cost c 0 hp (copyInRing_subset (copy_in_ring6 0 (by omega)))
  have h₁ := fragment_cost c 9 hp (copyInRing_subset (copy_in_ring6 1 (by omega)))
  have h₂ := fragment_cost c 18 hp (copyInRing_subset (copy_in_ring6 2 (by omega)))
  have h₃ := fragment_cost c 27 hp (copyInRing_subset (copy_in_ring6 3 (by omega)))
  have h₄ := fragment_cost c 36 hp (copyInRing_subset (copy_in_ring6 4 (by omega)))
  have h₅ := fragment_cost c 45 hp (copyInRing_subset (copy_in_ring6 5 (by omega)))
  have hcount : zeros (ringEdges 6) c =
      zeros (fragmentAt 0) c + zeros (fragmentAt 9) c +
        zeros (fragmentAt 18) c + zeros (fragmentAt 27) c +
        zeros (fragmentAt 36) c + zeros (fragmentAt 45) c +
        zeros (ringJoinEdges 6) c := by
    simp [zeros, ringEdges, ringCopyEdges, ringJoinEdges, List.countP_append]
    omega
  omega

theorem fragmentAt_zero : fragmentAt 0 = fragment := by
  decide +kernel

/-- The punctured Petersen graph itself has no proper three-edge-colouring with
no deleted edges.  Equivalently, every proper partial colouring of its explicit
edge list has a zero-coloured edge. -/
theorem punctured_petersen_uncolourable (c : Coloring)
    (hp : proper fragment c = true) :
    ∃ e ∈ fragment, c e = 0 := by
  have hs : ∀ e ∈ fragmentAt 0, e ∈ fragment := by
    rw [fragmentAt_zero]
    exact fun e he => he
  have hpos : 1 ≤ zeros fragment c := by
    have h := fragment_cost c 0 hp hs
    rwa [fragmentAt_zero] at h
  rcases (List.countP_pos_iff.mp hpos) with ⟨e, he, hz⟩
  exact ⟨e, he, of_decide_eq_true hz⟩


/-- Finite structural checks of the explicit ring edge lists. -/
def edgeDegree (edges : List Edge) (v : Nat) : Nat :=
  edges.countP fun e => decide (e.1 = v ∨ e.2 = v)

def cubicCheck (vertexCount : Nat) (edges : List Edge) : Bool :=
  (List.range vertexCount).all fun v => decide (edgeDegree edges v = 3)

theorem ring2_edges_count : (ringEdges 2).length = 27 := rfl
theorem ring4_edges_count : (ringEdges 4).length = 54 := rfl
theorem ring6_edges_count : (ringEdges 6).length = 81 := rfl

theorem ring2_nodup : (ringEdges 2).Nodup := by decide +kernel
theorem ring4_nodup : (ringEdges 4).Nodup := by decide +kernel
theorem ring6_nodup : (ringEdges 6).Nodup := by decide +kernel

theorem ring2_cubic : cubicCheck 18 (ringEdges 2) = true := by decide +kernel
theorem ring4_cubic : cubicCheck 36 (ringEdges 4) = true := by decide +kernel
theorem ring6_cubic : cubicCheck 54 (ringEdges 6) = true := by decide +kernel

/-- Vertex-disjointness of the explicit copies, stated at the vertex-set level. -/
theorem ring_copy_vertices_disjoint {i j u v : Nat}
    (hu : u < 9) (hv : v < 9) (hij : i ≠ j) :
    9 * i + u ≠ 9 * j + v := by
  intro h
  have hmod : (9 * i + u) % 9 = (9 * j + v) % 9 := congrArg (· % 9) h
  have hiu : (9 * i + u) % 9 = u := by omega
  have hjv : (9 * j + v) % 9 = v := by omega
  have huv : u = v := by omega
  subst v
  have : 9 * i = 9 * j := by omega
  have : i = j := by omega
  exact hij this

end RingResistance
end SnarkOddness
