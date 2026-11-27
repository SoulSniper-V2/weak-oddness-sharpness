import SnarkOddness.BitwiseParity
import SnarkOddness.SemanticCost

/-
GF(2) affine parametrization of admissible block assignments.

The degree constraints of a block factor are linear over GF(2): active vertices
have odd degree and inactive vertices have even degree.  This file contains the
graph-independent soundness half of the affine enumeration method.  Concrete
triangularity and row-elimination certificates are generated separately for the
six block boundary states.
-/

namespace SnarkOddness

/-- Xor of the singleton masks at a list of positions.  Duplicates cancel, as
they should in a GF(2) incidence vector. -/
def xorSingletonMasks : List Nat → Nat
  | [] => 0
  | i :: xs => (1 <<< i) ^^^ xorSingletonMasks xs

/-- Parity of assignment bits at a list of positions. -/
def bitParityList (a : Assignment) : List Nat → Bool
  | [] => false
  | i :: xs => a.testBit i ^^ bitParityList a xs

theorem parityBits_xorSingletonMasks (a : Assignment) (xs : List Nat) (width : Nat)
    (hbound : ∀ i ∈ xs, i < width) :
    parityBits a (xorSingletonMasks xs) width = bitParityList a xs := by
  induction xs with
  | nil =>
      unfold xorSingletonMasks bitParityList
      exact parityBits_right_zero a width
  | cons x xs ih =>
      unfold xorSingletonMasks bitParityList
      rw [parityBits_mask_xor,
        parityBits_singleton_of_lt a x width (hbound x (by simp)),
        ih (fun i hi => hbound i (by simp [hi]))]

theorem decide_mod2_eq_one_succ (n : Nat) :
    decide (n % 2 = 1) = !decide ((n + 1) % 2 = 1) := by
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with h0 | h1
  · have hplus : (n + 1) % 2 = 1 := by omega
    simp [h0, hplus]
  · have hplus : (n + 1) % 2 = 0 := by omega
    simp [h1, hplus]

theorem bitParityList_eq_count_mod (a : Assignment) (xs : List Nat) :
    bitParityList a xs = decide ((xs.countP fun i => a.testBit i) % 2 = 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.countP_cons]
      unfold bitParityList
      rw [ih]
      cases h : a.testBit x
      · simp [h]
      · simp [h]
        exact decide_mod2_eq_one_succ (xs.countP fun i => a.testBit i)

/-- GF(2) incidence row of one vertex. -/
def rowParityMask (g : BlockGraph) (v : Nat) : Nat :=
  xorSingletonMasks (g.incidentIndices v)

/-- All vertex incidence rows, in vertex order. -/
def constraintRows (g : BlockGraph) : List Nat :=
  g.vertices.map (rowParityMask g)

theorem row_parity_eq_degree_mod (g : BlockGraph) (a : Assignment) (v : Nat)
    (hbound : ∀ i ∈ g.incidentIndices v, i < g.edgeCount) :
    parityBits a (rowParityMask g v) g.edgeCount =
      decide (internalDegree g a v % 2 = 1) := by
  unfold rowParityMask
  rw [parityBits_xorSingletonMasks a (g.incidentIndices v) g.edgeCount hbound,
    bitParityList_eq_count_mod]
  rfl

/-- Admissibility implies the expected inhomogeneous GF(2) constraint at every
vertex: odd at active vertices and even at inactive vertices. -/
theorem admissible_row_parity (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment) (v : Nat) (hv : v < g.vertexCount)
    (hbound : ∀ i ∈ g.incidentIndices v, i < g.edgeCount)
    (h : Admissible g active a) :
    parityBits a (rowParityMask g v) g.edgeCount = active v := by
  rw [row_parity_eq_degree_mod g a v hbound]
  have hvdeg := h v hv
  cases ha : active v
  · rw [ha] at hvdeg
    rcases hvdeg with h0 | h2
    · simp [h0]
    · simp [h2]
  · rw [ha] at hvdeg
    simp at hvdeg
    rw [hvdeg]
    rfl

/-- Boolean admissibility checker used for concrete offsets. -/
def admissibleMask (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Bool :=
  g.vertices.all fun v =>
    if active v then decide (internalDegree g a v = 1)
    else decide (internalDegree g a v = 0 ∨ internalDegree g a v = 2)

theorem admissibleMask_sound (g : BlockGraph) (active : ActiveVertices) (a : Assignment)
    (h : admissibleMask g active a = true) : Admissible g active a := by
  intro v hv
  have hmem : v ∈ g.vertices := by simp [BlockGraph.vertices, hv]
  have hvcheck := List.all_eq_true.mp h v hmem
  cases ha : active v
  · rw [ha] at hvcheck
    simpa [ha] using of_decide_eq_true hvcheck
  · rw [ha] at hvcheck
    simpa [ha] using of_decide_eq_true hvcheck

/-- Exact-cost checker over an affine cube.  The list entries are
`(pivot, vector)` pairs; only the vector is used computationally. -/
def checkAffineCost (g : BlockGraph) (active : ActiveVertices) (target : Nat)
    (a : Assignment) : List (Nat × Nat) → Bool
  | [] => decide (target ≤ selectedFactorCost g active a)
  | b :: bs =>
      checkAffineCost g active target a bs &&
      checkAffineCost g active target (a ^^^ b.2) bs

theorem xor_swap_middle (a b c : Nat) :
    a ^^^ b ^^^ c = a ^^^ c ^^^ b := by
  rw [Nat.xor_assoc, Nat.xor_comm b c, ← Nat.xor_assoc]

/-- Shifting the offset by a vector shifts every generated point by the same
vector, up to xor associativity and commutativity. -/
theorem AffineGen.xor_shift {offset b y : Nat} {basis : List (Nat × Nat)}
    (h : AffineGen offset basis y) :
    AffineGen (offset ^^^ b) basis (y ^^^ b) := by
  induction h with
  | nil => exact .nil
  | skip hg ih => exact .skip ih
  | take hg ih =>
      rename_i pair bs tail
      have htake : AffineGen ((offset ^^^ b)) bs (tail ^^^ b) := ih
      have hgen : AffineGen (offset ^^^ b) (pair :: bs) ((tail ^^^ b) ^^^ pair.2) :=
        AffineGen.take htake
      rw [xor_swap_middle tail b pair.2] at hgen
      exact hgen

/-- Soundness of the direct exact-cost affine checker. -/
theorem checkAffineCost_sound (g : BlockGraph) (active : ActiveVertices)
    (target offset y : Nat) (basis : List (Nat × Nat))
    (hcheck : checkAffineCost g active target offset basis = true)
    (hgen : AffineGen offset basis y) :
    target ≤ selectedFactorCost g active y := by
  induction basis generalizing offset y with
  | nil =>
      cases hgen
      simp [checkAffineCost] at hcheck
      exact hcheck
  | cons b bs ih =>
      unfold checkAffineCost at hcheck
      have hboth := (Bool.and_eq_true _ _).mp hcheck
      cases hgen with
      | skip hg =>
          exact ih offset y hboth.1 hg
      | take hg =>
          rename_i ytail
          have hshift : AffineGen (offset ^^^ b.2) bs (ytail ^^^ b.2) :=
            AffineGen.xor_shift hg
          exact ih (offset ^^^ b.2) (ytail ^^^ b.2) hboth.2 hshift

/-- Generic affine lower-bound theorem.  Apart from the Boolean checker, the
inputs are linear-algebra facts: the offset satisfies the same incidence row
parities, the basis is homogeneous and triangular, and row combinations
eliminate all non-pivot coordinates. -/
theorem affine_cost_lower_bound
    (g : BlockGraph) (active : ActiveVertices) (target offset : Nat)
    (basis : List (Nat × Nat))
    (hbounded : ∀ v, v < g.vertexCount →
      ∀ i ∈ g.incidentIndices v, i < g.edgeCount)
    (hoffset_admissible : Admissible g active offset)
    (hbasis : ∀ p ∈ basis, ∀ row ∈ constraintRows g,
      parityBits p.2 row g.edgeCount = false)
    (hpos : (basis.map (fun p => p.1)).Nodup)
    (hown : ∀ p ∈ basis, p.2.testBit p.1 = true)
    (hother : ∀ p ∈ basis, ∀ q ∈ basis, p.1 ≠ q.1 → p.2.testBit q.1 = false)
    (helim : ∀ z,
      (∀ row ∈ constraintRows g, parityBits z row g.edgeCount = false) →
      (∀ p ∈ basis.map (fun p => p.1), z.testBit p = false) →
      ∀ i, i < g.edgeCount → z.testBit i = false)
    (hcheck : checkAffineCost g active target offset basis = true)
    (a : Assignment) (ha : Admissible g active a) :
    target ≤ selectedFactorCost g active a := by
  let rows := constraintRows g
  let rhs : Nat → Bool := fun row => parityBits offset row g.edgeCount
  have row_vertex {row : Nat} (hr : row ∈ rows) :
      ∃ v, v < g.vertexCount ∧ row = rowParityMask g v := by
    rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
    exact ⟨v, List.mem_range.mp hv, rfl⟩
  have hxrows : ∀ row ∈ rows, parityBits a row g.edgeCount = rhs row := by
    intro row hr
    rcases row_vertex hr with ⟨v, hv, rfl⟩
    have hx := admissible_row_parity g active a v hv (hbounded v hv) ha
    have ho := admissible_row_parity g active offset v hv (hbounded v hv) hoffset_admissible
    rw [hx]
    change active v = parityBits offset (rowParityMask g v) g.edgeCount
    exact ho.symm
  have hoffset : ∀ row ∈ rows, parityBits offset row g.edgeCount = rhs row := by
    intro row hr
    rfl
  have hfree_pivot : ∀ p ∈ basis.map (fun q => q.1), ∃ q ∈ basis, q.1 = p := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  rcases affine_complete_of_elimination offset a basis rows
      (basis.map (fun q => q.1)) g.edgeCount rhs
      hxrows hoffset hbasis hpos hown hother hfree_pivot helim with ⟨y, hy, hagree⟩
  have hytarget := checkAffineCost_sound g active target offset y basis hcheck hy
  have hcost : selectedFactorCost g active a = selectedFactorCost g active y := by
    apply selectedFactorCost_extensional
    intro i hi
    exact hagree i hi
  rw [hcost]
  exact hytarget

end SnarkOddness
