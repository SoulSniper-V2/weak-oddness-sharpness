import SnarkOddness.SemanticCost

/-! # Constructing bitmask assignments from finite Boolean selections. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness

/-- The bitmask whose bits below `width` are exactly `select`. -/
def assignmentBits (select : Nat → Bool) : Nat → Assignment
  | 0 => initialAssignment
  | width + 1 =>
      if select width then setAssignmentBit (assignmentBits select width) width
      else assignmentBits select width

theorem assignmentBits_zero_from (select : Nat → Bool) (width i : Nat)
    (hi : width ≤ i) : getAssignment (assignmentBits select width) i = false := by
  induction width generalizing i with
  | zero =>
      exact zeroFrom_initial 0 i hi
  | succ width ih =>
      by_cases hii : i = width
      · subst i
        omega
      · have hne : i ≠ width := hii
        cases hs : select width
        · rw [assignmentBits]
          simp [hs]
          exact ih i (by omega)
        · rw [assignmentBits]
          simp [hs, getAssignment_setBit_ne _ width i hne]
          exact ih i (by omega)

theorem assignmentBits_correct (select : Nat → Bool) (width i : Nat)
    (hi : i < width) : getAssignment (assignmentBits select width) i = select i := by
  induction width generalizing i with
  | zero => omega
  | succ width ih =>
      by_cases hii : i = width
      · subst i
        cases hs : select width
        · rw [assignmentBits]
          simp [hs]
          exact assignmentBits_zero_from select width width (Nat.le_refl width)
        · rw [assignmentBits]
          simp [hs, getAssignment_setBit_same]
      · have hlt : i < width := by omega
        have hne : i ≠ width := hii
        cases hs : select width
        · rw [assignmentBits]
          simp [hs]
          exact ih i hlt
        · rw [assignmentBits]
          simp [hs, getAssignment_setBit_ne _ width i hne]
          exact ih i hlt

/-- Every finite edge selection is represented by a bitmask assignment. -/
theorem selectedEdges_assignmentBits (g : BlockGraph) (select : Edge → Bool) :
    selectedEdges g (assignmentBits (fun i => select (g.edgeAt i)) g.edgeCount) =
      ((List.range g.edgeCount).map g.edgeAt).filter select := by
  unfold selectedEdges
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro i hi
  exact assignmentBits_correct _ g.edgeCount i (List.mem_range.mp hi)

end EvenFactor
end AllieSpec
