import SnarkOddness.AffineEnumeration

/-
Boolean row-elimination certificates.

A certificate for a pivot position `p` is a list of constraint-row indices whose
xor agrees with the singleton vector at `p` on every non-free position.  The
checker is finite and kernel-evaluable; this file proves that a successful
check has the intended linear-algebra meaning.
-/

namespace SnarkOddness

def rowCombinationCheck (rows : List Nat) (indices : List Nat)
    (freePositions : List Nat) (p width : Nat) : Bool :=
  let comb := xorRowsAt rows indices
  (indices.all fun j => decide (j < rows.length)) &&
  (List.range width).all fun i =>
    if freePositions.contains i then true
    else decide (comb.testBit i = (1 <<< p).testBit i)

theorem rowCombinationCheck_sound (rows indices freePositions : List Nat)
    (p width : Nat)
    (h : rowCombinationCheck rows indices freePositions p width = true) :
    (∀ i ∈ indices, i < rows.length) ∧
      ∀ i, i < width → i ∉ freePositions →
        (xorRowsAt rows indices).testBit i = (1 <<< p).testBit i := by
  unfold rowCombinationCheck at h
  have hboth := (Bool.and_eq_true _ _).mp h
  constructor
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hboth.1 j hj)
  · intro i hi hfree
    have hi_range : i ∈ List.range width := List.mem_range.mpr hi
    have hc := List.all_eq_true.mp hboth.2 i hi_range
    have hnotcontains : freePositions.contains i = false := by
      simpa using hfree
    rw [hnotcontains] at hc
    exact of_decide_eq_true hc

/-- One pivot/row-index-list certificate. -/
abbrev ElimCert := Nat × List Nat

def eliminationCheck (rows freePositions : List Nat) (width : Nat)
    (certs : List ElimCert) : Bool :=
  (certs.all fun cert =>
    rowCombinationCheck rows cert.2 freePositions cert.1 width) &&
  ((List.range width).all fun i =>
    freePositions.contains i ||
    certs.any fun cert => decide (cert.1 = i))

/-- Soundness of a complete row-elimination certificate.  A homogeneous vector
zero on all free positions is zero on every position below `width`. -/
theorem eliminationCheck_sound (rows freePositions : List Nat) (width : Nat)
    (certs : List ElimCert)
    (hcheck : eliminationCheck rows freePositions width certs = true)
    (z : Nat)
    (hrows : ∀ row ∈ rows, parityBits z row width = false)
    (hfree : ∀ p ∈ freePositions, z.testBit p = false) :
    ∀ i, i < width → z.testBit i = false := by
  intro i hi
  unfold eliminationCheck at hcheck
  have hboth := (Bool.and_eq_true _ _).mp hcheck
  have hi_range : i ∈ List.range width := List.mem_range.mpr hi
  have hcoverbool := List.all_eq_true.mp hboth.2 i hi_range
  by_cases hmem : i ∈ freePositions
  · exact hfree i hmem
  · have hcontains : freePositions.contains i = false := by
      simpa using hmem
    rw [hcontains] at hcoverbool
    rcases List.any_eq_true.mp hcoverbool with ⟨cert, hcert, hp⟩
    have hp_eq : cert.1 = i := of_decide_eq_true hp
    have hvalidcert := List.all_eq_true.mp hboth.1 cert hcert
    rcases rowCombinationCheck_sound rows cert.2 freePositions cert.1 width hvalidcert with ⟨hvalid, hagree⟩
    subst i
    exact bit_eq_zero_of_row_combination z (xorRowsAt rows cert.2) rows cert.2 freePositions cert.1 width
      (by
        -- Pivot positions in a complete certificate are below the checked width.
        -- The coverage check only ranges over `width`, so this bound follows
        -- because `cert.1` was the covered position.
        omega)
      rfl hvalid hrows hagree hfree

end SnarkOddness
