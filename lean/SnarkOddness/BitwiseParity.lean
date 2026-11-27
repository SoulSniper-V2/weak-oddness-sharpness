/-
Small GF(2) toolkit for edge-bit assignments.

No matrices or external libraries are needed here: a vector is a natural-number
bitmask, addition is bitwise xor, and a linear equation is a parity of selected
bits.  The lemmas in this file are the kernel-checkable linear algebra used by
the concrete block certificates.
-/

namespace SnarkOddness

/-- Parity of the bits of `x` selected by `mask` in positions `[0,width)`. -/
def parityBits (x mask : Nat) : Nat → Bool
  | 0 => false
  | width + 1 =>
      parityBits x mask width ^^ (x.testBit width && mask.testBit width)

theorem parityBits_xor (x y mask width : Nat) :
    parityBits (x ^^^ y) mask width =
      (parityBits x mask width ^^ parityBits y mask width) := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [ih, Nat.testBit_xor x y w]
      cases px : parityBits x mask w <;>
        cases py : parityBits y mask w <;>
        cases xb : x.testBit w <;>
        cases yb : y.testBit w <;>
        cases mb : mask.testBit w <;>
        simp

theorem parityBits_symm (x mask width : Nat) :
    parityBits x mask width = parityBits mask x width := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [ih]
      cases xb : x.testBit w <;> cases mb : mask.testBit w <;> simp [xb, mb]

theorem parityBits_mask_xor (x m₁ m₂ width : Nat) :
    parityBits x (m₁ ^^^ m₂) width =
      (parityBits x m₁ width ^^ parityBits x m₂ width) := by
  rw [parityBits_symm x (m₁ ^^^ m₂) width,
    parityBits_xor m₁ m₂ x width,
    parityBits_symm m₁ x width, parityBits_symm m₂ x width]

theorem parityBits_right_zero (x width : Nat) :
    parityBits x 0 width = false := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [ih, Nat.zero_testBit]
      simp

theorem parityBits_zero (mask width : Nat) :
    parityBits 0 mask width = false := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [ih, Nat.zero_testBit]
      simp

/-- If two masks agree wherever `x` has a one bit, they have the same parity. -/
theorem parityBits_congr (x m₁ m₂ : Nat) (width : Nat)
    (h : ∀ i, i < width → x.testBit i = true → m₁.testBit i = m₂.testBit i) :
    parityBits x m₁ width = parityBits x m₂ width := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [ih (fun i hi hx => h i (Nat.lt_trans hi (Nat.lt_succ_self w)) hx)]
      by_cases hx : x.testBit w = true
      · rw [h w (Nat.lt_succ_self w) hx]
      · simp [hx]

theorem testBit_one (k : Nat) : Nat.testBit 1 k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : 1 / 2 = 0 := rfl
      rw [hdiv]
      cases k <;> simp [Nat.zero_testBit]

theorem parityBits_singleton_of_not_lt (x p width : Nat) (hp : ¬ p < width) :
    parityBits x (1 <<< p) width = false := by
  induction width with
  | zero => rfl
  | succ w ih =>
      unfold parityBits
      rw [Nat.testBit_shiftLeft, testBit_one]
      have hge : ¬ w ≥ p := by omega
      have hlt : ¬ p < w := by omega
      rw [ih hlt]
      simp [hge]

theorem parityBits_singleton_of_lt (x p width : Nat) (hp : p < width) :
    parityBits x (1 <<< p) width = x.testBit p := by
  induction width with
  | zero => omega
  | succ w ih =>
      unfold parityBits
      rw [Nat.testBit_shiftLeft, testBit_one]
      by_cases hpw : p = w
      · subst p
        rw [parityBits_singleton_of_not_lt x w w (by omega)]
        simp
      · have hlt : p < w := by omega
        rw [ih hlt]
        have hne : w - p ≠ 0 := by omega
        have hge : w ≥ p := by omega
        simp [hge, hne]

/-- Two solutions of the same inhomogeneous linear equation differ by a
homogeneous solution. -/
theorem parityBits_xor_eq_false_of_eq (x y mask width : Nat) (r : Bool)
    (hx : parityBits x mask width = r) (hy : parityBits y mask width = r) :
    parityBits (x ^^^ y) mask width = false := by
  rw [parityBits_xor, hx, hy]
  cases r <;> rfl

/-- Xor of two homogeneous solutions is homogeneous. -/
theorem parityBits_xor_eq_false (x y mask width : Nat)
    (hx : parityBits x mask width = false) (hy : parityBits y mask width = false) :
    parityBits (x ^^^ y) mask width = false := by
  rw [parityBits_xor, hx, hy]
  rfl

/-- Xor of selected rows of a table of bit masks. -/
def xorRowsAt (rows : List Nat) : List Nat → Nat
  | [] => 0
  | i :: indices => (rows.getD i 0) ^^^ xorRowsAt rows indices

theorem getD_mem_of_lt {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d ∈ xs := by
  rw [← List.getElem_eq_getD (h := hi) d]
  exact List.getElem_mem ..

/-- Any xor of homogeneous constraint rows is again homogeneous. -/
theorem parityBits_xorRowsAt_eq_false (x : Nat) (rows indices : List Nat) (width : Nat)
    (hvalid : ∀ i ∈ indices, i < rows.length)
    (hrows : ∀ row ∈ rows, parityBits x row width = false) :
    parityBits x (xorRowsAt rows indices) width = false := by
  induction indices with
  | nil =>
      unfold xorRowsAt
      exact parityBits_right_zero x width
  | cons i rest ih =>
      unfold xorRowsAt
      rw [parityBits_mask_xor]
      have hhead : parityBits x (rows.getD i 0) width = false := by
        apply hrows
        exact getD_mem_of_lt rows 0 (hvalid i (by simp))
      rw [hhead, ih (fun j hj => hvalid j (by simp [hj]))]
      rfl

/-- If a row combination agrees with the singleton mask at every non-free
position, then homogeneous vectors vanishing on the free positions also vanish
at the corresponding pivoted position. -/
theorem bit_eq_zero_of_row_combination
    (x comb : Nat) (rows indices freePositions : List Nat) (p width : Nat)
    (hp : p < width)
    (hcomb : comb = xorRowsAt rows indices)
    (hvalid : ∀ i ∈ indices, i < rows.length)
    (hrows : ∀ row ∈ rows, parityBits x row width = false)
    (hagree : ∀ i, i < width → i ∉ freePositions →
      comb.testBit i = (1 <<< p).testBit i)
    (hfree : ∀ i ∈ freePositions, x.testBit i = false) :
    x.testBit p = false := by
  have hcombpar : parityBits x comb width = false := by
    rw [hcomb]
    exact parityBits_xorRowsAt_eq_false x rows indices width hvalid hrows
  have hcongr : parityBits x comb width = parityBits x (1 <<< p) width := by
    apply parityBits_congr
    intro i hi hx
    by_cases hmem : i ∈ freePositions
    · rw [hfree i hmem] at hx
      contradiction
    · exact hagree i hi hmem
  rw [hcombpar] at hcongr
  have hs := parityBits_singleton_of_lt x p width hp
  rw [hs] at hcongr
  exact hcongr.symm

/-- Values generated from an offset by optionally xor-ing each basis vector.
The order in this inductive predicate is deliberately flexible because xor is
commutative; it is a convenient logical representation of the affine cube. -/
inductive AffineGen (offset : Nat) : List (Nat × Nat) → Nat → Prop where
  | nil : AffineGen offset [] offset
  | skip {b : Nat × Nat} {bs : List (Nat × Nat)} {y : Nat} :
      AffineGen offset bs y → AffineGen offset (b :: bs) y
  | take {b : Nat × Nat} {bs : List (Nat × Nat)} {y : Nat} :
      AffineGen offset bs y → AffineGen offset (b :: bs) (y ^^^ b.2)

/-- Every generated vector satisfies the same affine constraints, provided the
offset does and every basis vector is homogeneous. -/
theorem AffineGen.constraints
    {offset x : Nat} {basis : List (Nat × Nat)} {rows : List Nat} (width : Nat)
    (rhs : Nat → Bool)
    (h : AffineGen offset basis x)
    (hoffset : ∀ row ∈ rows, parityBits offset row width = rhs row)
    (hbasis : ∀ p ∈ basis, ∀ row ∈ rows, parityBits p.2 row width = false) :
    ∀ row ∈ rows, parityBits x row width = rhs row := by
  induction h with
  | nil => exact hoffset
  | skip hg ih =>
      exact ih (fun p hp => hbasis p (by simp [hp]))
  | take hg ih =>
      intro row hr
      rename_i b bs y
      have htail := ih (fun p hp => hbasis p (by simp [hp])) row hr
      have hb := hbasis b (by simp) row hr
      rw [parityBits_xor, htail, hb]
      cases rhs row <;> rfl

/-- Purely triangularity-driven completeness on the free coordinates.  The
first projection of each pair is its pivot/free position; the second is the
basis vector. -/
theorem affineGen_exists_agree_on_pivots
    (offset x : Nat) (basis : List (Nat × Nat))
    (hpos : (basis.map (fun p => p.1)).Nodup)
    (hown : ∀ p ∈ basis, p.2.testBit p.1 = true)
    (hother : ∀ p ∈ basis, ∀ q ∈ basis, p.1 ≠ q.1 → p.2.testBit q.1 = false) :
    ∃ y, AffineGen offset basis y ∧
      ∀ p ∈ basis, x.testBit p.1 = y.testBit p.1 := by
  induction basis with
  | nil =>
      exact ⟨offset, .nil, fun p hp => by simp at hp⟩
  | cons b bs ih =>
      obtain ⟨hbnot, hbpos⟩ := List.nodup_cons.mp hpos
      rcases ih hbpos
        (fun p hp => hown p (by simp [hp]))
        (fun p hp q hq hpq => hother p (by simp [hp]) q (by simp [hq]) hpq) with ⟨y, hy, hagree⟩
      by_cases hbit : x.testBit b.1 = y.testBit b.1
      · refine ⟨y, .skip hy, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with hpeq | htail
        · rw [hpeq]
          exact hbit
        · exact hagree p htail
      · refine ⟨y ^^^ b.2, .take hy, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with hpeq | htail
        · rw [hpeq, Nat.testBit_xor]
          have hb := hown b (by simp)
          cases xb : x.testBit b.1 <;> cases yb : y.testBit b.1 <;>
            simp [xb, yb, hb] at hbit ⊢
        · have hbne : b.1 ≠ p.1 := by
            intro heq
            apply hbnot
            have hm : p.1 ∈ bs.map (fun q => q.1) := List.mem_map.mpr ⟨p, htail, rfl⟩
            simpa [heq] using hm
          have hb0 : b.2.testBit p.1 = false :=
            hother b (by simp) p (by simp [htail]) hbne
          rw [Nat.testBit_xor, hb0]
          simp [hagree p htail]

/-- Equality of two edge assignments on all relevant edge positions. -/
def AgreeBelow (x y : Nat) (width : Nat) : Prop :=
  ∀ i, i < width → x.testBit i = y.testBit i

theorem testBit_eq_of_xor_eq_zero (x y i : Nat)
    (h : (x ^^^ y).testBit i = false) :
    x.testBit i = y.testBit i := by
  rw [Nat.testBit_xor] at h
  cases xb : x.testBit i <;> cases yb : y.testBit i <;> simp [xb, yb] at h ⊢

/-- Affine completeness of a triangular homogeneous basis, modulo a separate
elimination theorem for the remaining pivot/tree coordinates. -/
theorem affine_complete_of_elimination
    (offset x : Nat) (basis : List (Nat × Nat)) (rows freePositions : List Nat)
    (width : Nat) (rhs : Nat → Bool)
    (hxrows : ∀ row ∈ rows, parityBits x row width = rhs row)
    (hoffset : ∀ row ∈ rows, parityBits offset row width = rhs row)
    (hbasis : ∀ p ∈ basis, ∀ row ∈ rows, parityBits p.2 row width = false)
    (hpos : (basis.map (fun p => p.1)).Nodup)
    (hown : ∀ p ∈ basis, p.2.testBit p.1 = true)
    (hother : ∀ p ∈ basis, ∀ q ∈ basis, p.1 ≠ q.1 → p.2.testBit q.1 = false)
    (hfree_pivot : ∀ p ∈ freePositions, ∃ q ∈ basis, q.1 = p)
    (helim : ∀ z,
      (∀ row ∈ rows, parityBits z row width = false) →
      (∀ p ∈ freePositions, z.testBit p = false) →
      ∀ i, i < width → z.testBit i = false) :
    ∃ y, AffineGen offset basis y ∧ AgreeBelow x y width := by
  rcases affineGen_exists_agree_on_pivots offset x basis hpos hown hother with ⟨y, hy, hagree⟩
  have hyrows : ∀ row ∈ rows, parityBits y row width = rhs row :=
    AffineGen.constraints width rhs hy hoffset hbasis
  refine ⟨y, hy, ?_⟩
  intro i hi
  apply testBit_eq_of_xor_eq_zero
  apply helim (x ^^^ y)
  · intro row hr
    exact parityBits_xor_eq_false_of_eq x y row width (rhs row) (hxrows row hr) (hyrows row hr)
  · intro p hp
    rcases hfree_pivot p hp with ⟨q, hq, hqp⟩
    have hxy : x.testBit q.1 = y.testBit q.1 := hagree q hq
    rw [hqp] at hxy
    rw [Nat.testBit_xor, hxy]
    cases yb : y.testBit p <;> simp [yb]
  · exact hi

end SnarkOddness
