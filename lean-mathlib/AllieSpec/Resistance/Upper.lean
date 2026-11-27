import AllieSpec.Chain
import SnarkOddness.Resistance
import SnarkOddness.BlockGeometry

/-! # Upper bound for the resistance of the chain graph.

The colouring is the legacy four-colour row template, with colour `0` reserved
for deleted edges.  This file transports that finite certificate to the
Mathlib `SimpleGraph` chain. -/

namespace AllieSpec
namespace ResistanceProof

open SimpleGraph
open SnarkOddness.Resistance

/-- Every edge in the block edge list is oriented increasingly. -/
theorem hEdge_ltU {e : ℕ × ℕ} (he : e ∈ hEdges) : e.1 < e.2 := by
  have h : hEdges.all (fun e => decide (e.1 < e.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- Constructor for a vertex in block `b` with local label `l`. -/
def mkVertU (k b l : ℕ) (hb : b < k) (hl : l < 28) : Fin (28 * k) :=
  ⟨28 * b + l, by omega⟩

/-- An internal block edge is an edge of `chainGraph k`. -/
theorem internal_adjU (k : ℕ) {b u v : ℕ} (hb : b < k) (hu : u < 28) (hv : v < 28)
    (he : (u, v) ∈ hEdges)
    (hleft : (u, v) = (1, 2) → b = 0)
    (hright : (u, v) = (19, 20) → ¬ b + 1 < k) :
    (chainGraph k).Adj
      (mkVertU k b u hb hu)
      (mkVertU k b v hb hv) := by
  rw [chainGraph_adj]
  have hlt : u < v := hEdge_ltU he
  have hdivu : (28 * b + u) / 28 = b := by omega
  have hdivv : (28 * b + v) / 28 = b := by omega
  have hmodu : (28 * b + u) % 28 = u := by omega
  have hmodv : (28 * b + v) % 28 = v := by omega
  constructor
  · intro hxy
    have hvaleq := congrArg Fin.val hxy
    simp [mkVertU] at hvaleq
    omega
  · unfold chainRel
    left
    left
    change (28 * b + u) / 28 = (28 * b + v) / 28 ∧
      ((28 * b + u) % 28, (28 * b + v) % 28) ∈ hEdges ∧
      ¬(((28 * b + u) % 28, (28 * b + v) % 28) = (1, 2) ∧
        0 < (28 * b + u) / 28) ∧
      ¬(((28 * b + u) % 28, (28 * b + v) % 28) = (19, 20) ∧
        (28 * b + u) / 28 + 1 < k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdivu, hdivv]
    · simpa [hmodu, hmodv] using he
    · intro hbad
      rcases hbad with ⟨hpair, hpos⟩
      have hb0 := hleft (by simpa [hmodu, hmodv] using hpair)
      omega
    · intro hbad
      rcases hbad with ⟨hpair, hltblk⟩
      have hltblk' : b + 1 < k := by simpa [hdivu] using hltblk
      exact hright (by simpa [hmodu, hmodv] using hpair) hltblk'

theorem chainRel_ltU {k u v : ℕ} (h : chainRel k u v) : u < v := by
  rcases h with ⟨hblock, he, -, -⟩ | ⟨hnext, hport⟩
  · have hlt : (u % 28) < (v % 28) := hEdge_ltU he
    omega
  · rcases hport with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> omega

theorem chainRel_not_reverseU {k u v : ℕ} (h : chainRel k u v) : ¬ chainRel k v u := by
  intro hr
  have h₁ := chainRel_ltU h
  have h₂ := chainRel_ltU hr
  omega

/-- The deletion index type has cardinal `k+2`. -/
abbrev FragIndexU (k : ℕ) := Fin k ⊕ Fin 2

/-- The shape of block `j` in a chain of length `k`. -/
def blockShape (k j : ℕ) : Shape :=
  if k = 1 then .single
  else if j = 0 then .cap
  else if j + 1 = k then .final
  else .middle

theorem left_blockShape_true_iff {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    left (blockShape k j) = true ↔ 0 < j := by
  constructor
  · intro h
    unfold blockShape at h
    split_ifs at h with hk1 hj0 hlast
    · simp [left] at h
    · simp [left] at h
    · omega
    · omega
  · intro hpos
    unfold blockShape
    split_ifs with hk1 hj0 hlast
    · omega
    · omega
    · rfl
    · rfl

theorem right_blockShape_true_iff {k j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    right (blockShape k j) = true ↔ j + 1 < k := by
  constructor
  · intro h
    unfold blockShape at h
    split_ifs at h with hk1 hj0 hlast
    · simp [right] at h
    · omega
    · simp [right] at h
    · omega
  · intro hnext
    unfold blockShape
    split_ifs with hk1 hj0 hlast
    · omega
    · rfl
    · omega
    · rfl

theorem leftPort_mem_internalEdges (s : Shape) :
    (1, 2) ∈ internalEdges s ↔ left s = false := by
  cases s <;> decide +kernel

theorem rightPort_mem_internalEdges (s : Shape) :
    (19, 20) ∈ internalEdges s ↔ right s = false := by
  cases s <;> decide +kernel

/-- Membership of a concrete internal edge in the internal edge list of its block shape.
The port hypotheses are exactly the two negative port conditions in `chainRel`. -/
theorem mem_internalEdges_block {k j : ℕ} (hk : 1 ≤ k) (hj : j < k)
    {e : ℕ × ℕ} (he : e ∈ hEdges)
    (hleft : e = (1, 2) → ¬ 0 < j)
    (hright : e = (19, 20) → ¬ j + 1 < k) :
    e ∈ internalEdges (blockShape k j) := by
  have hall : hEdges.all
      (fun x => decide (x ∈ internalEdges .middle ∨ x = (1, 2) ∨ x = (19, 20))) = true := by
    decide +kernel
  have hc : e ∈ internalEdges .middle ∨ e = (1, 2) ∨ e = (19, 20) :=
    of_decide_eq_true (List.all_eq_true.mp hall e he)
  rcases hc with hm | hp | hp
  · exact SnarkOddness.BlockGeometry.middle_subset _ hm
  · subst e
    have hfalse : left (blockShape k j) = false := by
      cases hl : left (blockShape k j)
      · rfl
      · have hpos : 0 < j := (left_blockShape_true_iff hk hj).mp hl
        exact False.elim (hleft rfl hpos)
    exact (leftPort_mem_internalEdges _).mpr hfalse
  · subst e
    have hfalse : right (blockShape k j) = false := by
      cases hr : right (blockShape k j)
      · rfl
      · have hnext : j + 1 < k := (right_blockShape_true_iff hk hj).mp hr
        exact False.elim (hright rfl hnext)
    exact (rightPort_mem_internalEdges _).mpr hfalse

theorem mem_localEdges_of_internal {s : Shape} {e : ℕ × ℕ}
    (he : e ∈ internalEdges s) : e ∈ localEdges s := by
  simp [localEdges, he]

theorem right_stub_mem_localEdges {s : Shape} (hr : right s = true) {e : ℕ × ℕ}
    (he : e = (19, 102) ∨ e = (20, 103)) : e ∈ localEdges s := by
  rcases he with rfl | rfl <;> simp [localEdges, rightStubs, hr]

theorem left_stub_mem_localEdges {s : Shape} (hl : left s = true) {e : ℕ × ℕ}
    (he : e = (1, 100) ∨ e = (2, 101)) : e ∈ localEdges s := by
  rcases he with rfl | rfl <;> simp [localEdges, leftStubs, hl]

/-- The row colouring of block `j`, with the rotation count used by the legacy chain templates. -/
def rowColor (k j : ℕ) : Coloring :=
  fun e => turn^[j - 1] (template (blockShape k j) e)

theorem proper_turn_iterate (es : List (ℕ × ℕ)) (c : Coloring) (n : ℕ) :
    proper es (fun e => turn^[n] (c e)) = proper es c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      exact (ih (fun e => turn (c e))).trans (proper_turn es c)

theorem rowColor_proper {k j : ℕ} :
    proper (localEdges (blockShape k j)) (rowColor k j) = true := by
  change proper (localEdges (blockShape k j))
    (fun e => turn^[j - 1] (template (blockShape k j) e)) = true
  rw [proper_turn_iterate]
  exact template_proper _

theorem turn_iter_eq_zero_iff (n : ℕ) (x : Color) :
    turn^[n] x = 0 ↔ x = 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, turn_eq_zero]

/-- Zero edges of each shape, in local block coordinates. -/
def zeroEdgesShape : Shape → List (ℕ × ℕ)
  | .single => [(0, 1), (11, 16), (19, 20)]
  | .cap => [(0, 1), (11, 16)]
  | .middle => [(14, 17)]
  | .final => [(9, 10), (20, 25)]

/-- The one zero edge charged to every block. -/
def primaryZero : Shape → ℕ × ℕ
  | .single => (0, 1)
  | .cap => (0, 1)
  | .middle => (14, 17)
  | .final => (9, 10)

theorem primaryZero_fst_lt (s : Shape) : (primaryZero s).1 < 28 := by
  cases s <;> decide +kernel

theorem primaryZero_snd_lt (s : Shape) : (primaryZero s).2 < 28 := by
  cases s <;> decide +kernel

theorem primaryZero_mem_hEdges (s : Shape) : primaryZero s ∈ hEdges := by
  cases s <;> decide +kernel

theorem zeroEdgesShape_bounds (s : Shape) {e : ℕ × ℕ}
    (he : e ∈ zeroEdgesShape s) : e.1 < 28 ∧ e.2 < 28 := by
  have hall : (zeroEdgesShape s).all (fun x => decide (x.1 < 28 ∧ x.2 < 28)) = true := by
    cases s <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

/-- Finite template audit: away from `zeroEdgesShape`, every local edge has nonzero colour. -/
theorem template_ne_zero_of_not_zeroEdge (s : Shape) {e : ℕ × ℕ}
    (he : e ∈ localEdges s) (hz : e ∉ zeroEdgesShape s) :
    template s e ≠ 0 := by
  have hall : (localEdges s).all
      (fun x => decide (template s x ≠ 0 ∨ x ∈ zeroEdgesShape s)) = true := by
    cases s <;> decide +kernel
  have hc : template s e ≠ 0 ∨ e ∈ zeroEdgesShape s :=
    of_decide_eq_true (List.all_eq_true.mp hall e he)
  rcases hc with hn | hzmem
  · exact hn
  · exact False.elim (hz hzmem)

theorem rowColor_ne_zero_of_not_zeroEdge {k j : ℕ} {e : ℕ × ℕ}
    (he : e ∈ localEdges (blockShape k j)) (hz : e ∉ zeroEdgesShape (blockShape k j)) :
    rowColor k j e ≠ 0 := by
  change turn^[j - 1] (template (blockShape k j) e) ≠ 0
  intro hzero
  exact template_ne_zero_of_not_zeroEdge _ he hz
    ((turn_iter_eq_zero_iff _ _).mp hzero)

/-- Incoming template colours for shapes with a left port. -/
theorem incoming_template_of_left (s : Shape) (hl : left s = true) :
    incoming (template s) = (3, 2) := by
  cases s
  · simp [left] at hl
  · simp [left] at hl
  · exact middle_incoming
  · exact final_incoming

/-- Outgoing template colours for shapes with a right port. -/
theorem outgoing_template_of_right (s : Shape) (hr : right s = true) :
    outgoing (template s) = (if s = .cap then (3, 2) else (2, 1)) := by
  cases s
  · simp [right] at hr
  · simp [cap_outgoing]
  · simp [middle_outgoing]
  · simp [right] at hr

/-- Iterating one more time is iterating once after the predecessor count. -/
theorem turn_iterate_pred (x : Color) {j : ℕ} (hj : 0 < j) :
    turn^[j] x = turn^[j - 1] (turn x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp [Function.iterate_succ_apply]

/-- Compatibility of the two representations of a join edge. -/
theorem port_agree {k j : ℕ} (hk : 1 ≤ k) (hj : j + 1 < k) :
    rowColor k j (19, 102) = rowColor k (j + 1) (1, 100) ∧
    rowColor k j (20, 103) = rowColor k (j + 1) (2, 101) := by
  have hjlt : j < k := by omega
  have hj1lt : j + 1 < k := hj
  have hk1 : k ≠ 1 := by omega
  have hlj1 : left (blockShape k (j + 1)) = true :=
    (left_blockShape_true_iff hk hj1lt).mpr (by omega)
  have hin := incoming_template_of_left _ hlj1
  have hi1 : template (blockShape k (j + 1)) (1, 100) = 3 := by
    simpa [incoming] using congrArg Prod.fst hin
  have hi2 : template (blockShape k (j + 1)) (2, 101) = 2 := by
    simpa [incoming] using congrArg Prod.snd hin
  by_cases hj0 : j = 0
  · subst j
    have hcap : blockShape k 0 = .cap := by simp [blockShape, hk1]
    have ho1 : template (blockShape k 0) (19, 102) = 3 := by
      rw [hcap]
      simpa [outgoing] using congrArg Prod.fst cap_outgoing
    have ho2 : template (blockShape k 0) (20, 103) = 2 := by
      rw [hcap]
      simpa [outgoing] using congrArg Prod.snd cap_outgoing
    simp [rowColor, ho1, ho2, hi1, hi2]
  · have hjpos : 0 < j := by omega
    have hjn : j + 1 ≠ k := by omega
    have hmiddle : blockShape k j = .middle := by simp [blockShape, hk1, hj0, hjn]
    have ho1 : template (blockShape k j) (19, 102) = 2 := by
      rw [hmiddle]
      simpa [outgoing] using congrArg Prod.fst middle_outgoing
    have ho2 : template (blockShape k j) (20, 103) = 1 := by
      rw [hmiddle]
      simpa [outgoing] using congrArg Prod.snd middle_outgoing
    have hsucc : j + 1 - 1 = j := by omega
    constructor
    · have hleft : rowColor k j (19, 102) = turn^[j - 1] 2 := by
        change turn^[j - 1] (template (blockShape k j) (19, 102)) = turn^[j - 1] 2
        rw [ho1]
      have hright : rowColor k (j + 1) (1, 100) = turn^[j] 3 := by
        change turn^[j + 1 - 1] (template (blockShape k (j + 1)) (1, 100)) = turn^[j] 3
        rw [hsucc, hi1]
      rw [hleft, hright, turn_iterate_pred 3 hjpos]
      have ht : turn 3 = 2 := by decide +kernel
      rw [ht]
    · have hleft : rowColor k j (20, 103) = turn^[j - 1] 1 := by
        change turn^[j - 1] (template (blockShape k j) (20, 103)) = turn^[j - 1] 1
        rw [ho2]
      have hright : rowColor k (j + 1) (2, 101) = turn^[j] 2 := by
        change turn^[j + 1 - 1] (template (blockShape k (j + 1)) (2, 101)) = turn^[j] 2
        rw [hsucc, hi2]
      rw [hleft, hright, turn_iterate_pred 2 hjpos]
      have ht : turn 2 = 1 := by decide +kernel
      rw [ht]

/-- Directed colour of an oriented canonical chain edge, as a four-colour template colour. -/
def canonicalColor (k x y : ℕ) : Color :=
  if x / 28 = y / 28 then
    rowColor k (x / 28) (x % 28, y % 28)
  else
    rowColor k (x / 28) (x % 28, if x % 28 = 19 then 102 else 103)

/-- Symmetric four-colouring of unordered pairs. Off-chain pairs get the junk colour `0`. -/
def pairColor (k : ℕ) (u v : Fin (28 * k)) : Color :=
  if chainRel k u.val v.val then canonicalColor k u.val v.val
  else if chainRel k v.val u.val then canonicalColor k v.val u.val
  else 0

theorem pairColor_symm (k : ℕ) (u v : Fin (28 * k)) :
    pairColor k u v = pairColor k v u := by
  unfold pairColor
  by_cases huv : chainRel k u.val v.val
  · have hvu : ¬ chainRel k v.val u.val := chainRel_not_reverseU huv
    simp [huv, hvu]
  · by_cases hvu : chainRel k v.val u.val
    · simp [huv, hvu]
    · simp [huv, hvu]

/-- The symmetric four-colouring on `Sym2`. -/
def edgeColor4 (k : ℕ) : Sym2 (Fin (28 * k)) → Color :=
  Sym2.lift ⟨pairColor k, pairColor_symm k⟩

theorem edgeColor4_mk (k : ℕ) (u v : Fin (28 * k)) :
    edgeColor4 k s(u, v) = pairColor k u v := rfl

/-- Forget the zero/deletion colour.  On nonzero template colours this is injective. -/
def colorDown (x : Color) : Fin 3 := ⟨x.val - 1, by omega⟩

theorem colorDown_injective_nonzero {x y : Color} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : colorDown x = colorDown y) : x = y := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp [colorDown] at hv
  have hxv : x.val ≠ 0 := by
    intro hz
    apply hx
    exact Fin.ext hz
  have hyv : y.val ≠ 0 := by
    intro hz
    apply hy
    exact Fin.ext hz
  have hxl := x.isLt
  have hyl := y.isLt
  omega

/-- The three-colouring used for the deleted graph. -/
def edgeColor3 (k : ℕ) : Sym2 (Fin (28 * k)) → Fin 3 :=
  fun e => colorDown (edgeColor4 k e)

/-- A representation of an incident edge in the local coordinates of the block of its
first endpoint.  Internal edges are increasingly ordered; join edges become the
appropriate left or right stub. -/
def reprEdgeAtVal (xv yv : ℕ) : ℕ × ℕ :=
  if xv / 28 = yv / 28 then
    if xv % 28 ≤ yv % 28 then (xv % 28, yv % 28) else (yv % 28, xv % 28)
  else if xv / 28 + 1 = yv / 28 then
    (xv % 28, if xv % 28 = 19 then 102 else 103)
  else
    (xv % 28, if xv % 28 = 1 then 100 else 101)

def reprEdgeAt (x y : Fin (28 * k)) : ℕ × ℕ := reprEdgeAtVal x.val y.val

theorem reprEdgeAt_has_endpoint (x y : Fin (28 * k)) :
    (reprEdgeAt x y).1 = x.val % 28 ∨ (reprEdgeAt x y).2 = x.val % 28 := by
  unfold reprEdgeAt reprEdgeAtVal
  by_cases hsame : x.val / 28 = y.val / 28
  · by_cases hle : x.val % 28 ≤ y.val % 28
    · simp [hsame, hle]
    · simp [hsame, hle]
  · by_cases hnext : x.val / 28 + 1 = y.val / 28
    · simp [hsame, hnext]
    · simp [hsame, hnext]

/-- Every vertex is the canonical vertex of its own block/local decomposition. -/
theorem vertex_eq_mkVertU {k : ℕ} (hk : 1 ≤ k) (x : Fin (28 * k)) :
    x = mkVertU k (x.val / 28) (x.val % 28)
      (by have hx := x.isLt; omega)
      (Nat.mod_lt _ (by decide : 0 < 28)) := by
  apply Fin.ext
  simp [mkVertU]
  omega

/-- Local representation membership: every incident edge is represented by an edge
(or stub) of the local row in the block of the chosen endpoint. -/
theorem reprEdgeAt_mem_localEdges (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y) :
    reprEdgeAt x y ∈ localEdges (blockShape k (x.val / 28)) := by
  have hb : x.val / 28 < k := by have hx := x.isLt; omega
  have h := (chainGraph_adj k x y).mp hadj
  rcases h with ⟨-, hor⟩
  rcases hor with hf | hr
  · unfold chainRel at hf
    rcases hf with hint | hjoin
    · rcases hint with ⟨hsame, he, hnl, hnr⟩
      have hlt : x.val % 28 < y.val % 28 := hEdge_ltU he
      have hle : x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (x.val % 28, y.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hle]
      rw [hrepr]
      apply mem_localEdges_of_internal
      exact mem_internalEdges_block hk hb he
        (by intro hp hpos; exact hnl ⟨hp, hpos⟩)
        (by intro hp hnext; exact hnr ⟨hp, hnext⟩)
    · rcases hjoin with ⟨hnext, hport⟩
      have hbnext : x.val / 28 + 1 < k := by
        have hy := y.isLt
        omega
      have hrshape : right (blockShape k (x.val / 28)) = true :=
        (right_blockShape_true_iff hk hb).mpr hbnext
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnext' : x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
      · have hrepr : reprEdgeAt x y = (19, 102) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx19]
        rw [hrepr]
        exact right_stub_mem_localEdges hrshape (Or.inl rfl)
      · have hrepr : reprEdgeAt x y = (20, 103) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx20]
        rw [hrepr]
        exact right_stub_mem_localEdges hrshape (Or.inr rfl)
  · unfold chainRel at hr
    rcases hr with hint | hjoin
    · rcases hint with ⟨hsameyx, he, hnl, hnr⟩
      have hsame : x.val / 28 = y.val / 28 := hsameyx.symm
      have hlt : y.val % 28 < x.val % 28 := hEdge_ltU he
      have hnle : ¬ x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (y.val % 28, x.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hnle]
      rw [hrepr]
      apply mem_localEdges_of_internal
      exact mem_internalEdges_block hk hb he
        (by
          intro hp hpos
          have hpos' : 0 < y.val / 28 := by omega
          exact hnl ⟨hp, hpos'⟩)
        (by
          intro hp hnextx
          have hnexty : y.val / 28 + 1 < k := by omega
          exact hnr ⟨hp, hnexty⟩)
    · rcases hjoin with ⟨hnextyx, hport⟩
      have hleftpos : 0 < x.val / 28 := by omega
      have hlshape : left (blockShape k (x.val / 28)) = true :=
        (left_blockShape_true_iff hk hb).mpr hleftpos
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnnext : ¬ x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
      · have hrepr : reprEdgeAt x y = (1, 100) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx1]
        rw [hrepr]
        exact left_stub_mem_localEdges hlshape (Or.inl rfl)
      · have hrepr : reprEdgeAt x y = (2, 101) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx2]
        rw [hrepr]
        exact left_stub_mem_localEdges hlshape (Or.inr rfl)

/-- The four-colouring agrees with the row colour of the local representation. -/
theorem edgeColor4_eq_repr (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y) :
    edgeColor4 k s(x, y) = rowColor k (x.val / 28) (reprEdgeAt x y) := by
  have h := (chainGraph_adj k x y).mp hadj
  rcases h with ⟨-, hor⟩
  rcases hor with hf | hr
  · have hcr : chainRel k x.val y.val := hf
    have hcrnot : ¬ chainRel k y.val x.val := chainRel_not_reverseU hcr
    unfold chainRel at hf
    rcases hf with hint | hjoin
    · rcases hint with ⟨hsame, he, -, -⟩
      have hlt : x.val % 28 < y.val % 28 := hEdge_ltU he
      have hle : x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (x.val % 28, y.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hle]
      calc
        edgeColor4 k s(x, y) = pairColor k x y := rfl
        _ = canonicalColor k x.val y.val := by simp [pairColor, hcr, hcrnot]
        _ = rowColor k (x.val / 28) (x.val % 28, y.val % 28) := by
          simp [canonicalColor, hsame]
        _ = rowColor k (x.val / 28) (reprEdgeAt x y) := by rw [hrepr]
    · calc
        edgeColor4 k s(x, y) = pairColor k x y := rfl
        _ = canonicalColor k x.val y.val := by simp [pairColor, hcr, hcrnot]
        _ = rowColor k (x.val / 28)
              (x.val % 28, if x.val % 28 = 19 then 102 else 103) := by
          rcases hjoin with ⟨hnext, -⟩
          have hns : ¬ x.val / 28 = y.val / 28 := by omega
          simp [canonicalColor, hns]
        _ = rowColor k (x.val / 28) (reprEdgeAt x y) := by
          rcases hjoin with ⟨hnext, -⟩
          have hns : ¬ x.val / 28 = y.val / 28 := by omega
          have hnext' : x.val / 28 + 1 = y.val / 28 := by omega
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext']
  · have hcr : chainRel k y.val x.val := hr
    have hcrnot : ¬ chainRel k x.val y.val := chainRel_not_reverseU hcr
    unfold chainRel at hr
    rcases hr with hint | hjoin
    · rcases hint with ⟨hsameyx, he, -, -⟩
      have hsame : x.val / 28 = y.val / 28 := hsameyx.symm
      have hlt : y.val % 28 < x.val % 28 := hEdge_ltU he
      have hnle : ¬ x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (y.val % 28, x.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hnle]
      calc
        edgeColor4 k s(x, y) = pairColor k x y := rfl
        _ = canonicalColor k y.val x.val := by simp [pairColor, hcrnot, hcr]
        _ = rowColor k (y.val / 28) (y.val % 28, x.val % 28) := by
          simp [canonicalColor, hsameyx]
        _ = rowColor k (x.val / 28) (reprEdgeAt x y) := by
          rw [← hsameyx, hrepr]
    · rcases hjoin with ⟨hnextyx, hport⟩
      have hj : y.val / 28 + 1 < k := by
        have hx := x.isLt
        omega
      have hagree := port_agree hk hj
      rcases hport with ⟨hy19, hx1⟩ | ⟨hy20, hx2⟩
      · have hrepr : reprEdgeAt x y = (1, 100) := by
          have hns : ¬ x.val / 28 = y.val / 28 := by omega
          have hnnext : ¬ x.val / 28 + 1 = y.val / 28 := by omega
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx1]
        calc
          edgeColor4 k s(x, y) = pairColor k x y := rfl
          _ = canonicalColor k y.val x.val := by simp [pairColor, hcrnot, hcr]
          _ = rowColor k (y.val / 28) (19, 102) := by
            have hnsyx : ¬ y.val / 28 = x.val / 28 := by omega
            simp [canonicalColor, hnsyx, hy19]
          _ = rowColor k (y.val / 28 + 1) (1, 100) := hagree.1
          _ = rowColor k (x.val / 28) (reprEdgeAt x y) := by
            have hxb : x.val / 28 = y.val / 28 + 1 := hnextyx
            rw [hxb, hrepr]
      · have hrepr : reprEdgeAt x y = (2, 101) := by
          have hns : ¬ x.val / 28 = y.val / 28 := by omega
          have hnnext : ¬ x.val / 28 + 1 = y.val / 28 := by omega
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx2]
        calc
          edgeColor4 k s(x, y) = pairColor k x y := rfl
          _ = canonicalColor k y.val x.val := by simp [pairColor, hcrnot, hcr]
          _ = rowColor k (y.val / 28) (20, 103) := by
            have hnsyx : ¬ y.val / 28 = x.val / 28 := by omega
            simp [canonicalColor, hnsyx, hy20]
          _ = rowColor k (y.val / 28 + 1) (2, 101) := hagree.2
          _ = rowColor k (x.val / 28) (reprEdgeAt x y) := by
            have hxb : x.val / 28 = y.val / 28 + 1 := hnextyx
            rw [hxb, hrepr]

/-- The full local representation specification. -/
theorem repr_spec (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y) :
    reprEdgeAt x y ∈ localEdges (blockShape k (x.val / 28)) ∧
    edgeColor4 k s(x, y) = rowColor k (x.val / 28) (reprEdgeAt x y) ∧
    ((reprEdgeAt x y).1 = x.val % 28 ∨ (reprEdgeAt x y).2 = x.val % 28) :=
  ⟨reprEdgeAt_mem_localEdges k hk hadj,
    edgeColor4_eq_repr k hk hadj,
    reprEdgeAt_has_endpoint x y⟩

/-- Constructor for a block-local unordered edge. -/
def mkEdgePair (k b u v : ℕ) (hb : b < k) (hu : u < 28) (hv : v < 28) :
    Sym2 (Fin (28 * k)) :=
  s(mkVertU k b u hb hu, mkVertU k b v hb hv)

theorem primaryZero_ne_leftPort (s : Shape) : primaryZero s ≠ (1, 2) := by
  cases s <;> decide +kernel

theorem primaryZero_ne_rightPort (s : Shape) : primaryZero s ≠ (19, 20) := by
  cases s <;> decide +kernel

/-- One explicit edge for each middle/primary deletion and two extra end-block deletions.
Its index type has cardinal `k+2`.  Duplicates would only help the upper cardinal bound;
the lower bound rules them out a posteriori. -/
def deletionMap (k : ℕ) (hk : 1 ≤ k) : FragIndexU k → Sym2 (Fin (28 * k))
  | .inl j =>
      mkEdgePair k j.val (primaryZero (blockShape k j.val)).1
        (primaryZero (blockShape k j.val)).2 j.isLt
        (primaryZero_fst_lt _) (primaryZero_snd_lt _)
  | .inr t =>
      if t.val = 0 then
        mkEdgePair k 0 11 16 (by omega) (by decide +kernel) (by decide +kernel)
      else if k = 1 then
        mkEdgePair k 0 19 20 (by omega) (by decide +kernel) (by decide +kernel)
      else
        mkEdgePair k (k - 1) 20 25 (Nat.sub_lt (by omega : 0 < k) (by decide : 0 < 1))
          (by decide +kernel) (by decide +kernel)

/-- Every explicitly listed deletion edge is present in the chain. -/
theorem deletionMap_mem_edgeSet (k : ℕ) (hk : 1 ≤ k) (i : FragIndexU k) :
    deletionMap k hk i ∈ (chainGraph k).edgeSet := by
  cases i with
  | inl j =>
      let e := primaryZero (blockShape k j.val)
      have he : e ∈ hEdges := primaryZero_mem_hEdges _
      have hneL : e ≠ (1, 2) := primaryZero_ne_leftPort _
      have hneR : e ≠ (19, 20) := primaryZero_ne_rightPort _
      have hb : j.val < k := j.isLt
      have hu : e.1 < 28 := primaryZero_fst_lt _
      have hv : e.2 < 28 := primaryZero_snd_lt _
      have hadj := internal_adjU k hb hu hv he
        (by intro hp; exact False.elim (hneL hp))
        (by intro hp; exact False.elim (hneR hp))
      simpa [deletionMap, e, mkEdgePair] using ((SimpleGraph.mem_edgeSet _).mpr hadj)
  | inr t =>
      by_cases ht : t.val = 0
      · have hadj := internal_adjU k (by omega : 0 < k) (by decide +kernel : 11 < 28)
          (by decide +kernel : 16 < 28) (by decide +kernel : (11, 16) ∈ hEdges)
          (by intro hp; have h1 := congrArg Prod.fst hp; simp at h1)
          (by intro hp; have h1 := congrArg Prod.fst hp; simp at h1)
        simpa [deletionMap, ht, mkEdgePair] using ((SimpleGraph.mem_edgeSet _).mpr hadj)
      · by_cases hk1 : k = 1
        · subst k
          have hadj := internal_adjU 1 (by decide : 0 < 1) (by decide +kernel : 19 < 28)
            (by decide +kernel : 20 < 28) (by decide +kernel : (19, 20) ∈ hEdges)
            (by intro hp; have h1 := congrArg Prod.fst hp; simp at h1)
            (by intro hp hlt; omega)
          simpa [deletionMap, ht, mkEdgePair] using ((SimpleGraph.mem_edgeSet _).mpr hadj)
        · have hadj := internal_adjU k
            (Nat.sub_lt (by omega : 0 < k) (by decide : 0 < 1))
            (by decide +kernel : 20 < 28) (by decide +kernel : 25 < 28)
            (by decide +kernel : (20, 25) ∈ hEdges)
            (by intro hp; have h1 := congrArg Prod.fst hp; simp at h1)
            (by intro hp; have h1 := congrArg Prod.fst hp; simp at h1)
          simpa [deletionMap, ht, hk1, mkEdgePair] using ((SimpleGraph.mem_edgeSet _).mpr hadj)

/-- The explicit deletion set. -/
def deletionSet (k : ℕ) (hk : 1 ≤ k) : Set (Sym2 (Fin (28 * k))) :=
  Set.range (deletionMap k hk)

theorem deletionSet_subset_edgeSet (k : ℕ) (hk : 1 ≤ k) :
    deletionSet k hk ⊆ (chainGraph k).edgeSet := by
  intro z hz
  rcases hz with ⟨i, rfl⟩
  exact deletionMap_mem_edgeSet k hk i

theorem deletionSet_ncard_le (k : ℕ) (hk : 1 ≤ k) :
    (deletionSet k hk).ncard ≤ k + 2 := by
  classical
  have h : ((deletionMap k hk) '' (Set.univ : Set (FragIndexU k))).ncard ≤
      (Set.univ : Set (FragIndexU k)).ncard :=
    Set.ncard_image_le (s := (Set.univ : Set (FragIndexU k))) (f := deletionMap k hk)
  have hrw : deletionSet k hk = (deletionMap k hk) '' (Set.univ : Set (FragIndexU k)) := by
    ext z
    simp [deletionSet]
  rw [hrw]
  refine h.trans ?_
  simp [FragIndexU]

theorem vertex_eq_mkVertU_of_val {k b l : ℕ} (hb : b < k) (hl : l < 28)
    {x : Fin (28 * k)} (hval : x.val = 28 * b + l) :
    x = mkVertU k b l hb hl := by
  apply Fin.ext
  simpa [mkVertU] using hval

/-- Case analysis of the finitely many exceptional zero edges. -/
theorem zeroEdge_cases (s : Shape) {e : ℕ × ℕ} (hz : e ∈ zeroEdgesShape s) :
    e = primaryZero s ∨
    (e = (11, 16) ∧ (s = .single ∨ s = .cap)) ∨
    (e = (19, 20) ∧ s = .single) ∨
    (e = (20, 25) ∧ s = .final) := by
  cases s <;> simp [zeroEdgesShape, primaryZero] at hz ⊢ <;> exact hz

theorem block_eq_zero_of_single {k j : ℕ} (hj : j < k)
    (hs : blockShape k j = .single) : j = 0 := by
  by_cases hk1 : k = 1
  · omega
  · by_cases hj0 : j = 0
    · simp [blockShape, hk1, hj0] at hs
    · by_cases hlast : j + 1 = k
      · simp [blockShape, hk1, hj0, hlast] at hs
      · simp [blockShape, hk1, hj0, hlast] at hs

theorem block_eq_zero_of_cap {k j : ℕ} (hj : j < k)
    (hs : blockShape k j = .cap) : j = 0 := by
  by_cases hk1 : k = 1
  · simp [blockShape, hk1] at hs
  · by_cases hj0 : j = 0
    · exact hj0
    · by_cases hlast : j + 1 = k
      · simp [blockShape, hk1, hj0, hlast] at hs
      · simp [blockShape, hk1, hj0, hlast] at hs

theorem block_eq_last_of_final {k j : ℕ} (hj : j < k)
    (hs : blockShape k j = .final) : j = k - 1 := by
  by_cases hk1 : k = 1
  · simp [blockShape, hk1] at hs
  · by_cases hj0 : j = 0
    · simp [blockShape, hk1, hj0] at hs
    · by_cases hlast : j + 1 = k
      · omega
      · simp [blockShape, hk1, hj0, hlast] at hs

/-- Reconstruct the other endpoint from the viewpoint-local representation. -/
def otherEndAtVal (xv : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.2 < 28 then
    28 * (xv / 28) + (if e.1 = xv % 28 then e.2 else e.1)
  else if e.2 = 100 ∨ e.2 = 101 then
    28 * ((xv / 28) - 1) + (if e.2 = 100 then 19 else 20)
  else
    28 * ((xv / 28) + 1) + (if e.2 = 102 then 1 else 2)

theorem reprEdgeAt_other_end (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y) :
    y.val = otherEndAtVal x.val (reprEdgeAt x y) := by
  have h := (chainGraph_adj k x y).mp hadj
  rcases h with ⟨-, hor⟩
  rcases hor with hf | hr
  · unfold chainRel at hf
    rcases hf with hint | hjoin
    · rcases hint with ⟨hsame, he, -, -⟩
      have hlt : x.val % 28 < y.val % 28 := hEdge_ltU he
      have hle : x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (x.val % 28, y.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hle]
      have hyb : y.val / 28 = x.val / 28 := hsame.symm
      have hybound : y.val % 28 < 28 := Nat.mod_lt _ (by decide)
      simp [otherEndAtVal, hrepr, hybound]
      omega
    · rcases hjoin with ⟨hnext, hport⟩
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnext' : x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨hx19, hy1⟩ | ⟨hx20, hy2⟩
      · have hrepr : reprEdgeAt x y = (19, 102) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx19]
        simp [otherEndAtVal, hrepr]
        omega
      · have hrepr : reprEdgeAt x y = (20, 103) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx20]
        simp [otherEndAtVal, hrepr]
        omega
  · unfold chainRel at hr
    rcases hr with hint | hjoin
    · rcases hint with ⟨hsameyx, he, -, -⟩
      have hsame : x.val / 28 = y.val / 28 := hsameyx.symm
      have hlt : y.val % 28 < x.val % 28 := hEdge_ltU he
      have hnle : ¬ x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (y.val % 28, x.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hnle]
      have hxbound : x.val % 28 < 28 := Nat.mod_lt _ (by decide)
      have hyxne : ¬ y.val % 28 = x.val % 28 := by omega
      simp [otherEndAtVal, hrepr, hxbound, hyxne]
      omega
    · rcases hjoin with ⟨hnextyx, hport⟩
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnnext : ¬ x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨hy19, hx1⟩ | ⟨hy20, hx2⟩
      · have hrepr : reprEdgeAt x y = (1, 100) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx1]
        simp [otherEndAtVal, hrepr]
        omega
      · have hrepr : reprEdgeAt x y = (2, 101) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx2]
        simp [otherEndAtVal, hrepr]
        omega

/-- At a fixed endpoint, the local representation is faithful. -/
theorem reprEdgeAt_injective_at (k : ℕ) (hk : 1 ≤ k) {x y z : Fin (28 * k)}
    (hy : (chainGraph k).Adj x y) (hz : (chainGraph k).Adj x z)
    (hrepr : reprEdgeAt x y = reprEdgeAt x z) : y = z := by
  apply Fin.ext
  calc
    y.val = otherEndAtVal x.val (reprEdgeAt x y) := reprEdgeAt_other_end k hk hy
    _ = otherEndAtVal x.val (reprEdgeAt x z) := by rw [hrepr]
    _ = z.val := (reprEdgeAt_other_end k hk hz).symm

/-- If a represented local edge is exceptional, its concrete edge is one of the
explicitly listed deletion edges.  This proof is split into the forward internal
case; other orientations are handled by swapping the symmetric pair. -/
theorem zeroException_index (k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : j < k)
    {e : ℕ × ℕ} (hz : e ∈ zeroEdgesShape (blockShape k j)) :
    (∃ i : FragIndexU k, deletionMap k hk i =
      mkEdgePair k j e.1 e.2 hj
        (by
          have hb := zeroEdgesShape_bounds (blockShape k j) hz
          exact hb.1)
        (by
          have hb := zeroEdgesShape_bounds (blockShape k j) hz
          exact hb.2)) := by
  have hcases := zeroEdge_cases _ hz
  rcases hcases with hp | ⟨he116, hs10⟩ | ⟨he1920, hs1⟩ | ⟨he2025, hsfin⟩
  · refine ⟨.inl ⟨j, hj⟩, ?_⟩
    subst e
    rfl
  · subst e
    have hj0 : j = 0 := by
      rcases hs10 with hs | hs
      · exact block_eq_zero_of_single hj hs
      · exact block_eq_zero_of_cap hj hs
    subst j
    refine ⟨.inr ⟨0, by decide +kernel⟩, rfl⟩
  · subst e
    have hj0 : j = 0 := block_eq_zero_of_single hj hs1
    subst j
    have hk1 : k = 1 := by
      by_cases hk1' : k = 1
      · exact hk1'
      · by_cases hj0' : (0 : ℕ) = 0
        · simp [blockShape, hk1'] at hs1
        · omega
    refine ⟨.inr ⟨1, by decide +kernel⟩, ?_⟩
    simp [deletionMap, hk1]
  · subst e
    have hjlast : j = k - 1 := block_eq_last_of_final hj hsfin
    subst j
    have hkne1 : k ≠ 1 := by
      intro hk1
      subst k
      simp [blockShape] at hsfin
    refine ⟨.inr ⟨1, by decide +kernel⟩, ?_⟩
    simp [deletionMap, hkne1]

theorem edge_eq_mkEdge_of_vals_forward {k b u v : ℕ} (hb : b < k) (hu : u < 28) (hv : v < 28)
    {x y : Fin (28 * k)}
    (hxval : x.val = 28 * b + u) (hyval : y.val = 28 * b + v) :
    s(x, y) = mkEdgePair k b u v hb hu hv := by
  rw [vertex_eq_mkVertU_of_val hb hu hxval, vertex_eq_mkVertU_of_val hb hv hyval]
  rfl

theorem edge_eq_mkEdge_of_vals_reverse {k b u v : ℕ} (hb : b < k) (hu : u < 28) (hv : v < 28)
    {x y : Fin (28 * k)}
    (hxval : x.val = 28 * b + v) (hyval : y.val = 28 * b + u) :
    s(x, y) = mkEdgePair k b u v hb hu hv := by
  rw [vertex_eq_mkVertU_of_val hb hv hxval, vertex_eq_mkVertU_of_val hb hu hyval]
  exact Sym2.eq_swap

/-- Exceptional represented edges are deleted concrete edges. -/
theorem repr_zero_mem_deletionSet (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y)
    (hz : reprEdgeAt x y ∈ zeroEdgesShape (blockShape k (x.val / 28))) :
    s(x, y) ∈ deletionSet k hk := by
  have hb : x.val / 28 < k := by have hx := x.isLt; omega
  have h := (chainGraph_adj k x y).mp hadj
  rcases h with ⟨-, hor⟩
  rcases hor with hf | hr
  · unfold chainRel at hf
    rcases hf with hint | hjoin
    · rcases hint with ⟨hsame, he, -, -⟩
      have hlt : x.val % 28 < y.val % 28 := hEdge_ltU he
      have hle : x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (x.val % 28, y.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hle]
      rw [hrepr] at hz
      obtain ⟨i, hi⟩ := zeroException_index k hk hb hz
      refine ⟨i, ?_⟩
      have hxval : x.val = 28 * (x.val / 28) + x.val % 28 := by omega
      have hyval : y.val = 28 * (x.val / 28) + y.val % 28 := by omega
      have heq := edge_eq_mkEdge_of_vals_forward hb
        (zeroEdgesShape_bounds _ hz).1 (zeroEdgesShape_bounds _ hz).2 hxval hyval
      exact hi.trans heq.symm
    · rcases hjoin with ⟨hnext, hport⟩
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnext' : x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨hx19, -⟩ | ⟨hx20, -⟩
      · have hrepr : reprEdgeAt x y = (19, 102) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx19]
        rw [hrepr] at hz
        have hbnd := zeroEdgesShape_bounds _ hz
        omega
      · have hrepr : reprEdgeAt x y = (20, 103) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnext', hx20]
        rw [hrepr] at hz
        have hbnd := zeroEdgesShape_bounds _ hz
        omega
  · unfold chainRel at hr
    rcases hr with hint | hjoin
    · rcases hint with ⟨hsameyx, he, -, -⟩
      have hsame : x.val / 28 = y.val / 28 := hsameyx.symm
      have hlt : y.val % 28 < x.val % 28 := hEdge_ltU he
      have hnle : ¬ x.val % 28 ≤ y.val % 28 := by omega
      have hrepr : reprEdgeAt x y = (y.val % 28, x.val % 28) := by
        simp [reprEdgeAt, reprEdgeAtVal, hsame, hnle]
      rw [hrepr] at hz
      obtain ⟨i, hi⟩ := zeroException_index k hk hb hz
      refine ⟨i, ?_⟩
      have hxval : x.val = 28 * (x.val / 28) + x.val % 28 := by omega
      have hyval : y.val = 28 * (x.val / 28) + y.val % 28 := by omega
      have heq := edge_eq_mkEdge_of_vals_reverse hb
        (zeroEdgesShape_bounds _ hz).1 (zeroEdgesShape_bounds _ hz).2 hxval hyval
      exact hi.trans heq.symm
    · rcases hjoin with ⟨hnextyx, hport⟩
      have hns : ¬ x.val / 28 = y.val / 28 := by omega
      have hnnext : ¬ x.val / 28 + 1 = y.val / 28 := by omega
      rcases hport with ⟨-, hx1⟩ | ⟨-, hx2⟩
      · have hrepr : reprEdgeAt x y = (1, 100) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx1]
        rw [hrepr] at hz
        have hbnd := zeroEdgesShape_bounds _ hz
        omega
      · have hrepr : reprEdgeAt x y = (2, 101) := by
          simp [reprEdgeAt, reprEdgeAtVal, hns, hnnext, hx2]
        rw [hrepr] at hz
        have hbnd := zeroEdgesShape_bounds _ hz
        omega

/-- Edges outside the explicit deletion set have nonzero template colour. -/
theorem edgeColor4_ne_zero_of_not_deleted (k : ℕ) (hk : 1 ≤ k) {x y : Fin (28 * k)}
    (hadj : (chainGraph k).Adj x y) (hnot : s(x, y) ∉ deletionSet k hk) :
    edgeColor4 k s(x, y) ≠ 0 := by
  obtain ⟨hmem, hcol, -⟩ := repr_spec k hk hadj
  rw [hcol]
  intro hzero
  have hzmem : reprEdgeAt x y ∈ zeroEdgesShape (blockShape k (x.val / 28)) := by
    by_contra hznot
    exact rowColor_ne_zero_of_not_zeroEdge hmem hznot hzero
  exact hnot (repr_zero_mem_deletionSet k hk hadj hzmem)

/-- Properness of the explicit three-colouring after deletion. -/
theorem edgeColor3_proper (k : ℕ) (hk : 1 ≤ k) :
    ∀ u v w, ((chainGraph k).deleteEdges (deletionSet k hk)).Adj u v →
      ((chainGraph k).deleteEdges (deletionSet k hk)).Adj u w → v ≠ w →
      edgeColor3 k s(u, v) ≠ edgeColor3 k s(u, w) := by
  intro u v w huv huw hvw
  have huvG : (chainGraph k).Adj u v := (SimpleGraph.deleteEdges_adj.mp huv).1
  have huwG : (chainGraph k).Adj u w := (SimpleGraph.deleteEdges_adj.mp huw).1
  have huvD : s(u, v) ∉ deletionSet k hk := (SimpleGraph.deleteEdges_adj.mp huv).2
  have huwD : s(u, w) ∉ deletionSet k hk := (SimpleGraph.deleteEdges_adj.mp huw).2
  obtain ⟨hmemv, hcolv, hendv⟩ := repr_spec k hk huvG
  obtain ⟨hmemw, hcolw, hendw⟩ := repr_spec k hk huwG
  have hproper := rowColor_proper (k := k) (j := u.val / 28)
  have hgood := goodPair_of_proper hproper hmemv hmemw
  have htouchprop :
      (reprEdgeAt u v).1 = (reprEdgeAt u w).1 ∨
      (reprEdgeAt u v).1 = (reprEdgeAt u w).2 ∨
      (reprEdgeAt u v).2 = (reprEdgeAt u w).1 ∨
      (reprEdgeAt u v).2 = (reprEdgeAt u w).2 := by
    rcases hendv with hv1 | hv2
    · rcases hendw with hw1 | hw2
      · left
        rw [hv1, hw1]
      · right
        left
        rw [hv1, hw2]
    · rcases hendw with hw1 | hw2
      · right
        right
        left
        rw [hv2, hw1]
      · right
        right
        right
        rw [hv2, hw2]
  have htouch : touches (reprEdgeAt u v) (reprEdgeAt u w) = true := by
    exact decide_eq_true (by simpa [touches] using htouchprop)
  rw [goodPair, htouch] at hgood
  simp at hgood
  have hreprne : reprEdgeAt u v ≠ reprEdgeAt u w := by
    intro heq
    exact hvw (reprEdgeAt_injective_at k hk huvG huwG heq)
  have hnzv4 := edgeColor4_ne_zero_of_not_deleted k hk huvG huvD
  have hnzw4 := edgeColor4_ne_zero_of_not_deleted k hk huwG huwD
  have hnzv : rowColor k (u.val / 28) (reprEdgeAt u v) ≠ 0 := by
    rw [← hcolv]
    exact hnzv4
  have hnzw : rowColor k (u.val / 28) (reprEdgeAt u w) ≠ 0 := by
    rw [← hcolw]
    exact hnzw4
  have hrowne : rowColor k (u.val / 28) (reprEdgeAt u v) ≠
      rowColor k (u.val / 28) (reprEdgeAt u w) := by
    rcases hgood with heq | hzv | hzw | hne
    · exact False.elim (hreprne heq)
    · exact False.elim (hnzv hzv)
    · exact False.elim (hnzw hzw)
    · exact hne
  have h4ne : edgeColor4 k s(u, v) ≠ edgeColor4 k s(u, w) := by
    intro heq
    apply hrowne
    rw [← hcolv, ← hcolw]
    exact heq
  intro h3eq
  apply h4ne
  apply colorDown_injective_nonzero hnzv4 hnzw4
  simpa [edgeColor3] using h3eq

/-- The upper-bound certificate before combining it with the fragment lower bound. -/
theorem chain_resistance_certificate (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : Set (Sym2 (Fin (28 * k))), D ⊆ (chainGraph k).edgeSet ∧
      D.ncard ≤ k + 2 ∧ EdgeColourable3 ((chainGraph k).deleteEdges D) := by
  let D := deletionSet k hk
  exact ⟨D, deletionSet_subset_edgeSet k hk, deletionSet_ncard_le k hk,
    ⟨edgeColor3 k, edgeColor3_proper k hk⟩⟩

end ResistanceProof
end AllieSpec
