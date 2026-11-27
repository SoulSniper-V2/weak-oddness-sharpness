import AllieSpec.EvenFactor.ChainCut
import AllieSpec.EvenFactor.FragmentBlock

/-! # Per-block restoration data for the chain even-factor proof. -/

namespace AllieSpec
namespace EvenFactor

open SnarkOddness Connectivity GraphCore FragmentOddness

/-- Pull back an edge predicate on the shifted copy of a block. -/
def chainBlockSelect (edges : List Edge) (j : Nat) : Edge → Bool :=
  fun e => decide ((28 * j + e.1, 28 * j + e.2) ∈ edges)

/-- Whether the join immediately to the left of block `j` is active. -/
def chainLeftActive (edges : List Edge) (j : Nat) : Bool :=
  decide (0 < j ∧ joinEdge19 (j - 1) ∈ edges)

/-- Whether the join immediately to the right of block `j` is active. -/
def chainRightActive (k : Nat) (edges : List Edge) (j : Nat) : Bool :=
  decide (j + 1 < k ∧ joinEdge19 j ∈ edges)

/-- Port edges added virtually to the unrestored block.  At most one edge is added on
each side. -/
def addedPortEdges (k : Nat) (edges : List Edge) (j : Nat) : List Edge :=
  (if chainLeftActive edges j then [(1, 2)] else []) ++
    (if chainRightActive k edges j then [(19, 20)] else [])

/-- The unrestored selected edges of block `j`, in local labels. -/
def unrestoredBlockEdges (edges : List Edge) (j : Nat) : List Edge :=
  hEdges.filter (chainBlockSelect edges j)

/-- Selection for the virtually restored block: original selected block edges, plus the
missing port edge on each active side. -/
def restoredBlockSelect (k : Nat) (edges : List Edge) (j : Nat) : Edge → Bool :=
  fun e => chainBlockSelect edges j e ||
    (decide (e = (1, 2)) && chainLeftActive edges j) ||
    (decide (e = (19, 20)) && chainRightActive k edges j)

theorem addedPortEdges_length (k : Nat) (edges : List Edge) (j : Nat) :
    (addedPortEdges k edges j).length =
      boolBit (chainLeftActive edges j) + boolBit (chainRightActive k edges j) := by
  unfold addedPortEdges boolBit
  cases chainLeftActive edges j <;> cases chainRightActive k edges j <;> simp

theorem addedPortEdges_mem (k : Nat) (edges : List Edge) (j : Nat) {e : Edge}
    (he : e ∈ addedPortEdges k edges j) :
    (e = (1, 2) ∧ chainLeftActive edges j = true) ∨
      (e = (19, 20) ∧ chainRightActive k edges j = true) := by
  unfold addedPortEdges at he
  by_cases hl : chainLeftActive edges j = true
  · by_cases hr : chainRightActive k edges j = true
    · simp [hl, hr] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨rfl, hl⟩
      · exact Or.inr ⟨rfl, hr⟩
    · have hrfalse : chainRightActive k edges j = false := by
        cases hcr : chainRightActive k edges j <;> simp [hcr] at hr ⊢
      simp [hl, hrfalse] at he
      subst e
      exact Or.inl ⟨rfl, hl⟩
  · have hlfalse : chainLeftActive edges j = false := by
      cases hcl : chainLeftActive edges j <;> simp [hcl] at hl ⊢
    by_cases hr : chainRightActive k edges j = true
    · simp [hlfalse, hr] at he
      subst e
      exact Or.inr ⟨rfl, hr⟩
    · have hrfalse : chainRightActive k edges j = false := by
        cases hcr : chainRightActive k edges j <;> simp [hcr] at hr ⊢
      simp [hlfalse, hrfalse] at he

/-- The virtually restored block filter and the append presentation used by the stable
restoration lemma have the same undirected edge set. -/
theorem restoredBlock_edgeSet_eq (k : Nat) (edges : List Edge) (j : Nat) :
    ∀ e, e ∈ unrestoredBlockEdges edges j ++ addedPortEdges k edges j ↔
      e ∈ hEdges.filter (restoredBlockSelect k edges j) := by
  intro e
  constructor
  · intro he
    rw [List.mem_append] at he
    rcases he with heold | headd
    · obtain ⟨hhe, hsel⟩ := List.mem_filter.mp heold
      apply List.mem_filter.mpr
      exact ⟨hhe, by simp [restoredBlockSelect, hsel]⟩
    · rcases addedPortEdges_mem k edges j headd with ⟨rfl, hl⟩ | ⟨rfl, hr⟩
      · apply List.mem_filter.mpr
        constructor
        · decide
        · simp [restoredBlockSelect, hl]
      · apply List.mem_filter.mpr
        constructor
        · decide
        · simp [restoredBlockSelect, hr]
  · intro he
    obtain ⟨hhe, hsel⟩ := List.mem_filter.mp he
    rw [List.mem_append]
    by_cases hbase : chainBlockSelect edges j e = true
    · exact Or.inl (List.mem_filter.mpr ⟨hhe, hbase⟩)
    · have hfalse : chainBlockSelect edges j e = false := by
        cases hcb : chainBlockSelect edges j e <;> simp [hcb] at hbase ⊢
      have hs := hsel
      simp [restoredBlockSelect, hfalse] at hs
      rcases hs with ⟨heq, hact⟩ | ⟨heq, hact⟩
      · have heq' : e = (1, 2) := heq
        subst e
        right
        unfold addedPortEdges
        have hact' : chainLeftActive edges j = true := hact
        simp [hact']
      · have heq' : e = (19, 20) := heq
        subst e
        right
        unfold addedPortEdges
        have hact' : chainRightActive k edges j = true := hact
        by_cases hl : chainLeftActive edges j = true
        · simp [hl, hact']
        · have hlfalse : chainLeftActive edges j = false := by
            cases hcl : chainLeftActive edges j <;> simp [hcl] at hl ⊢
          simp [hlfalse, hact']

theorem unrestoredBlockEdges_fit28 (edges : List Edge) (j : Nat) :
    ∀ e ∈ unrestoredBlockEdges edges j, e.1 < 28 ∧ e.2 < 28 := by
  intro e he
  exact hEdges_fit28 e (List.mem_filter.mp he).1

theorem restoredBlockEdges_fit28 (k : Nat) (edges : List Edge) (j : Nat) :
    ∀ e ∈ hEdges.filter (restoredBlockSelect k edges j), e.1 < 28 ∧ e.2 < 28 := by
  intro e he
  exact hEdges_fit28 e (List.mem_filter.mp he).1


/-- The fragment block bound transported through virtual restoration.  Assuming the
restored block is even, at least `4 - (#restored ports)` stable odd components are
already present in the unrestored block; they are pairwise disconnected and avoid both
endpoints of every restored port edge. -/
theorem stable_representatives_unrestored_block (k : Nat) (edges : List Edge) (j : Nat)
    (heven : ∀ v, v < 28 → FragmentOddness.degree
      (hEdges.filter (restoredBlockSelect k edges j)) v % 2 = 0) :
    let old := unrestoredBlockEdges edges j
    let added := addedPortEdges k edges j
    let reps := stableRestoredRoots 28 old added
    4 ≤ reps.length + added.length ∧
    reps.Pairwise (fun u v => ¬ Connected old u v) ∧
    ∀ r ∈ reps, r < 28 ∧ oddComponent old (List.range 28) r ∧
      (∀ e ∈ added, ¬ Connected old r e.1 ∧ ¬ Connected old r e.2) := by
  let old := unrestoredBlockEdges edges j
  let added := addedPortEdges k edges j
  let new := old ++ added
  have hset : ∀ e, e ∈ new ↔ e ∈ hEdges.filter (restoredBlockSelect k edges j) := by
    intro e
    exact restoredBlock_edgeSet_eq k edges j e
  have hfitnew : ∀ e ∈ new, e.1 < 28 ∧ e.2 < 28 := by
    intro e he
    have hf := hset e
    exact restoredBlockEdges_fit28 k edges j e (hf.mp he)
  have hlen : (oddRoots 28 new).length =
      (oddRoots 28 (hEdges.filter (restoredBlockSelect k edges j))).length := by
    exact oddRoots_length_of_edgeSet_eq 28 new
      (hEdges.filter (restoredBlockSelect k edges j)) hfitnew
      (restoredBlockEdges_fit28 k edges j) hset
  have hfourfilter := hEdges_even_oddRoots_four (restoredBlockSelect k edges j) heven
  have hfour : 4 ≤ (oddRoots 28 new).length := by
    rw [hlen]
    exact hfourfilter
  have hspec := stableRestoredRoots_spec 28 old added
  obtain ⟨hcount, hpw, hprops⟩ := hspec
  exact ⟨le_trans hfour hcount, hpw, hprops⟩


end EvenFactor
end AllieSpec
