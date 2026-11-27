/-
Finite constraint-propagation enumerator for block even factors.

This file is graph-independent.  It proves that every assignment satisfying the
boundary-state degree constraints survives the pruning performed by the binary
backtracking enumeration.  Consequently the enumerated value is a lower bound
on the cost of every admissible assignment.  Upper bounds are supplied separately
by explicit witnesses; this one-sided completeness property is all the
enumeration needs.
-/

namespace SnarkOddness

abbrev Edge := Nat × Nat
abbrev Assignment := Nat
abbrev ActiveVertices := Nat → Bool

structure BlockGraph where
  vertexCount : Nat
  edges : List Edge
  incidentTable : List (List Nat)

namespace BlockGraph

def edgeCount (g : BlockGraph) : Nat := g.edges.length

def edgeAt (g : BlockGraph) (i : Nat) : Edge :=
  g.edges.getD i (0, 0)

def incidentIndices (g : BlockGraph) (v : Nat) : List Nat :=
  g.incidentTable.getD v []

def vertices (g : BlockGraph) : List Nat := List.range g.vertexCount

end BlockGraph

theorem mem_getD_mem_or_default {xs : List (List Nat)} {i x : Nat}
    (h : x ∈ xs.getD i []) :
    ∃ ys, ys ∈ xs ∧ x ∈ ys := by
  induction xs generalizing i with
  | nil =>
      simp [List.getD] at h
  | cons y ys ih =>
      cases i with
      | zero =>
          refine ⟨y, by simp, ?_⟩
          simpa [List.getD] using h
      | succ i =>
          have h' : x ∈ ys.getD i [] := by
            simpa [List.getD_cons_succ] using h
          rcases ih h' with ⟨zs, hzsin, hzx⟩
          exact ⟨zs, by simp [hzsin], hzx⟩

/-- Incident edge positions of one vertex, computed directly from an edge list. -/
def scanIncidentIndices (edges : List Edge) (v : Nat) : List Nat :=
  (List.range edges.length).filter fun i =>
    let e := edges.getD i (0, 0)
    decide (e.1 = v ∨ e.2 = v)

/-- A cached incidence table, computed once when a concrete graph value is built. -/
def computeIncidentTable (vertexCount : Nat) (edges : List Edge) : List (List Nat) :=
  (List.range vertexCount).map fun v => scanIncidentIndices edges v

/-- Construct a block graph with its cached incidence table. -/
def mkBlockGraph (vertexCount : Nat) (edges : List Edge) : BlockGraph :=
  { vertexCount := vertexCount, edges := edges, incidentTable := computeIncidentTable vertexCount edges }

theorem mkBlockGraph_incidentBounded (vertexCount : Nat) (edges : List Edge) (v i : Nat)
    (hi : i ∈ (mkBlockGraph vertexCount edges).incidentIndices v) :
    i < (mkBlockGraph vertexCount edges).edgeCount := by
  change i ∈ (computeIncidentTable vertexCount edges).getD v [] at hi
  rcases mem_getD_mem_or_default hi with ⟨ys, hys, hiy⟩
  unfold computeIncidentTable at hys
  rw [List.mem_map] at hys
  rcases hys with ⟨w, _hw, hwys⟩
  subst ys
  unfold scanIncidentIndices at hiy
  have hrange := (List.mem_filter.mp hiy).1
  exact List.mem_range.mp hrange

/-- Read one bit of a binary edge assignment. -/
def getAssignment (a : Assignment) (i : Nat) : Bool := a.testBit i

/-- Set one bit in a binary edge assignment.  Bits are never cleared by the
enumeration: the false branch is represented by the unchanged mask, relying on
the invariant that positions at or after `pos` are still zero. -/
def setAssignmentBit (a : Assignment) (i : Nat) : Assignment :=
  Nat.lor a (1 <<< i)

def initialAssignment : Assignment := 0

/-- All bits at positions `pos` or larger are still zero. -/
def ZeroFrom (a : Assignment) (pos : Nat) : Prop :=
  ∀ i, pos ≤ i → getAssignment a i = false

theorem testBit_one (k : Nat) : Nat.testBit 1 k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : 1 / 2 = 0 := rfl
      rw [hdiv]
      simp

theorem testBit_zero_apply (i : Nat) : Nat.testBit 0 i = false := by
  induction i with
  | zero => rfl
  | succ k ih =>
      rw [Nat.testBit_succ]
      have hdiv : 0 / 2 = 0 := rfl
      rw [hdiv]
      exact ih

theorem zeroFrom_initial (pos : Nat) : ZeroFrom initialAssignment pos := by
  intro i _hi
  unfold getAssignment initialAssignment
  exact testBit_zero_apply i

theorem getAssignment_setBit_same (a : Assignment) (i : Nat) :
    getAssignment (setAssignmentBit a i) i = true := by
  unfold getAssignment setAssignmentBit Nat.lor
  rw [Nat.testBit_bitwise (by rfl)]
  rw [Nat.testBit_shiftLeft]
  rw [testBit_one]
  simp

theorem getAssignment_setBit_ne (a : Assignment) (i j : Nat) (h : j ≠ i) :
    getAssignment (setAssignmentBit a i) j = getAssignment a j := by
  unfold getAssignment setAssignmentBit Nat.lor
  rw [Nat.testBit_bitwise (by rfl)]
  rw [Nat.testBit_shiftLeft]
  rw [testBit_one]
  by_cases hge : j ≥ i
  · by_cases hzero : j - i = 0
    · have hijeq : j = i := by omega
      contradiction
    · simp [hge, hzero]
  · simp [hge]

/-- Number of selected incident edge positions in `xs`. -/
def selectedCount (a : Assignment) (xs : List Nat) : Nat :=
  xs.countP fun i => getAssignment a i

/-- Number of already fixed selected incident edge positions. -/
def fixedCount (a : Assignment) (pos : Nat) (xs : List Nat) : Nat :=
  xs.countP fun i => decide (i < pos) && getAssignment a i

/-- Number of not-yet-fixed incident edge positions. -/
def freeCount (pos : Nat) (xs : List Nat) : Nat :=
  xs.countP fun i => decide (pos ≤ i)

/-- Internal degree of a vertex under a complete edge assignment. -/
def internalDegree (g : BlockGraph) (a : Assignment) (v : Nat) : Nat :=
  selectedCount a (g.incidentIndices v)

/-- The exact degree condition defining an admissible restricted even factor. -/
def Admissible (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Prop :=
  ∀ v, v < g.vertexCount →
    (if active v then internalDegree g a v = 1
     else internalDegree g a v = 0 ∨ internalDegree g a v = 2)

/-- Targets allowed for one vertex. -/
def degreeTargets (active : ActiveVertices) (v : Nat) : List Nat :=
  if active v then [1] else [0, 2]

/-- Degree feasibility of one vertex after edge positions `< pos` are fixed. -/
def feasibleVertex (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment) (pos : Nat) (v : Nat) : Bool :=
  (degreeTargets active v).any fun t =>
    decide (fixedCount a pos (g.incidentIndices v) ≤ t) &&
    decide (t ≤ fixedCount a pos (g.incidentIndices v) + freeCount pos (g.incidentIndices v))

/-- Degree feasibility of all vertices after edge positions `< pos` are fixed. -/
def feasibleAll (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment) (pos : Nat) : Bool :=
  g.vertices.all fun v => feasibleVertex g active a pos v

/-- A cost function which only reads edge positions belonging to the graph. -/
def CostExtensional (g : BlockGraph) (cost : Assignment → Nat) : Prop :=
  ∀ a b, (∀ i, i < g.edgeCount → getAssignment a i = getAssignment b i) → cost a = cost b

/-- The binary backtracking enumeration.  The first branching position is `pos`;
`fuel` is the number of edge positions not yet fixed.  The sentinel is one more
than the number of vertices and hence is strictly larger than any component cost. -/
def enumeratePruned (g : BlockGraph) (active : ActiveVertices)
    (cost : Assignment → Nat) : Nat → Nat → Assignment → Nat
  | 0, pos, a =>
      if feasibleAll g active a pos then cost a else g.vertexCount + 1
  | fuel + 1, pos, a =>
      if feasibleAll g active a pos then
        min
          (enumeratePruned g active cost fuel (pos + 1) a)
          (enumeratePruned g active cost fuel (pos + 1) (setAssignmentBit a pos))
      else g.vertexCount + 1

/-- Pointwise congruence for Boolean counting over a list. -/
theorem countP_congr {p q : Nat → Bool} {xs : List Nat}
    (h : ∀ x, x ∈ xs → p x = q x) :
    xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : p x = q x := h x (by simp)
      have hrest : ∀ y, y ∈ xs → p y = q y := by
        intro y hy
        exact h y (by simp [hy])
      have ihh := ih hrest
      rw [List.countP_cons, List.countP_cons, hx, ihh]

/-- If one Boolean predicate implies another pointwise, its count is smaller. -/
theorem countP_le_countP_of_imp {p q : Nat → Bool} {xs : List Nat}
    (h : ∀ x, x ∈ xs → p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hrest : ∀ y, y ∈ xs → p y = true → q y = true := by
        intro y hy hp
        exact h y (by simp [hy]) hp
      have ihh := ih hrest
      rw [List.countP_cons, List.countP_cons]
      by_cases hp : p x = true
      · have hq : q x = true := h x (by simp) hp
        simp [hp, hq]
        omega
      · by_cases hq : q x = true
        · simp [hp, hq]
          omega
        · simp [hp, hq]
          omega

theorem fixedCount_le_selectedCount (a : Assignment) (pos : Nat) (xs : List Nat) :
    fixedCount a pos xs ≤ selectedCount a xs := by
  unfold fixedCount selectedCount
  apply countP_le_countP_of_imp
  intro x _hx hp
  exact ((Bool.and_eq_true _ _).mp hp).2

theorem selectedCount_le_fixed_add_free (a : Assignment) (pos : Nat) (xs : List Nat) :
    selectedCount a xs ≤ fixedCount a pos xs + freeCount pos xs := by
  induction xs with
  | nil => simp [selectedCount, fixedCount, freeCount]
  | cons x xs ih =>
      unfold selectedCount fixedCount freeCount at ih ⊢
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      by_cases hxlt : x < pos
      · have hnotle : ¬ pos ≤ x := by omega
        by_cases hax : getAssignment a x = true
        · simp [hxlt, hnotle, hax]
          omega
        · simp [hxlt, hnotle, hax]
          omega
      · have hle : pos ≤ x := by omega
        by_cases hax : getAssignment a x = true
        · simp [hxlt, hle, hax]
          omega
        · simp [hxlt, hle, hax]
          omega

theorem feasibleVertex_of_exact_degree (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment) (pos : Nat) (v : Nat)
    (hdeg : internalDegree g a v ∈ degreeTargets active v) :
    feasibleVertex g active a pos v = true := by
  unfold feasibleVertex
  let xs := g.incidentIndices v
  let fixed := fixedCount a pos xs
  let free := freeCount pos xs
  have hlo : fixed ≤ selectedCount a xs := by
    dsimp [fixed]
    exact fixedCount_le_selectedCount a pos xs
  have hhi : selectedCount a xs ≤ fixed + free := by
    dsimp [fixed, free]
    exact selectedCount_le_fixed_add_free a pos xs
  rw [List.any_eq_true]
  refine ⟨selectedCount a xs, hdeg, ?_⟩
  rw [Bool.and_eq_true]
  constructor
  · exact decide_eq_true hlo
  · exact decide_eq_true hhi

theorem fixedCount_congr_of_agree (a b : Assignment) (pos : Nat) (xs : List Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i) :
    fixedCount a pos xs = fixedCount b pos xs := by
  unfold fixedCount
  apply countP_congr
  intro x _hx
  by_cases hxlt : x < pos
  · have hab := hagree x hxlt
    simp [hxlt, hab]
  · simp [hxlt]

theorem feasibleVertex_congr_fixed (g : BlockGraph) (active : ActiveVertices)
    (a b : Assignment) (pos : Nat) (v : Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i) :
    feasibleVertex g active a pos v = feasibleVertex g active b pos v := by
  unfold feasibleVertex
  rw [fixedCount_congr_of_agree a b pos (g.incidentIndices v) hagree]

theorem feasibleVertex_of_exact_degree_agree (g : BlockGraph) (active : ActiveVertices)
    (a b : Assignment) (pos : Nat) (v : Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i)
    (hdeg : internalDegree g b v ∈ degreeTargets active v) :
    feasibleVertex g active a pos v = true := by
  rw [feasibleVertex_congr_fixed g active a b pos v hagree]
  exact feasibleVertex_of_exact_degree g active b pos v hdeg

theorem feasibleAll_of_admissible (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment) (pos : Nat)
    (hadm : Admissible g active a) :
    feasibleAll g active a pos = true := by
  unfold feasibleAll BlockGraph.vertices
  rw [List.all_eq_true]
  intro v hv
  have hlt : v < g.vertexCount := List.mem_range.mp hv
  have hvadm := hadm v hlt
  apply feasibleVertex_of_exact_degree
  by_cases ha : active v = true
  · simp [degreeTargets, ha]
    simpa [ha] using hvadm
  · have hor : internalDegree g a v = 0 ∨ internalDegree g a v = 2 := by
      cases hact : active v
      · simpa [hact] using hvadm
      · contradiction
    cases hact : active v
    · simpa [degreeTargets, hact] using hor
    · contradiction

theorem feasibleAll_of_admissible_agree (g : BlockGraph) (active : ActiveVertices)
    (a b : Assignment) (pos : Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i)
    (hadm : Admissible g active b) :
    feasibleAll g active a pos = true := by
  unfold feasibleAll BlockGraph.vertices
  rw [List.all_eq_true]
  intro v hv
  have hlt : v < g.vertexCount := List.mem_range.mp hv
  have hvadm := hadm v hlt
  apply feasibleVertex_of_exact_degree_agree g active a b pos v hagree
  by_cases ha : active v = true
  · simp [degreeTargets, ha]
    simpa [ha] using hvadm
  · have hor : internalDegree g b v = 0 ∨ internalDegree g b v = 2 := by
      cases hact : active v
      · simpa [hact] using hvadm
      · contradiction
    cases hact : active v
    · simpa [degreeTargets, hact] using hor
    · contradiction

theorem internalDegree_congr_of_agree (g : BlockGraph) (a b : Assignment)
    (pos : Nat) (hpos : pos = g.edgeCount)
    (hbounded : ∀ v i, i ∈ g.incidentIndices v → i < g.edgeCount)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i) (v : Nat) :
    internalDegree g a v = internalDegree g b v := by
  unfold internalDegree selectedCount
  apply countP_congr
  intro x hx
  apply hagree
  have hxlt := hbounded v x hx
  omega

theorem noupdate_agree_before_false (a b : Assignment) (pos : Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i)
    (hzero : ZeroFrom a pos)
    (hbpos : getAssignment b pos = false) :
    ∀ i, i < pos + 1 → getAssignment a i = getAssignment b i := by
  intro i hi
  by_cases heq : i = pos
  · subst i
    have hazero : getAssignment a pos = false := hzero pos (Nat.le_refl pos)
    rw [hazero, hbpos]
  · have hlt : i < pos := by omega
    exact hagree i hlt

theorem set_agree_before_true (a b : Assignment) (pos : Nat)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i)
    (hbpos : getAssignment b pos = true) :
    ∀ i, i < pos + 1 →
      getAssignment (setAssignmentBit a pos) i = getAssignment b i := by
  intro i hi
  by_cases heq : i = pos
  · subst i
    rw [getAssignment_setBit_same, hbpos]
  · have hlt : i < pos := by omega
    rw [getAssignment_setBit_ne a pos i heq]
    exact hagree i hlt

theorem zeroFrom_succ_unchanged (a : Assignment) (pos : Nat)
    (hzero : ZeroFrom a pos) :
    ZeroFrom a (pos + 1) := by
  intro i hi
  apply hzero
  omega

theorem zeroFrom_succ_set (a : Assignment) (pos : Nat)
    (hzero : ZeroFrom a pos) :
    ZeroFrom (setAssignmentBit a pos) (pos + 1) := by
  intro i hi
  have hne : i ≠ pos := by omega
  rw [getAssignment_setBit_ne a pos i hne]
  apply hzero
  omega

/-- Correctness of pruning: every admissible complete assignment compatible
with the current prefix is represented in the remaining enumeration. -/
theorem enumeratePruned_lower
    (g : BlockGraph) (active : ActiveVertices) (cost : Assignment → Nat)
    (hcost : CostExtensional g cost)
    (hbounded : ∀ v i, i ∈ g.incidentIndices v → i < g.edgeCount)
    (fuel pos : Nat) (a b : Assignment)
    (hsum : pos + fuel = g.edgeCount)
    (hagree : ∀ i, i < pos → getAssignment a i = getAssignment b i)
    (hzero : ZeroFrom a pos)
    (hadm : Admissible g active b) :
    enumeratePruned g active cost fuel pos a ≤ cost b := by
  induction fuel generalizing pos a b with
  | zero =>
      have hpos : pos = g.edgeCount := by omega
      have hdeg : ∀ v, internalDegree g a v = internalDegree g b v := by
        intro v
        exact internalDegree_congr_of_agree g a b pos hpos hbounded hagree v
      have hadm_a : Admissible g active a := by
        intro v hv
        have hb := hadm v hv
        cases hact : active v
        · simp [hact] at hb ⊢
          rw [hdeg v]
          exact hb
        · simp [hact] at hb ⊢
          rw [hdeg v]
          exact hb
      have hfeas : feasibleAll g active a pos = true :=
        feasibleAll_of_admissible g active a pos hadm_a
      have hcab : cost a = cost b := by
        apply hcost
        intro i hi
        apply hagree
        omega
      simp [enumeratePruned, hfeas, hcab]
  | succ fuel ih =>
      have hfeas : feasibleAll g active a pos = true :=
        feasibleAll_of_admissible_agree g active a b pos hagree hadm
      rw [enumeratePruned]
      rw [ite_eq_left hfeas]
      cases hbp : getAssignment b pos
      · have hle := ih (pos + 1) a b
          (by omega)
          (noupdate_agree_before_false a b pos hagree hzero hbp)
          (zeroFrom_succ_unchanged a pos hzero)
          hadm
        exact Nat.le_trans (Nat.min_le_left _ _) hle
      · have hle := ih (pos + 1) (setAssignmentBit a pos) b
          (by omega)
          (set_agree_before_true a b pos hagree hbp)
          (zeroFrom_succ_set a pos hzero)
          hadm
        exact Nat.le_trans (Nat.min_le_right _ _) hle

/-- The top-level finite enumeration lower bound. -/
theorem enumeratePruned_block_lower
    (g : BlockGraph) (active : ActiveVertices) (cost : Assignment → Nat)
    (hcost : CostExtensional g cost)
    (hbounded : ∀ v i, i ∈ g.incidentIndices v → i < g.edgeCount)
    (b : Assignment) (hadm : Admissible g active b) :
    enumeratePruned g active cost g.edgeCount 0 initialAssignment ≤ cost b := by
  apply enumeratePruned_lower g active cost hcost hbounded g.edgeCount 0 initialAssignment b
  · simp
  · intro i hi
    omega
  · exact zeroFrom_initial 0
  · exact hadm

end SnarkOddness
