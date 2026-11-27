import SnarkOddness.Enumerator

/-
Concrete 28-vertex block data used by the weak-oddness family.

The edge list is the graph encoded by `artifacts/family/H28.g6`, written in
lexicographic order.  The end block deletes the right port edge `(19,20)` and
the middle block deletes both port edges `(1,2)` and `(19,20)`.  Witness edge
sets below are the explicit upper witnesses from
`artifacts/family/family_block_certificates.json`, translated to positions in
these truncated edge lists.
-/

namespace SnarkOddness

def hEdges : List Edge :=
  [(0, 1), (0, 5), (0, 13), (1, 2), (1, 6), (2, 3), (2, 7),
   (3, 8), (3, 27), (4, 6), (4, 7), (4, 18), (5, 7), (5, 8),
   (6, 8), (9, 10), (9, 14), (9, 22), (10, 11), (10, 15),
   (11, 12), (11, 16), (12, 17), (12, 27), (13, 15), (13, 16),
   (14, 16), (14, 17), (15, 17), (18, 19), (18, 23), (19, 20),
   (19, 24), (20, 21), (20, 25), (21, 26), (21, 27), (22, 24),
   (22, 25), (23, 25), (23, 26), (24, 26)]

def leftPort : Edge := (1, 2)
def rightPort : Edge := (19, 20)

def endEdges : List Edge :=
  hEdges.filter fun e => decide (e ≠ rightPort)

def middleEdges : List Edge :=
  endEdges.filter fun e => decide (e ≠ leftPort)

def endGraph : BlockGraph := mkBlockGraph 28 endEdges
def middleGraph : BlockGraph := mkBlockGraph 28 middleEdges

theorem endGraph_edges_fit :
    endGraph.edges.all (fun e => decide (e.1 < endGraph.vertexCount ∧ e.2 < endGraph.vertexCount)) = true := by
  decide +kernel

theorem middleGraph_edges_fit :
    middleGraph.edges.all (fun e => decide (e.1 < middleGraph.vertexCount ∧ e.2 < middleGraph.vertexCount)) = true := by
  decide +kernel

def activeNone : ActiveVertices := fun _ => false

def activeRight : ActiveVertices :=
  fun v => decide (v = 19 ∨ v = 20)

def activeLeft : ActiveVertices :=
  fun v => decide (v = 1 ∨ v = 2)

def activeBoth : ActiveVertices :=
  fun v => decide (v = 1 ∨ v = 2 ∨ v = 19 ∨ v = 20)

def assignmentFromIndices (xs : List Nat) : Assignment :=
  xs.foldl (fun mask i => setAssignmentBit mask i) initialAssignment


/-- Boolean form of one exact degree target. -/
def degreeOk (active : ActiveVertices) (degree : Nat) (v : Nat) : Bool :=
  if active v then decide (degree = 1) else decide (degree = 0) || decide (degree = 2)

/-- Finite Boolean check of admissibility. -/
def admissibleCheck (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Bool :=
  g.vertices.all fun v => degreeOk active (internalDegree g a v) v

theorem admissibleCheck_sound (g : BlockGraph) (active : ActiveVertices) (a : Assignment)
    (h : admissibleCheck g active a = true) :
    Admissible g active a := by
  intro v hv
  unfold admissibleCheck BlockGraph.vertices at h
  have hall := (List.all_eq_true.mp h) v (List.mem_range.mpr hv)
  unfold degreeOk at hall
  cases hact : active v
  · rw [hact] at hall
    simp at hall
    simpa [hact] using hall
  · rw [hact] at hall
    simp at hall
    simpa [hact] using hall

/-- Explicit upper witness for an inactive end block (cost 4). -/
def witnessEnd0 : Assignment := assignmentFromIndices
  [3, 4, 6, 7, 8, 10, 11, 14, 18, 19, 20, 22,
   24, 25, 26, 27, 29, 31, 32, 33, 35, 38, 39, 40]

/-- Explicit upper witness for an end block whose right interface is active (cost 3). -/
def witnessEnd1 : Assignment := assignmentFromIndices
  [1, 2, 5, 6, 7, 10, 11, 13, 18, 19, 20, 23,
   25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 39]

/-- Explicit upper witness for an inactive middle block (cost 4). -/
def witnessMiddle00 : Assignment := assignmentFromIndices
  [0, 2, 3, 4, 5, 6, 9, 10, 13, 19, 20, 22,
   23, 25, 26, 27, 28, 30, 31, 32, 34, 37, 38, 39]

/-- Explicit upper witness for a middle block whose right interface is active (cost 3). -/
def witnessMiddle01 : Assignment := assignmentFromIndices
  [0, 1, 3, 4, 5, 6, 11, 13, 15, 16, 21, 22,
   23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 37, 39]

/-- Explicit upper witness for a middle block whose left interface is active (cost 3). -/
def witnessMiddle10 : Assignment := assignmentFromIndices
  [0, 1, 5, 6, 7, 9, 10, 12, 17, 18, 19, 21,
   23, 24, 25, 26, 28, 30, 31, 32, 34, 37, 38, 39]

/-- Explicit upper witness for a middle block whose two interfaces are active (cost 2). -/
def witnessMiddle11 : Assignment := assignmentFromIndices
  [0, 2, 5, 8, 10, 11, 12, 13, 17, 18, 19, 22,
   24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 38]

theorem h_edges_count : hEdges.length = 42 := rfl
theorem end_edges_count : endEdges.length = 41 := rfl
theorem middle_edges_count : middleEdges.length = 40 := rfl

end SnarkOddness
