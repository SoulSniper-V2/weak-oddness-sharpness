import SnarkOddness.Enumerator

/-
Operational odd-closed-component cost for degree-at-most-two block factors.

The parent-function construction below is the standard finite union process: it
scans the edge positions in order and unions the endpoints of selected edges.
Roots are obtained after `vertexCount` parent iterations; in a chain of at most
`vertexCount` vertices this is enough to reach the fixed root.  The final cost
counts root classes of odd cardinality which contain no active boundary vertex.
Thus isolated inactive vertices count one, inactive odd cycles count one, even
inactive cycles count zero, and every component touching an active boundary
vertex is open and counts zero.

The enumeration correctness theorem does not need a graph-theoretic correctness
proof of this union process.  It only needs extensionality in the edge
assignment, proved below from the recursive scan.  The operational definition is
small and direct, so the concrete compiled checks in `BlockCertificates` are
finite statements about exactly this component-counting procedure.
-/

namespace SnarkOddness

abbrev ParentFun := Array Nat

def parentId (vertexCount : Nat) : ParentFun := Array.range vertexCount

def setFun (f : ParentFun) (x y : Nat) : ParentFun := f.set! x y

/-- Iterate the parent function `fuel` times. -/
def parentRoot (parent : ParentFun) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
      let y := parent.getD x x
      if y = x then x else parentRoot parent fuel y

/-- Union the classes of two vertices by pointing the first root at the second. -/
def unionParent (vertexCount : Nat) (parent : ParentFun) (x y : Nat) : ParentFun :=
  let rx := parentRoot parent vertexCount x
  let ry := parentRoot parent vertexCount y
  if rx = ry then parent else setFun parent rx ry

/-- Scan a suffix of the edge list, starting at edge position `idx`. -/
def buildParentAux (vertexCount : Nat) :
    Nat → List Edge → Assignment → ParentFun → ParentFun
  | _idx, [], _a, parent => parent
  | idx, (u, v) :: edges, a, parent =>
      let parent' :=
        if getAssignment a idx then unionParent vertexCount parent u v else parent
      buildParentAux vertexCount (idx + 1) edges a parent'

/-- Union all selected edges of a factor. -/
def buildFactorParent (g : BlockGraph) (a : Assignment) : ParentFun :=
  buildParentAux g.vertexCount 0 g.edges a (parentId g.vertexCount)

/-- Number of vertices in the root class of `v`. -/
def rootClassSize (vertexCount : Nat) (parent : ParentFun) (v : Nat) : Nat :=
  (List.range vertexCount).countP fun u =>
    decide (parentRoot parent vertexCount u = parentRoot parent vertexCount v)

/-- Whether the root class of `v` contains an active boundary vertex. -/
def rootClassHasActive (vertexCount : Nat) (parent : ParentFun)
    (active : ActiveVertices) (v : Nat) : Bool :=
  (List.range vertexCount).any fun u =>
    decide (parentRoot parent vertexCount u = parentRoot parent vertexCount v) && active u

/-- Count root classes of odd cardinality which do not touch active vertices. -/
def closedOddRootCost (vertexCount : Nat) (parent : ParentFun)
    (active : ActiveVertices) : Nat :=
  (List.range vertexCount).countP fun v =>
    decide (parentRoot parent vertexCount v = v) &&
    decide (rootClassSize vertexCount parent v % 2 = 1) &&
    !rootClassHasActive vertexCount parent active v

/-- Operational internal odd-closed-component cost of one block factor. -/
def evenFactorCost (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Nat :=
  closedOddRootCost g.vertexCount (buildFactorParent g a) active

theorem buildParentAux_congr
    (vertexCount idx : Nat) (edges : List Edge) (a b : Assignment) (parent : ParentFun)
    (h : ∀ j, idx ≤ j → j < idx + edges.length → getAssignment a j = getAssignment b j) :
    buildParentAux vertexCount idx edges a parent =
      buildParentAux vertexCount idx edges b parent := by
  induction edges generalizing idx parent with
  | nil => rfl
  | cons e edges ih =>
      cases e with
      | mk u v =>
          have hhead : getAssignment a idx = getAssignment b idx := by
            apply h idx
            · omega
            · have hlen : ((u, v) :: edges).length = edges.length + 1 := by simp
              omega
          unfold buildParentAux
          rw [hhead]
          apply ih
          intro j hjlo hjhi
          apply h j
          · omega
          · have hlen : ((u, v) :: edges).length = edges.length + 1 := by simp
            omega

/-- The operational cost depends only on edge positions present in the graph. -/
theorem evenFactorCost_extensional (g : BlockGraph) (active : ActiveVertices) :
    CostExtensional g (evenFactorCost g active) := by
  intro a b hab
  unfold evenFactorCost buildFactorParent
  have hbuild :
      buildParentAux g.vertexCount 0 g.edges a (parentId g.vertexCount) =
        buildParentAux g.vertexCount 0 g.edges b (parentId g.vertexCount) := by
    apply buildParentAux_congr
    intro j _hjlo hjhi
    apply hab
    simpa [BlockGraph.edgeCount] using hjhi
  rw [hbuild]

end SnarkOddness
