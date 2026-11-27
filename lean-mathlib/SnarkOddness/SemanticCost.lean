import SnarkOddness.FragmentOddness
import SnarkOddness.Enumerator

/-
Connected-component cost of a selected block factor.

`Connectivity.componentLabels` is proved to mean exactly undirected connectedness.
`FragmentOddness.closedCost_connected` then identifies this array-backed cost with
counting odd closed component roots.  Thus, unlike a bare union/find computation,
the component semantics of this cost function are kernel-checked.
-/

namespace SnarkOddness

/-- Edges selected by a bitmask assignment, as a list of graph edges. -/
def selectedEdges (g : BlockGraph) (a : Assignment) : List Edge :=
  ((List.range g.edgeCount).filter (getAssignment a)).map g.edgeAt

/-- Number of closed odd connected components not touching an active vertex. -/
def selectedFactorCost (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Nat :=
  FragmentOddness.closedCost g.vertexCount (selectedEdges g a) active

theorem selectedEdges_congr (g : BlockGraph) (a b : Assignment)
    (h : ∀ i, i < g.edgeCount → getAssignment a i = getAssignment b i) :
    selectedEdges g a = selectedEdges g b := by
  unfold selectedEdges
  congr 1
  exact List.filter_congr (fun i hi => h i (List.mem_range.mp hi))

theorem selectedFactorCost_extensional (g : BlockGraph) (active : ActiveVertices) :
    CostExtensional g (selectedFactorCost g active) := by
  intro a b hab
  unfold selectedFactorCost
  rw [selectedEdges_congr g a b hab]

/-- Concrete selected edge lists stay inside the vertex set. -/
theorem selected_edges_fit (g : BlockGraph) (a : Assignment)
    (hfit : g.edges.all (fun e => decide (e.1 < g.vertexCount ∧ e.2 < g.vertexCount)) = true)
    (e : Edge) (he : e ∈ selectedEdges g a) :
    e.1 < g.vertexCount ∧ e.2 < g.vertexCount := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hibound := List.mem_range.mp (List.mem_filter.mp hi).1
  have hem : g.edgeAt i ∈ g.edges := by
    unfold BlockGraph.edgeAt
    rw [← List.getElem_eq_getD (h := hibound) (0, 0)]
    exact List.getElem_mem ..
  exact of_decide_eq_true (List.all_eq_true.mp hfit _ hem)

end SnarkOddness

namespace SnarkOddness

/-- Direct semantic reading of the computable cost: count self-labelled odd
connected components whose entire component avoids the active vertices. -/
theorem selectedFactorCost_connected (g : BlockGraph) (active : ActiveVertices)
    (a : Assignment)
    (hfit : g.edges.all (fun e => decide (e.1 < g.vertexCount ∧ e.2 < g.vertexCount)) = true) :
    selectedFactorCost g active a =
      (List.range g.vertexCount).countP (fun v =>
        decide (Connectivity.componentLabels (selectedEdges g a) v = v) &&
        decide (Connectivity.oddComponent (selectedEdges g a) (List.range g.vertexCount) v) &&
        !((List.range g.vertexCount).any (fun u =>
          active u && decide (Connectivity.componentLabels (selectedEdges g a) u = v)))) := by
  unfold selectedFactorCost
  exact FragmentOddness.closedCost_connected g.vertexCount (selectedEdges g a) active
    (selected_edges_fit g a hfit)

end SnarkOddness
