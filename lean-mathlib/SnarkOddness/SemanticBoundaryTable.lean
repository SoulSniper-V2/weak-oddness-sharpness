import SnarkOddness.BlockCertificates

/-
Explicit semantic restatement of the finite block-cost table.

`BlockCertificates.finite_block_cost_table` is phrased through the executable
cost function used by the enumerator.  This module rewrites that theorem using
the proved equality `selectedFactorCost_connected`, so the final statement is
directly about connected-component classes and odd cardinality.
-/

namespace SnarkOddness

/-- Semantic closed odd-component count: self-labelled connected-component
roots whose component has odd size and contains no active vertex. -/
def semanticClosedCost (g : BlockGraph) (active : ActiveVertices) (a : Assignment) : Nat :=
  (List.range g.vertexCount).countP (fun v =>
    decide (Connectivity.componentLabels (selectedEdges g a) v = v) &&
    decide (Connectivity.oddComponent (selectedEdges g a) (List.range g.vertexCount) v) &&
    !((List.range g.vertexCount).any (fun u =>
      active u && decide (Connectivity.componentLabels (selectedEdges g a) u = v))))

theorem selectedFactorCost_eq_semanticClosedCost (g : BlockGraph)
    (active : ActiveVertices) (a : Assignment)
    (hfit : g.edges.all (fun e => decide (e.1 < g.vertexCount ∧ e.2 < g.vertexCount)) = true) :
    selectedFactorCost g active a = semanticClosedCost g active a := by
  unfold semanticClosedCost
  exact selectedFactorCost_connected g active a hfit

/-- Exact cost formulated directly in connected-component language. -/
def SemanticExactCost (g : BlockGraph) (active : ActiveVertices) (c : Nat) : Prop :=
  (∀ a, Admissible g active a → c ≤ semanticClosedCost g active a) ∧
    ∃ a, Admissible g active a ∧ semanticClosedCost g active a = c

theorem semanticExactCost_of_exactCost (g : BlockGraph) (active : ActiveVertices) (c : Nat)
    (hfit : g.edges.all (fun e => decide (e.1 < g.vertexCount ∧ e.2 < g.vertexCount)) = true)
    (h : ExactCost g active c) : SemanticExactCost g active c := by
  constructor
  · intro a hadm
    have hle := h.1 a hadm
    rwa [selectedFactorCost_eq_semanticClosedCost g active a hfit] at hle
  · obtain ⟨a, hadm, hcost⟩ := h.2
    refine ⟨a, hadm, ?_⟩
    rw [← selectedFactorCost_eq_semanticClosedCost g active a hfit]
    exact hcost

/-- The six finite boundary-state costs, stated directly as minima of the
number of odd connected components closed away from the active interfaces. -/
theorem finite_block_cost_table_semantic :
    SemanticExactCost endGraph activeNone 4 ∧
    SemanticExactCost endGraph activeRight 3 ∧
    SemanticExactCost middleGraph activeNone 4 ∧
    SemanticExactCost middleGraph activeRight 3 ∧
    SemanticExactCost middleGraph activeLeft 3 ∧
    SemanticExactCost middleGraph activeBoth 2 := by
  exact ⟨
    semanticExactCost_of_exactCost endGraph activeNone 4 endGraph_edges_fit end0_exact,
    semanticExactCost_of_exactCost endGraph activeRight 3 endGraph_edges_fit end1_exact,
    semanticExactCost_of_exactCost middleGraph activeNone 4 middleGraph_edges_fit middle00_exact,
    semanticExactCost_of_exactCost middleGraph activeRight 3 middleGraph_edges_fit middle01_exact,
    semanticExactCost_of_exactCost middleGraph activeLeft 3 middleGraph_edges_fit middle10_exact,
    semanticExactCost_of_exactCost middleGraph activeBoth 2 middleGraph_edges_fit middle11_exact⟩

#print axioms finite_block_cost_table_semantic

end SnarkOddness
