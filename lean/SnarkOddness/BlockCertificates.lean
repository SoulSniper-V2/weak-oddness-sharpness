import SnarkOddness.BlockData
import SnarkOddness.SemanticCost

/-
Certified finite block-cost table.

For each boundary state, the exhaustive pruned enumerator gives the lower bound
and the explicit artifact witness gives the matching upper bound.  The generic
completeness theorem for the enumerator is proof-checked once in
`Enumerator.lean`.  The finite evaluation below is deliberately consolidated
into one `native_decide` computation, so the six-state table has one explicitly
auditable native-compilation trust step rather than eighteen independent ones.

The cost function is `selectedFactorCost`.  Its array implementation is tied to
the mathematical connected-component relation by
`selectedFactorCost_connected` (through `Connectivity.componentLabels_iff` and
`FragmentOddness.closedCost_connected`).
-/

namespace SnarkOddness

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Exact minimum cost: every admissible factor costs at least `c`, and some
admissible factor attains `c`.  Cost means closed odd connected components
avoiding the active vertices. -/
def ExactCost (g : BlockGraph) (active : ActiveVertices) (c : Nat) : Prop :=
  (∀ a, Admissible g active a → c ≤ selectedFactorCost g active a) ∧
    ∃ a, Admissible g active a ∧ selectedFactorCost g active a = c

theorem exactCost_of_enumeration_and_witness
    (g : BlockGraph) (active : ActiveVertices) (c : Nat) (witness : Assignment)
    (hbounded : ∀ v i, i ∈ g.incidentIndices v → i < g.edgeCount)
    (henum : enumeratePruned g active (selectedFactorCost g active) g.edgeCount 0 initialAssignment = c)
    (hwadm : Admissible g active witness)
    (hwcost : selectedFactorCost g active witness = c) :
    ExactCost g active c := by
  constructor
  · intro a hadm
    have hle := enumeratePruned_block_lower g active (selectedFactorCost g active)
      (selectedFactorCost_extensional g active) hbounded a hadm
    rw [henum] at hle
    exact hle
  · exact ⟨witness, hwadm, hwcost⟩

theorem endGraph_incidentBounded :
    ∀ v i, i ∈ endGraph.incidentIndices v → i < endGraph.edgeCount := by
  intro v i hi
  exact mkBlockGraph_incidentBounded 28 endEdges v i hi

theorem middleGraph_incidentBounded :
    ∀ v i, i ∈ middleGraph.incidentIndices v → i < middleGraph.edgeCount := by
  intro v i hi
  exact mkBlockGraph_incidentBounded 28 middleEdges v i hi

/-- All finite enumeration and witness facts, evaluated in one compiled finite
computation.  Grouped as six triples `(minimum, witness admissibility,
witness cost)` in the order `end0,end1,mid00,mid01,mid10,mid11`. -/
theorem all_finite_checks :
    (enumeratePruned endGraph activeNone (selectedFactorCost endGraph activeNone)
        endGraph.edgeCount 0 initialAssignment = 4 ∧
      admissibleCheck endGraph activeNone witnessEnd0 = true ∧
      selectedFactorCost endGraph activeNone witnessEnd0 = 4) ∧
    (enumeratePruned endGraph activeRight (selectedFactorCost endGraph activeRight)
        endGraph.edgeCount 0 initialAssignment = 3 ∧
      admissibleCheck endGraph activeRight witnessEnd1 = true ∧
      selectedFactorCost endGraph activeRight witnessEnd1 = 3) ∧
    (enumeratePruned middleGraph activeNone (selectedFactorCost middleGraph activeNone)
        middleGraph.edgeCount 0 initialAssignment = 4 ∧
      admissibleCheck middleGraph activeNone witnessMiddle00 = true ∧
      selectedFactorCost middleGraph activeNone witnessMiddle00 = 4) ∧
    (enumeratePruned middleGraph activeRight (selectedFactorCost middleGraph activeRight)
        middleGraph.edgeCount 0 initialAssignment = 3 ∧
      admissibleCheck middleGraph activeRight witnessMiddle01 = true ∧
      selectedFactorCost middleGraph activeRight witnessMiddle01 = 3) ∧
    (enumeratePruned middleGraph activeLeft (selectedFactorCost middleGraph activeLeft)
        middleGraph.edgeCount 0 initialAssignment = 3 ∧
      admissibleCheck middleGraph activeLeft witnessMiddle10 = true ∧
      selectedFactorCost middleGraph activeLeft witnessMiddle10 = 3) ∧
    (enumeratePruned middleGraph activeBoth (selectedFactorCost middleGraph activeBoth)
        middleGraph.edgeCount 0 initialAssignment = 2 ∧
      admissibleCheck middleGraph activeBoth witnessMiddle11 = true ∧
      selectedFactorCost middleGraph activeBoth witnessMiddle11 = 2) := by
  native_decide

theorem end0_enumeration :
    enumeratePruned endGraph activeNone (selectedFactorCost endGraph activeNone)
      endGraph.edgeCount 0 initialAssignment = 4 :=
  all_finite_checks.1.1

theorem end1_enumeration :
    enumeratePruned endGraph activeRight (selectedFactorCost endGraph activeRight)
      endGraph.edgeCount 0 initialAssignment = 3 :=
  all_finite_checks.2.1.1

theorem middle00_enumeration :
    enumeratePruned middleGraph activeNone (selectedFactorCost middleGraph activeNone)
      middleGraph.edgeCount 0 initialAssignment = 4 :=
  all_finite_checks.2.2.1.1

theorem middle01_enumeration :
    enumeratePruned middleGraph activeRight (selectedFactorCost middleGraph activeRight)
      middleGraph.edgeCount 0 initialAssignment = 3 :=
  all_finite_checks.2.2.2.1.1

theorem middle10_enumeration :
    enumeratePruned middleGraph activeLeft (selectedFactorCost middleGraph activeLeft)
      middleGraph.edgeCount 0 initialAssignment = 3 :=
  all_finite_checks.2.2.2.2.1.1

theorem middle11_enumeration :
    enumeratePruned middleGraph activeBoth (selectedFactorCost middleGraph activeBoth)
      middleGraph.edgeCount 0 initialAssignment = 2 :=
  all_finite_checks.2.2.2.2.2.1

theorem end0_exact : ExactCost endGraph activeNone 4 :=
  exactCost_of_enumeration_and_witness endGraph activeNone 4 witnessEnd0
    endGraph_incidentBounded end0_enumeration
    (admissibleCheck_sound endGraph activeNone witnessEnd0 all_finite_checks.1.2.1)
    all_finite_checks.1.2.2

theorem end1_exact : ExactCost endGraph activeRight 3 :=
  exactCost_of_enumeration_and_witness endGraph activeRight 3 witnessEnd1
    endGraph_incidentBounded end1_enumeration
    (admissibleCheck_sound endGraph activeRight witnessEnd1 all_finite_checks.2.1.2.1)
    all_finite_checks.2.1.2.2

theorem middle00_exact : ExactCost middleGraph activeNone 4 :=
  exactCost_of_enumeration_and_witness middleGraph activeNone 4 witnessMiddle00
    middleGraph_incidentBounded middle00_enumeration
    (admissibleCheck_sound middleGraph activeNone witnessMiddle00 all_finite_checks.2.2.1.2.1)
    all_finite_checks.2.2.1.2.2

theorem middle01_exact : ExactCost middleGraph activeRight 3 :=
  exactCost_of_enumeration_and_witness middleGraph activeRight 3 witnessMiddle01
    middleGraph_incidentBounded middle01_enumeration
    (admissibleCheck_sound middleGraph activeRight witnessMiddle01 all_finite_checks.2.2.2.1.2.1)
    all_finite_checks.2.2.2.1.2.2

theorem middle10_exact : ExactCost middleGraph activeLeft 3 :=
  exactCost_of_enumeration_and_witness middleGraph activeLeft 3 witnessMiddle10
    middleGraph_incidentBounded middle10_enumeration
    (admissibleCheck_sound middleGraph activeLeft witnessMiddle10 all_finite_checks.2.2.2.2.1.2.1)
    all_finite_checks.2.2.2.2.1.2.2

theorem middle11_exact : ExactCost middleGraph activeBoth 2 :=
  exactCost_of_enumeration_and_witness middleGraph activeBoth 2 witnessMiddle11
    middleGraph_incidentBounded middle11_enumeration
    (admissibleCheck_sound middleGraph activeBoth witnessMiddle11 all_finite_checks.2.2.2.2.2.2.1)
    all_finite_checks.2.2.2.2.2.2.2

/-- The complete finite two-interface table used by the infinite-family dynamic program. -/
theorem finite_block_cost_table :
    ExactCost endGraph activeNone 4 ∧
    ExactCost endGraph activeRight 3 ∧
    ExactCost middleGraph activeNone 4 ∧
    ExactCost middleGraph activeRight 3 ∧
    ExactCost middleGraph activeLeft 3 ∧
    ExactCost middleGraph activeBoth 2 :=
  ⟨end0_exact, end1_exact, middle00_exact, middle01_exact, middle10_exact, middle11_exact⟩

#print axioms finite_block_cost_table

end SnarkOddness
