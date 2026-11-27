import SnarkOddness.BlockCertificates
import SnarkOddness.Sharpness
import SnarkOddness.ArtifactTranscription
import SnarkOddness.SemanticBoundaryTable
import SnarkOddness.RingResistance
import SnarkOddness.BitwiseParity
import SnarkOddness.AffineEnumeration
import SnarkOddness.RowElimination

-- Finite block-cost certificate audit.
#print axioms SnarkOddness.finite_block_cost_table
#print axioms SnarkOddness.finite_block_cost_table_semantic
#print axioms SnarkOddness.all_finite_checks
#print axioms SnarkOddness.enumeratePruned_block_lower
#print axioms SnarkOddness.selectedFactorCost_extensional
#print axioms SnarkOddness.selectedFactorCost_connected
#print axioms SnarkOddness.Connectivity.componentLabels_iff
#print axioms SnarkOddness.FragmentOddness.closedCost_connected
#print axioms SnarkOddness.hEdges_artifact_transcription
#print axioms SnarkOddness.hEdges_match_artifact_bool

-- Supporting structural modules present in this directory.
#print axioms SnarkOddness.Resistance.chain_resistance_exact
#print axioms SnarkOddness.BlockGeometry.chain_survives_edge_deletion
#print axioms SnarkOddness.FactorAssembly.blockWitness_checked
#print axioms SnarkOddness.FactorAssembly.join_cycle_checked
#print axioms SnarkOddness.FactorAssembly.spectrum_witness
#print axioms SnarkOddness.FragmentOddness.fragment_closed_odd_lower
#print axioms SnarkOddness.Connectivity.componentSize_of_no_touch
#print axioms SnarkOddness.CutParity.two_link_cut
#print axioms SnarkOddness.OddCountParity.oddRoots_parity
#print axioms SnarkOddness.EdgeRestoration.oddRoots_append_upper

-- Punctured-Petersen ring certificates.
#print axioms SnarkOddness.RingResistance.punctured_petersen_uncolourable
#print axioms SnarkOddness.RingResistance.zero_in_ring2_copy
#print axioms SnarkOddness.RingResistance.zero_in_ring4_copy
#print axioms SnarkOddness.RingResistance.zero_in_ring6_copy
#print axioms SnarkOddness.RingResistance.ring2_resistance_lower
#print axioms SnarkOddness.RingResistance.ring4_resistance_lower
#print axioms SnarkOddness.RingResistance.ring6_resistance_lower
#print axioms SnarkOddness.RingResistance.ring_copy_vertices_disjoint

-- GF(2) affine-enumeration infrastructure added for the kernel-certification rewrite.
#print axioms SnarkOddness.affine_complete_of_elimination
#print axioms SnarkOddness.bit_eq_zero_of_row_combination
#print axioms SnarkOddness.eliminationCheck_sound
#print axioms SnarkOddness.affine_cost_lower_bound
#print axioms SnarkOddness.checkAffineCost_sound
