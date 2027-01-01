import Init
import Fichera

/-!
# Axiom Transparency Audit

Prints the axiom footprint of 73 selected theorems; `audit/kernels.sh` runs the full `CoreM` scan (1,358 decls) and exports all 970 public theorems to `nanoda_bin`/`con-ron`.
Every audited theorem MUST depend ONLY on a subset of `{propext}` (or no axioms):
zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`,
and zero `Lean.trustCompiler`.
-/

-- Rat
#print axioms Fichera.pi_lo_lt_machin_lo
#print axioms Fichera.machin_pi_hi_lt_pi_hi
#print axioms Fichera.pi_sq_enclosure
#print axioms Fichera.sinTaylor_brackets_at_1
#print axioms Fichera.cosTaylor_brackets_at_1
#print axioms Fichera.sinTaylor_brackets_at_3
#print axioms Fichera.cosTaylor_brackets_at_3
#print axioms Fichera.Q.le_trans
#print axioms Fichera.Q.sq_le_sq_of_nonneg

-- TraceKernel
#print axioms Fichera.exists_nontrivial_in_linear_kernel
#print axioms Fichera.no_negative_two_plane_of_linear_kernel_nonneg
#print axioms Fichera.weighted_hardy_completion
#print axioms Fichera.gap_ratio_lower_Q
#print axioms Fichera.gap_ratio_upper_Q
#print axioms Fichera.lbend_width2_lo_exact
#print axioms Fichera.lbend_width2_hi_exact
#print axioms Fichera.thmb_width2_lo_exact
#print axioms Fichera.thmb_width2_hi_exact
#print axioms Fichera.delta_layer_width2_lo_exact
#print axioms Fichera.delta_layer_width2_hi_exact
#print axioms Fichera.delta_cross_width2_lo_exact
#print axioms Fichera.delta_cross_width2_hi_exact
#print axioms Fichera.dilation_ratio_invariant
#print axioms Fichera.certified_binding_gap_ratio

-- OneTrace
#print axioms Fichera.sqrt2_enclosure
#print axioms Fichera.coth_tail_bound_at_54_10
#print axioms Fichera.row1_P_lt_neg_16e3
#print axioms Fichera.row2_P_lt_neg_79e3
#print axioms Fichera.row3_gammas_enclosed
#print axioms Fichera.row3_P_lt_neg_2e3
#print axioms Fichera.row4_lbend_hi_lt_Etr
#print axioms Fichera.sec7_layer_truncation_coercivity
#print axioms Fichera.sec7_cross_truncation_coercivity
#print axioms Fichera.certify_one_trace_layer
#print axioms Fichera.certify_one_trace_cross
#print axioms Fichera.one_trace_kernel_nonneg
#print axioms Fichera.one_trace_no_negative_two_plane

-- TwoDBridge
#print axioms Fichera.twoD_zero_tail_arm_reduction
#print axioms Fichera.twoD_morse_index_le_one
#print axioms Fichera.twoD_cr_projection_gate
#print axioms Fichera.spectral_measure_pointwise_ineq
#print axioms Fichera.goerisch_temple_lower_bound
#print axioms Fichera.goerisch_temple_with_friedrichs
#print axioms Fichera.cross_twoD_c2_morse_index_le_one
#print axioms Fichera.cross_twoD_no_negative_two_plane
#print axioms Fichera.cross_twoD_goerisch_temple_enclosure

-- TailRiccati
#print axioms Fichera.potential_denom_upper_bound
#print axioms Fichera.riccati_two_term_supersolution
#print axioms Fichera.riccati_halfline_complete
#print axioms Fichera.quadratic_young_ineq
#print axioms Fichera.cr_projection_index_transfer
#print axioms Fichera.certify_primary_R20
#print axioms Fichera.certify_secondary_R25
#print axioms Fichera.certify_cross_primary_R20
#print axioms Fichera.certify_cross_secondary_R25
#print axioms Fichera.localized_core_stability_layer_R20

-- SymmetryS3
#print axioms Fichera.S3.mul_assoc
#print axioms Fichera.QS3.qs3_all_identities
#print axioms Fichera.s3_J_raw_preserves_quadratic_form
#print axioms Fichera.s3_full_space_index_reduction
#print axioms Fichera.s3_no_negative_two_plane
#print axioms Fichera.cross_c2_3_s3_full_space_index_reduction
#print axioms Fichera.cross_c2_3_s3_no_negative_two_plane

-- Top-Level Unified Theorems (MainTheorems)
#print axioms Fichera.fichera_analytic_one_trace_uniqueness_bridge
#print axioms Fichera.fichera_layer_2d_uniqueness_and_enclosure
#print axioms Fichera.fichera_layer_theorem_A_primary
#print axioms Fichera.fichera_layer_theorem_A_secondary
#print axioms Fichera.fichera_layer_theorem_B_enclosure
#print axioms Fichera.fichera_cross_2d_uniqueness_and_enclosure
#print axioms Fichera.fichera_cross_theorem_A_primary
#print axioms Fichera.fichera_cross_theorem_A_secondary
#print axioms Fichera.fichera_cross_theorem_B_enclosure
#print axioms Fichera.fichera_unified_binding_gap_ratio
