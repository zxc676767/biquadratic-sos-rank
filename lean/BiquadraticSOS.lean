/-
  BiquadraticSOS.lean
  Root module and `#print axioms` audit for the Lean 4.16.0 formalization of:
  "Quadratic Growth and Pataki-Barvinok Bounds for the Sum-of-Squares Rank of
   Biquadratic Forms: Disproof of the Zarankiewicz Conjecture"
-/

import BiquadraticSOS.OrderedField
import BiquadraticSOS.DimensionAndGauge
import BiquadraticSOS.ZarankiewiczDisproof
import BiquadraticSOS.GenericRankSeparation

#print axioms BiquadraticSOS.dim_kernel_identity
#print axioms BiquadraticSOS.sym_rank_cauchy_schwarz
#print axioms BiquadraticSOS.multiquadratic_dim_le_gram
#print axioms BiquadraticSOS.multiquadratic_prod_ge_sq
#print axioms BiquadraticSOS.biquadratic_nonasymp_lb_strict
#print axioms BiquadraticSOS.so_gauge_annihilation
#print axioms BiquadraticSOS.diagonally_dominant_psd
#print axioms BiquadraticSOS.pataki_rank_reduction_psd
#print axioms BiquadraticSOS.nat_cauchy_schwarz
#print axioms BiquadraticSOS.kst_linear_bound
#print axioms BiquadraticSOS.kst_quadratic_bound
#print axioms BiquadraticSOS.disproof_3_by_n_all_n_ge_7
#print axioms BiquadraticSOS.disproof_general_fixed_m_ge_3
#print axioms BiquadraticSOS.disproof_square_all_n_ge_9
#print axioms BiquadraticSOS.pataki_beats_mn_minus_2_ge4
#print axioms BiquadraticSOS.pataki_beats_mn_minus_2_3_ge5
#print axioms BiquadraticSOS.table1_exact_certifications
#print axioms BiquadraticSOS.mod2_left_inv_implies_zero_kernel
#print axioms BiquadraticSOS.jacobian_4_4_rank8_full_surjective
#print axioms BiquadraticSOS.typical_vs_maximal_separation_4_4
