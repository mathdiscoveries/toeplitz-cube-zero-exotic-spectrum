/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ToeplitzCubeZeroE3

/-!
# Axiom Verification (`ToeplitzCubeZeroE3.Verify`)

Queries `#print axioms` for all 107 explicitly listed library theorems and lemmas in `Defs`,
`Basic`, `Families`, `TheoremR`, `Apolar`, `NoGo` and `Assembly`, including the 18 compared
theorems matched by `Challenge.lean` and `comparator.json`. The `Sanity.lean` unit tests are not queried.
-/

#print axioms ToeplitzCubeZeroE3.isToeplitz_iff_step
#print axioms ToeplitzCubeZeroE3.toeplitz_sq_step
#print axioms ToeplitzCubeZeroE3.isInClass_iff_minors_zero
#print axioms ToeplitzCubeZeroE3.rank_le_one_iff_minors_zero
#print axioms ToeplitzCubeZeroE3.class_criterion
#print axioms ToeplitzCubeZeroE3.isInClass_of_le_two
#print axioms ToeplitzCubeZeroE3.not_inE3_one_two
#print axioms ToeplitzCubeZeroE3.div_lt_of_fin_mul
#print axioms ToeplitzCubeZeroE3.blowUpMatrix_mul
#print axioms ToeplitzCubeZeroE3.blowUpMatrix_zero
#print axioms ToeplitzCubeZeroE3.blowUpMatrix_isToeplitz
#print axioms ToeplitzCubeZeroE3.blowUpMatrix_not_isInClass
#print axioms ToeplitzCubeZeroE3.inE3_mul
#print axioms ToeplitzCubeZeroE3.nilpotent_cube_zero_of_fin_three
#print axioms ToeplitzCubeZeroE3.nilpotent_three_inClass_char_three
#print axioms ToeplitzCubeZeroE3.not_inE3_three_char_three
#print axioms ToeplitzCubeZeroE3.isToeplitz_of_sub
#print axioms ToeplitzCubeZeroE3.inE3_three_of_six_ne_zero
#print axioms ToeplitzCubeZeroE3.inE3_four_of_exists_sq_neg_one
#print axioms ToeplitzCubeZeroE3.rank_two_cube_zero
#print axioms ToeplitzCubeZeroE3.two_mul_sum_fin_int
#print axioms ToeplitzCubeZeroE3.six_mul_sum_sq_fin_int
#print axioms ToeplitzCubeZeroE3.twelve_mul_Nval
#print axioms ToeplitzCubeZeroE3.diffMatrix_isToeplitz
#print axioms ToeplitzCubeZeroE3.diffMatrix_not_isInClass
#print axioms ToeplitzCubeZeroE3.diffMatrix_cube_zero
#print axioms ToeplitzCubeZeroE3.geomMatrix_isToeplitz
#print axioms ToeplitzCubeZeroE3.geomMatrix_not_isInClass
#print axioms ToeplitzCubeZeroE3.geomMatrix_cube_zero
#print axioms ToeplitzCubeZeroE3.exists_R_poly
#print axioms ToeplitzCubeZeroE3.inE3_of_not_dvd
#print axioms ToeplitzCubeZeroE3.card_filter_mod_eq
#print axioms ToeplitzCubeZeroE3.card_filter_mod_eq_of_eq
#print axioms ToeplitzCubeZeroE3.combMatrix_exotic_cube_zero
#print axioms ToeplitzCubeZeroE3.inE3_of_comb_ge
#print axioms ToeplitzCubeZeroE3.zmod_sum_pow
#print axioms ToeplitzCubeZeroE3.zmod_sum_inv
#print axioms ToeplitzCubeZeroE3.zmod_sum_inv_sq
#print axioms ToeplitzCubeZeroE3.diff_kernel_mul_comm
#print axioms ToeplitzCubeZeroE3.theoremRMatrix_isToeplitz
#print axioms ToeplitzCubeZeroE3.prime_pow_sub_one_dvd
#print axioms ToeplitzCubeZeroE3.theoremRMatrix_not_isInClass
#print axioms ToeplitzCubeZeroE3.theoremRMatrix_cube_zero
#print axioms ToeplitzCubeZeroE3.theorem_R
#print axioms ToeplitzCubeZeroE3.inE3_map
#print axioms ToeplitzCubeZeroE3.inE3_prime_pow_mul
#print axioms ToeplitzCubeZeroE3.factor_prime_pow
#print axioms ToeplitzCubeZeroE3.prop_L0
#print axioms ToeplitzCubeZeroE3.e3_existence_ge_five
#print axioms ToeplitzCubeZeroE3.e3_existence_char_three
#print axioms ToeplitzCubeZeroE3.mem_degreeLT_of_natDegree_lt
#print axioms ToeplitzCubeZeroE3.natDegree_lt_of_mem_degreeLT
#print axioms ToeplitzCubeZeroE3.mul_mem_degreeLT
#print axioms ToeplitzCubeZeroE3.mem_degreeLT_of_mul
#print axioms ToeplitzCubeZeroE3.sylvester_surjective
#print axioms ToeplitzCubeZeroE3.catMap_apply
#print axioms ToeplitzCubeZeroE3.coeff_catMap
#print axioms ToeplitzCubeZeroE3.catMap_mem
#print axioms ToeplitzCubeZeroE3.lam_mul_eq_sum
#print axioms ToeplitzCubeZeroE3.coeff_catMap_mul
#print axioms ToeplitzCubeZeroE3.catMap_eq_zero_iff
#print axioms ToeplitzCubeZeroE3.coeff_catMap_symm
#print axioms ToeplitzCubeZeroE3.lam_range_mul_range
#print axioms ToeplitzCubeZeroE3.mem_range_of_orth
#print axioms ToeplitzCubeZeroE3.finrank_map_add_finrank_inf_ker
#print axioms ToeplitzCubeZeroE3.finiteDimensional_degreeLT
#print axioms ToeplitzCubeZeroE3.finrank_degreeLT_eq
#print axioms ToeplitzCubeZeroE3.rank_bounds
#print axioms ToeplitzCubeZeroE3.exists_gcd_factor
#print axioms ToeplitzCubeZeroE3.exists_generator
#print axioms ToeplitzCubeZeroE3.coeff_X_mul_derivative
#print axioms ToeplitzCubeZeroE3.natDegree_X_mul_derivative_le
#print axioms ToeplitzCubeZeroE3.natDegree_cast_eq_of_wronskian
#print axioms ToeplitzCubeZeroE3.exists_sub_of_wronskian
#print axioms ToeplitzCubeZeroE3.proportional_of_wronskian
#print axioms ToeplitzCubeZeroE3.split_at
#print axioms ToeplitzCubeZeroE3.natDegree_add_le_of_coeff
#print axioms ToeplitzCubeZeroE3.le_natDegree_of_dvd
#print axioms ToeplitzCubeZeroE3.exists_vanishing
#print axioms ToeplitzCubeZeroE3.exists_minimal_solution
#print axioms ToeplitzCubeZeroE3.lam_eq_zero_of_X_pow
#print axioms ToeplitzCubeZeroE3.lam_mul_eq_zero_of_orth
#print axioms ToeplitzCubeZeroE3.infinity_obstruction
#print axioms ToeplitzCubeZeroE3.point_obstruction
#print axioms ToeplitzCubeZeroE3.pow_sub_dvd_of_dvd
#print axioms ToeplitzCubeZeroE3.not_dvd_coprime
#print axioms ToeplitzCubeZeroE3.one_point
#print axioms ToeplitzCubeZeroE3.two_point
#print axioms ToeplitzCubeZeroE3.wronskianRigid_of_le_two_mul
#print axioms ToeplitzCubeZeroE3.eq_of_derivative_eq_zero_three
#print axioms ToeplitzCubeZeroE3.wronskianRigid_nine
#print axioms ToeplitzCubeZeroE3.core_dichotomy
#print axioms ToeplitzCubeZeroE3.toeplitzSymbol_eq
#print axioms ToeplitzCubeZeroE3.toeplitzFunctional_X_pow
#print axioms ToeplitzCubeZeroE3.coeff_columnPoly
#print axioms ToeplitzCubeZeroE3.catMap_columnPoly
#print axioms ToeplitzCubeZeroE3.exists_columnPoly
#print axioms ToeplitzCubeZeroE3.isInClass_of_core
#print axioms ToeplitzCubeZeroE3.isInClass_of_map
#print axioms ToeplitzCubeZeroE3.not_inE3_of_closure
#print axioms ToeplitzCubeZeroE3.splitsInPowers_prime_pow
#print axioms ToeplitzCubeZeroE3.splitsInPowers_two_mul_prime
#print axioms ToeplitzCubeZeroE3.not_inE3_prime
#print axioms ToeplitzCubeZeroE3.not_inE3_two_mul_prime
#print axioms ToeplitzCubeZeroE3.not_inE3_nine_char_three
#print axioms ToeplitzCubeZeroE3.e3_spectrum_ge_five
#print axioms ToeplitzCubeZeroE3.e3_spectrum_char_three
