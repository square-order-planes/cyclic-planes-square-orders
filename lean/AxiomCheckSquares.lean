import FormalConjectures.ErdosProblems.SquareOrderPlanes
import FormalConjectures.ErdosProblems.SquareOrderSignRigidity
import FormalConjectures.ErdosProblems.SquareOrderTwoPrimeEquiv
import FormalConjectures.ErdosProblems.SquareOrderPrimeEquiv

/-!
# Axiom Verification for `FormalConjectures.ErdosProblems.SquareOrderPlanes`

Prints the axiom dependencies of every theorem and lemma declared across
`SquareOrderPlanes`, `SquareOrderSignRigidity`, `SquareOrderTwoPrimeEquiv`, and
`SquareOrderPrimeEquiv`.
-/

-- Section 1: Arithmetic & CRT Decomposition
#print axioms SquareOrderPlanes.v₁_pos
#print axioms SquareOrderPlanes.v₂_pos
#print axioms SquareOrderPlanes.V_pos
#print axioms SquareOrderPlanes.V_eq_v₁_mul_v₂
#print axioms SquareOrderPlanes.odd_v₁
#print axioms SquareOrderPlanes.odd_v₂
#print axioms SquareOrderPlanes.coprime_two_v₁
#print axioms SquareOrderPlanes.coprime_two_v₂
#print axioms SquareOrderPlanes.eq_zero_of_two_mul_eq_zero
#print axioms SquareOrderPlanes.coprime_m_v₁
#print axioms SquareOrderPlanes.coprime_m_v₂
#print axioms SquareOrderPlanes.coprime_v₁_v₂
#print axioms SquareOrderPlanes.m_cube_mod_v₁
#print axioms SquareOrderPlanes.m_cube_mod_v₂
#print axioms SquareOrderPlanes.three_dvd_v₁_iff
#print axioms SquareOrderPlanes.v₁_mod_nine_of_mod_three_eq_two
#print axioms SquareOrderPlanes.v₁_div_three_mod_three
#print axioms SquareOrderPlanes.w_sq_add_w_add_one
#print axioms SquareOrderPlanes.isZModPDS_iff_crt_isProdPDS
#print axioms SquareOrderPlanes.isZModPDS_dilate
#print axioms SquareOrderPlanes.isProdPDS_affine

-- Section 2: Hall's Multiplier Theorem, Canonical Translate & Corrected Lemma 12
#print axioms SquareOrderPlanes.square_order_canonical_m_fixed
#print axioms SquareOrderPlanes.isZModPDS_no_nontrivial_period
#print axioms SquareOrderPlanes.mem_baerSubplane
#print axioms SquareOrderPlanes.pin_baer_subplane

-- Section 3: Bruck's Baer-Subplane Decomposition (Results 6–10, Lemma 14, Orbit Sizes)
#print axioms SquareOrderPlanes.mem_neg_fst_of_mul_m
#print axioms SquareOrderPlanes.bruck_result6
#print axioms SquareOrderPlanes.bruck_result7_unique
#print axioms SquareOrderPlanes.graphFun_mem
#print axioms SquareOrderPlanes.mem_iff_eq_graphFun
#print axioms SquareOrderPlanes.bruck_result8_mul
#print axioms SquareOrderPlanes.bruck_result8_mul_m
#print axioms SquareOrderPlanes.bruck_result8_neg
#print axioms SquareOrderPlanes.mem_mkBruckSet
#print axioms SquareOrderPlanes.eq_mkBruckSet
#print axioms SquareOrderPlanes.bruck_result9_iff
#print axioms SquareOrderPlanes.mem_KSet
#print axioms SquareOrderPlanes.disjoint_baer_KSet
#print axioms SquareOrderPlanes.graphFun_mem_KSet
#print axioms SquareOrderPlanes.bruck_result10_two_to_one
#print axioms SquareOrderPlanes.bruck_result10_card_KSet
#print axioms SquareOrderPlanes.bruck_result10_surj
#print axioms SquareOrderPlanes.domain_mul_m_ne_self
#print axioms SquareOrderPlanes.domain_mul_m_eq_neg_iff
#print axioms SquareOrderPlanes.huang_schmidt_lemma14
#print axioms SquareOrderPlanes.codomain_mul_m_ne_self_of_mem_KSet

-- Section 4: Second-Moment Linear System & Orbit/Row Reduction
#print axioms SquareOrderPlanes.mem_fiber
#print axioms SquareOrderPlanes.mem_KSet_mul_m_iff
#print axioms SquareOrderPlanes.fiberWeight_mul_m
#print axioms SquareOrderPlanes.fiber_eq_singleton_zero
#print axioms SquareOrderPlanes.fiber_eq_pair
#print axioms SquareOrderPlanes.fiber_eq_empty
#print axioms SquareOrderPlanes.fiber_card_eq_fiberWeight
#print axioms SquareOrderPlanes.fiber_sum_eq_zero
#print axioms SquareOrderPlanes.fiber_sum_castHom_eq_zero
#print axioms SquareOrderPlanes.sum_diff_slice_eq_univ
#print axioms SquareOrderPlanes.zSq_graphFun
#print axioms SquareOrderPlanes.zSq_mul_m
#print axioms SquareOrderPlanes.fiber_sq_sum_eq
#print axioms SquareOrderPlanes.second_moment_master_eq
#print axioms SquareOrderPlanes.sum_range_sq_mul_six
#print axioms SquareOrderPlanes.sum_univ_castHom_sq
#print axioms SquareOrderPlanes.second_moment_homogeneous
#print axioms SquareOrderPlanes.second_moment_mod_three
#print axioms SquareOrderPlanes.second_moment_orbit_homogeneous
#print axioms SquareOrderPlanes.second_moment_orbit_mod_three
#print axioms SquareOrderPlanes.orbitTriple_neg
#print axioms SquareOrderPlanes.orbitTriple_mul_m
#print axioms SquareOrderPlanes.orbit_coeff_mul_m
#print axioms SquareOrderPlanes.orbitTriple_fixed_vanish

-- Section 5: Exact Kernel Elimination, Lossless CRT Dilation Normalization, Residual Symmetry
#print axioms SquareOrderPlanes.matMul_mulVec
#print axioms SquareOrderPlanes.matMulVec_zero
#print axioms SquareOrderPlanes.unit_pivot_kernel_eq_span
#print axioms SquareOrderPlanes.unit_pivot_kernel_normalized
#print axioms SquareOrderPlanes.dilateFst_isProdPDS
#print axioms SquareOrderPlanes.dilateFst_card
#print axioms SquareOrderPlanes.dilateFst_mul_fixed
#print axioms SquareOrderPlanes.dilateFst_baerSubplane
#print axioms SquareOrderPlanes.dilateFst_graphFun
#print axioms SquareOrderPlanes.dilateFst_zSq
#print axioms SquareOrderPlanes.exists_unit_zSq
#print axioms SquareOrderPlanes.zmod_castHom_comp
#print axioms SquareOrderPlanes.exists_unit_crt_two
#print axioms SquareOrderPlanes.exists_unit_crt_finset
#print axioms SquareOrderPlanes.prod_primeFactors_pow_factorization
#print axioms SquareOrderPlanes.simultaneous_crt_dilation_normalization
#print axioms SquareOrderPlanes.zmod_prime_pow_sq_eq_one_iff
#print axioms SquareOrderPlanes.card_units_sq_eq_one_prime_pow
#print axioms SquareOrderPlanes.card_units_sq_eq_one_mul
#print axioms SquareOrderPlanes.card_units_sq_eq_one_odd
#print axioms SquareOrderPlanes.dilateFst_eq_iff
#print axioms SquareOrderPlanes.dilateFst_graphFun_eq_iff
#print axioms SquareOrderPlanes.residual_sign_symmetry_count

-- Section 6: Exact Soundness & Completeness of the Backtracking Algorithm
#print axioms SquareOrderPlanes.candidate_rep_unique_and_orbit_forced
#print axioms SquareOrderPlanes.check_and_add_soundness
#print axioms SquareOrderPlanes.check_and_add_iff_isProdPDS
#print axioms SquareOrderPlanes.complete_assignment_isZModPDS

-- Section 7: Generalization Theory (p₀-Orbit Reduction, Even-Power Collapse, Prime-v₁ Rigidity)
#print axioms SquareOrderPlanes.mem_KSet_mul_k_iff
#print axioms SquareOrderPlanes.fiberWeight_mul_k
#print axioms SquareOrderPlanes.fiberWeight_mul_k_pow
#print axioms SquareOrderPlanes.zSq_mul_k
#print axioms SquareOrderPlanes.zSq_mul_k_pow
#print axioms SquareOrderPlanes.zSq_eq_zero_of_orbit_length_unit
#print axioms SquareOrderPlanes.second_moment_k_orbit_homogeneous
#print axioms SquareOrderPlanes.second_moment_k_orbit_mod_three
#print axioms SquareOrderPlanes.v₂_sq_eq_V
#print axioms SquareOrderPlanes.baerSubplane_disjoint_KSet_of_sq
#print axioms SquareOrderPlanes.even_power_half_step_row_vanish
#print axioms SquareOrderPlanes.prime_v₁_unique_of_eq_zSq
#print axioms SquareOrderPlanes.prime_v₁_equiv_of_rank_one

-- SquareOrderSignRigidity: Unconditional Two-Prime Squarefree Sign Rigidity (Lemma 2)
#print axioms SquareOrderPlanes.isPrimitiveRoot_primRootC
#print axioms SquareOrderPlanes.primRootC_pow_mod
#print axioms SquareOrderPlanes.primRootC_pow_eq_of_modEq
#print axioms SquareOrderPlanes.zmodChar_zero_right
#print axioms SquareOrderPlanes.zmodChar_zero_left
#print axioms SquareOrderPlanes.zmodChar_add_right
#print axioms SquareOrderPlanes.zmodChar_add_left
#print axioms SquareOrderPlanes.zmodChar_mul_comm
#print axioms SquareOrderPlanes.star_primRootC
#print axioms SquareOrderPlanes.star_zmodChar
#print axioms SquareOrderPlanes.zmodChar_neg_left
#print axioms SquareOrderPlanes.zmodChar_sub_right
#print axioms SquareOrderPlanes.zmodChar_one_injective
#print axioms SquareOrderPlanes.zmodChar_sum_eq_zero
#print axioms SquareOrderPlanes.zmodChar_isIntegral
#print axioms SquareOrderPlanes.prodCharSum_isIntegral
#print axioms SquareOrderPlanes.prodCharSum_normSq
#print axioms SquareOrderPlanes.one_sub_primRootC_pow_div_prime_isIntegral
#print axioms SquareOrderPlanes.prodCharSum_add_sub_ne_zero
#print axioms SquareOrderPlanes.complex_eq_or_eq_neg_of_rhombus
#print axioms SquareOrderPlanes.prodCharSum_eq_of_coprime
#print axioms SquareOrderPlanes.zmodChar_eq_of_castHom_eq
#print axioms SquareOrderPlanes.zmodChar_pair_eq_of_castHom_sq_eq
#print axioms SquareOrderPlanes.prodCharSum_eq_of_prime_proj
#print axioms SquareOrderPlanes.prodCharSum_prime_pair_dichotomy
#print axioms SquareOrderPlanes.eq_of_prodCharSum_eq_all_fst
#print axioms SquareOrderPlanes.two_prime_v₁_sign_rigidity

-- SquareOrderTwoPrimeEquiv: End-to-End Two-Prime Equivalence (CRT / Mod-3 Closure & Linear-System Reduction)
#print axioms SquareOrderPlanes.zSq_eq_castHom_zSq_self
#print axioms SquareOrderPlanes.zSq_eq_castHom_zSq
#print axioms SquareOrderPlanes.zmod_eq_of_castHom_two_primes
#print axioms SquareOrderPlanes.zSq_zero_eq
#print axioms SquareOrderPlanes.dilateFst_mul
#print axioms SquareOrderPlanes.dilateFst_one
#print axioms SquareOrderPlanes.two_prime_v₁_equiv_of_rank_one
#print axioms SquareOrderPlanes.two_prime_v₁_equiv_of_k_orbit_linear_system

-- SquareOrderPrimeEquiv: End-to-End Prime-v₁ Equivalence from the ⟨k⟩-Orbit Linear System
#print axioms SquareOrderPlanes.prime_v₁_equiv_of_k_orbit_linear_system
