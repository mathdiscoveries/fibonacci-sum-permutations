/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FibSumPerm

/-!
# Axiom Verification Audit for `FibSumPerm`

Prints the Lean 4 kernel axioms used by every formalized theorem, lemma,
proposition, and corollary in `FibSumPerm`. A clean audit must show ONLY
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER
`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Definitions, Fibonacci/Lucas structure, and Layman/Hajnal identities (Defs.lean: 21)
#print axioms FibSumPerm.fib_step
#print axioms FibSumPerm.fib_pos_of_pos
#print axioms FibSumPerm.isFib_fib
#print axioms FibSumPerm.fib_ge_sub_one
#print axioms FibSumPerm.isFib_iff_bounded
#print axioms FibSumPerm.IsValidFibPerm.symm
#print axioms FibSumPerm.fibPermCount_zero
#print axioms FibSumPerm.fib_strictMono_from_two
#print axioms FibSumPerm.not_isFib_between
#print axioms FibSumPerm.eq_fib_of_isFib_between
#print axioms FibSumPerm.exists_fib_scale
#print axioms FibSumPerm.w_bounds
#print axioms FibSumPerm.w_add_w_add_one
#print axioms FibSumPerm.w_add_four
#print axioms FibSumPerm.two_mul_w_add_two_le
#print axioms FibSumPerm.M4_eq_w
#print axioms FibSumPerm.lucas_succ_eq_fib_add_fib
#print axioms FibSumPerm.lucas_add_four
#print axioms FibSumPerm.cassini_identity
#print axioms FibSumPerm.lucas_sq_sub_five_fib_sq
#print axioms FibSumPerm.lucas_sandwich_w

-- Extension Lemma, Existence, Two-Fibonacci Lower Bound, and Step Lemma (StepLemma.lean: 7)
#print axioms FibSumPerm.extendPerm_last
#print axioms FibSumPerm.extendPerm_injective
#print axioms FibSumPerm.extendPerm_valid
#print axioms FibSumPerm.extension_count_ge
#print axioms FibSumPerm.fibPermCount_pos
#print axioms FibSumPerm.two_le_fibPermCount_of_two_fibs
#print axioms FibSumPerm.step_lemma

-- Hand cases, Hajnal Conjecture 1 (both directions), and Reshetnikov's floor form (Main.lean: 18)
#print axioms FibSumPerm.fibPermCount_one
#print axioms FibSumPerm.valid_two_eq_swap
#print axioms FibSumPerm.fibPermCount_two
#print axioms FibSumPerm.no_sum_two_of_valid_two
#print axioms FibSumPerm.valid_three_eq_swap
#print axioms FibSumPerm.fibPermCount_three
#print axioms FibSumPerm.no_sum_three_of_valid_three
#print axioms FibSumPerm.fibPermCount_four
#print axioms FibSumPerm.fibPermCount_five
#print axioms FibSumPerm.fibPermCount_six
#print axioms FibSumPerm.two_le_fibPermCount_ten
#print axioms FibSumPerm.layman_unique_strong
#print axioms FibSumPerm.layman_unique_if
#print axioms FibSumPerm.layman_unique_only_if
#print axioms FibSumPerm.hajnal_conjecture_1
#print axioms FibSumPerm.hajnal_conjecture_1_M4
#print axioms FibSumPerm.w_sq_sandwich
#print axioms FibSumPerm.w_eq_floor_fib_div_sqrt5

-- Closed forms, recurrences, bisections, Binet floor, and Zeckendorf support (SequenceFormulas.lean: 23)
#print axioms FibSumPerm.w_eq_lucas_div_five
#print axioms FibSumPerm.lucas_mod_five_add_four
#print axioms FibSumPerm.lucas_mod_five_cycle
#print axioms FibSumPerm.lucas_mod_five_ne_zero
#print axioms FibSumPerm.w_detlefs_recurrence
#print axioms FibSumPerm.w_order_four_recurrence
#print axioms FibSumPerm.w_order_five_recurrence
#print axioms FibSumPerm.fib_mod_four_add_six
#print axioms FibSumPerm.w_mod_four_add_twelve
#print axioms FibSumPerm.fib_add_succ
#print axioms FibSumPerm.fib_two_mul_add_one
#print axioms FibSumPerm.fib_two_mul_add_two
#print axioms FibSumPerm.w_odd_bisection
#print axioms FibSumPerm.w_even_bisection
#print axioms FibSumPerm.lucas_binet
#print axioms FibSumPerm.abs_goldenConj_lt_one
#print axioms FibSumPerm.w_golden_sandwich
#print axioms FibSumPerm.w_eq_floor_goldenRatio_div_five
#print axioms FibSumPerm.w_four_way_equivalence
#print axioms FibSumPerm.m4Support_bounds
#print axioms FibSumPerm.m4Support_gap_four
#print axioms FibSumPerm.sum_fib_m4Support
#print axioms FibSumPerm.w_zeckendorf

-- Explicit unique permutations, fixed points, involution parity, and peak bounds (StructureAndCounts.lean: 43)
#print axioms FibSumPerm.even_card_sub_fixed_finset
#print axioms FibSumPerm.even_card_sub_fixed_of_involutive
#print axioms FibSumPerm.card_mod_two_eq_fixed_mod_two_of_involutive
#print axioms FibSumPerm.isValidFibPerm_symm_eq_of_unique
#print axioms FibSumPerm.isValidFibPerm_involutive_of_unique
#print axioms FibSumPerm.castPerm_val
#print axioms FibSumPerm.castPerm_symm
#print axioms FibSumPerm.castPerm_valid
#print axioms FibSumPerm.extendPerm_symm
#print axioms FibSumPerm.uniqueFibPerm_valid
#print axioms FibSumPerm.uniqueFibPerm_eq_of_valid
#print axioms FibSumPerm.uniqueFibPerm_symm
#print axioms FibSumPerm.uniqueFibPerm_involutive
#print axioms FibSumPerm.uniqueFibPerm_step_low
#print axioms FibSumPerm.uniqueFibPerm_step_high
#print axioms FibSumPerm.uniqueFibPerm_sum_mem
#print axioms FibSumPerm.uniqueFibPerm_sum_achieved
#print axioms FibSumPerm.uniqueFibPerm_no_opp_parity_sum
#print axioms FibSumPerm.fib_even_iff_three_dvd
#print axioms FibSumPerm.fixedPointCount_castPerm
#print axioms FibSumPerm.fixedPointCount_extendPerm
#print axioms FibSumPerm.uniqueFibPerm_fixedPointCount_step
#print axioms FibSumPerm.uniqueFibPerm_fixedPointCount
#print axioms FibSumPerm.uniqueFibPerm_fixedPointCount_add_six
#print axioms FibSumPerm.even_w_sub_uniqueFibPerm_fixedPointCount
#print axioms FibSumPerm.fibInvolCount_le_fibPermCount
#print axioms FibSumPerm.even_fibPermCount_sub_fibInvolCount
#print axioms FibSumPerm.fibPermCount_mod_two_eq_fibInvolCount
#print axioms FibSumPerm.extension_invol_count_ge
#print axioms FibSumPerm.fibInvolCount_zero
#print axioms FibSumPerm.fibInvolCount_pos
#print axioms FibSumPerm.sum_fib_extensions_le
#print axioms FibSumPerm.two_fibs_extension_sum_le
#print axioms FibSumPerm.sum_fib_invol_extensions_le
#print axioms FibSumPerm.reflectFinset_involutive
#print axioms FibSumPerm.peakPermFun_left_inv
#print axioms FibSumPerm.peakPerm_valid
#print axioms FibSumPerm.peakPerm_injective
#print axioms FibSumPerm.fibPermCount_peak_ge_two_pow
#print axioms FibSumPerm.peakPerm_symm_of_symmetric
#print axioms FibSumPerm.reflectFinset_symmetrizeHalf
#print axioms FibSumPerm.symmetrizeHalf_injective
#print axioms FibSumPerm.fibInvolCount_peak_ge_two_pow
