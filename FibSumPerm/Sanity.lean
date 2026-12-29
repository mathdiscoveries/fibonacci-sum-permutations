/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FibSumPerm

/-!
# Definition Sanity Tests and Hypothesis-Satisfiability Witnesses for `FibSumPermChallenge`

Pure-kernel positive and negative definition checks for every definition in
`Challenge.lean`, plus hypothesis-satisfiability witnesses for every quantified theorem in
`Challenge.lean`. Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace FibSumPermSanity

open FibSumPerm

/-! ## Positive and negative sanity tests for `IsFib` -/

theorem isFib_pos : IsFib 3 := ⟨by decide, 4, rfl⟩

theorem isFib_neg : ¬ IsFib 4 := by
  rintro ⟨-, j, hj⟩
  by_cases hlt : j < 5
  · interval_cases j <;> simp_all [Nat.fib]
  · have h5 : 5 ≤ Nat.fib j := by
      have h5eq : Nat.fib 5 = 5 := rfl
      rw [← h5eq]
      exact Nat.fib_mono (by omega)
    omega

/-! ## Positive and negative sanity tests for `IsValidFibPerm` -/

theorem isValidFibPerm_pos : IsValidFibPerm 1 (Equiv.refl (Fin 1)) := by
  intro i
  fin_cases i
  exact ⟨by decide, 3, rfl⟩

theorem isValidFibPerm_neg : ¬ IsValidFibPerm 2 (Equiv.refl (Fin 2)) := by
  intro h
  have h1 := h ⟨1, by decide⟩
  exact isFib_neg h1

/-! ## Positive and negative sanity tests for `fibPermCount` -/

theorem fibPermCount_pos : fibPermCount 1 = 1 :=
  layman_unique_if 1 (by decide)

theorem fibPermCount_neg : fibPermCount 1 ≠ 0 := by
  rw [fibPermCount_pos]
  decide

/-! ## Positive and negative sanity tests for `w` and `M4` -/

theorem w_pos : w 3 = 3 := rfl

theorem w_neg : w 3 ≠ 0 := by decide

theorem M4_pos : M4 4 = 3 := rfl

theorem M4_neg : M4 4 ≠ 0 := by decide

/-! ## Hypothesis-satisfiability witnesses for every quantified theorem in `Challenge.lean` -/

/-- Hypothesis-satisfiability witness for `hajnal_conjecture_1`, `hajnal_conjecture_1_M4`,
`M4_eq_w`, `layman_unique_strong`, `layman_unique_if`, and `w_eq_floor_fib_div_sqrt5`. -/
theorem nonvac_pos_nat : ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `extension_count_ge`: `(k, s) = (2, 3)`. -/
theorem nonvac_extension_count_ge :
    ∃ (k s : ℕ) (_ : IsFib s) (_ : k < s) (_ : s ≤ 2 * k), True :=
  ⟨2, 3, isFib_pos, by decide, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `step_lemma`: `(j, k, t) = (3, 5, 2)`. -/
theorem nonvac_step_lemma :
    ∃ (j k t : ℕ) (_ : 3 ≤ j) (_ : Nat.fib (j + 2) ≤ k)
      (_ : 2 * k < Nat.fib (j + 3) + Nat.fib (j + 2))
      (_ : t = Nat.fib (j + 3) - 1 - k)
      (_ : 1 ≤ t) (_ : Nat.fib (j + 1) ≤ 2 * t) (_ : 2 * t < Nat.fib (j + 2))
      (_ : fibPermCount t = 1)
      (_ : ∀ q : Equiv.Perm (Fin t), IsValidFibPerm t q →
        ∀ i : Fin t, (i.1 + 1) + ((q i).1 + 1) ≠ Nat.fib j), True := by
  have h2 := layman_unique_strong 2 (by decide)
  exact ⟨3, 5, 2, by decide, by decide, by decide, rfl, by decide, by decide, by decide,
    h2.1, h2.2, trivial⟩

end FibSumPermSanity
