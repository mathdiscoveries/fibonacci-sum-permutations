/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FibSumPerm.Main
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic

/-!
# Closed Forms, Recurrences, Bisections, Binet Floor, and Zeckendorf Support for `w`

Unconditional Lean 4 formalization of algebraic, arithmetic, and analytic identities
for Layman's sequence `w` (OEIS A097083), proving closed forms, recurrences,
bisections, and Binet floor formulas historically listed in the OEIS entry:

1. **Lucas floor & period-4 mod-5 cycle (Mathar 2011; Chalebgwa–Szalay 2026)**:
   `w n = lucas (n + 3) / 5` for all `n ≥ 1`, with `lucas m % 5 ≠ 0` and period 4.
2. **Linear recurrences (Detlefs 2011; Mathar 2011)**:
   - Detlefs's Fibonacci-plus-triangular-parity recurrence:
     `w (n + 2) = w (n + 1) + w n + ((n + 2) * (n + 3) / 2) % 2`
   - Order-4 inhomogeneous recurrence: `w (n + 4) = w (n + 3) + w (n + 1) + w n + 1`
   - Mathar's order-5 homogeneous recurrence identity (proved as a recurrence identity;
     minimality — ruling out lower-order recurrences — is not formalized in Lean):
     `w (n + 5) + w (n + 3) + w n = 2 * w (n + 4) + w (n + 2)`
   - Period-12 congruence modulo 4: `w (n + 12) % 4 = w n % 4`.
3. **Odd and even bisections (Wasserman 2007, OEIS A064831 & A059840; Ohtsuka–Nakamura 2008)**:
   - `w (2 * m - 1) = Nat.fib (m + 1) ^ 2 - if 2 ∣ m then 1 else 0` (`m ≥ 1`)
   - `w (2 * m) = Nat.fib (m + 2) * Nat.fib (m + 1) - if 2 ∣ m then 1 else 0` (`m ≥ 1`).
4. **Golden-ratio floor formula (Detlefs 2011) & Four-Way Equivalence**:
   - `lucas_binet`: `(lucas m : ℝ) = Real.goldenRatio ^ m + Real.goldenConj ^ m`
   - `w_eq_floor_goldenRatio_div_five`: `(w n : ℤ) = ⌊Real.goldenRatio ^ (n + 3) / 5⌋`
   - `w_four_way_equivalence`: unifies `M4 (n + 1)`, `lucas (n + 3) / 5`,
     `⌊F_{n+3} / √5⌋`, and `⌊φ^{n+3} / 5⌋` for every `n ≥ 1`.
5. **Exact Zeckendorf representation (`w_zeckendorf`)**:
   `w n` is the sum of `Nat.fib` over `m4Support (n + 1)`, whose indices are all `≥ 2`
   and pairwise separated by at least `4` (a fortiori non-consecutive).
-/

@[expose] public section

namespace FibSumPerm

/-! ### 1. Lucas Floor Formula and Mod-5 Periodicity -/

/-- **Lucas exact integer floor formula**: `w n = lucas (n + 3) / 5` for all `n ≥ 1`. -/
theorem w_eq_lucas_div_five (n : ℕ) (hn : 1 ≤ n) : w n = lucas (n + 3) / 5 := by
  have h := lucas_sandwich_w n hn
  omega

/-- Period-4 invariance of `lucas m % 5`. -/
theorem lucas_mod_five_add_four (m : ℕ) : lucas (m + 4) % 5 = lucas m % 5 := by
  rw [lucas_add_four]
  omega

/-- Exact periodic values of `lucas m % 5` determined by `m % 4`: `(2, 1, 3, 4)`. -/
theorem lucas_mod_five_cycle (m : ℕ) :
    lucas m % 5 =
      if m % 4 = 0 then 2
      else if m % 4 = 1 then 1
      else if m % 4 = 2 then 3
      else 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      rw [lucas_mod_five_add_four, ih k (by omega)]
      have hmod : (k + 4) % 4 = k % 4 := by omega
      rw [hmod]

/-- No Lucas number is divisible by `5`. -/
theorem lucas_mod_five_ne_zero (m : ℕ) : lucas m % 5 ≠ 0 := by
  rw [lucas_mod_five_cycle]
  split_ifs <;> omega

/-! ### 2. Exact Linear Recurrences and Period-12 Congruence Modulo 4 -/

/-- **Detlefs (2011) Fibonacci-plus-triangular-parity recurrence**:
`w (n + 2) = w (n + 1) + w n + ((n + 2) * (n + 3) / 2) % 2` for all `n : ℕ`. -/
theorem w_detlefs_recurrence (n : ℕ) :
    w (n + 2) = w (n + 1) + w n + ((n + 2) * (n + 3) / 2) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hih := ih m (by omega)
      have hw6 := w_add_four (m + 2)
      have hw5 := w_add_four (m + 1)
      have hw4 := w_add_four m
      have hfib : Nat.fib (m + 7) = Nat.fib (m + 6) + Nat.fib (m + 5) := fib_step (m + 5)
      have htri : ((m + 6) * (m + 7) / 2) % 2 = ((m + 2) * (m + 3) / 2) % 2 := by
        have hmul : (m + 6) * (m + 7) = (m + 2) * (m + 3) + 4 * (2 * m + 9) := by ring
        rw [hmul]
        have hdiv : ((m + 2) * (m + 3) + 4 * (2 * m + 9)) / 2 =
            (m + 2) * (m + 3) / 2 + 2 * (2 * m + 9) := by omega
        rw [hdiv]
        omega
      simp only [Nat.add_assoc, Nat.reduceAdd] at hih hw6 hw5 hw4 hfib htri ⊢
      omega

/-- **Order-4 inhomogeneous recurrence**: `w (n + 4) = w (n + 3) + w (n + 1) + w n + 1`
for all `n : ℕ`. -/
theorem w_order_four_recurrence (n : ℕ) :
    w (n + 4) = w (n + 3) + w (n + 1) + w n + 1 := by
  have h1 := w_add_w_add_one (n + 2)
  have h2 := w_add_w_add_one (n + 1)
  have h3 := w_add_w_add_one n
  have hf : Nat.fib (n + 6) = Nat.fib (n + 5) + Nat.fib (n + 4) := fib_step (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 hf ⊢
  omega

/-- **Mathar (2011) order-5 homogeneous linear recurrence identity** (proved as a
recurrence identity; minimality — ruling out lower-order recurrences — is not formalized
in Lean; matching the generating function `x / ((1 - x)(1 + x^2)(1 - x - x^2))`):
`w (n + 5) + w (n + 3) + w n = 2 * w (n + 4) + w (n + 2)` for all `n : ℕ`. -/
theorem w_order_five_recurrence (n : ℕ) :
    w (n + 5) + w (n + 3) + w n = 2 * w (n + 4) + w (n + 2) := by
  have h1 := w_order_four_recurrence (n + 1)
  have h2 := w_order_four_recurrence n
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 ⊢
  omega

/-- Period-6 congruence of Fibonacci numbers modulo `4`: `F_{m + 6} % 4 = F_m % 4`. -/
theorem fib_mod_four_add_six (m : ℕ) : Nat.fib (m + 6) % 4 = Nat.fib m % 4 := by
  have hf2 : Nat.fib (m + 2) = Nat.fib (m + 1) + Nat.fib m := fib_step m
  have hf3 : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := fib_step (m + 1)
  have hf4 : Nat.fib (m + 4) = Nat.fib (m + 3) + Nat.fib (m + 2) := fib_step (m + 2)
  have hf5 : Nat.fib (m + 5) = Nat.fib (m + 4) + Nat.fib (m + 3) := fib_step (m + 3)
  have hf6 : Nat.fib (m + 6) = Nat.fib (m + 5) + Nat.fib (m + 4) := fib_step (m + 4)
  omega

/-- Period-12 congruence of Layman's sequence modulo `4`: `w (n + 12) % 4 = w n % 4`. -/
theorem w_mod_four_add_twelve (n : ℕ) : w (n + 12) % 4 = w n % 4 := by
  have h1 := w_add_four n
  have h2 := w_add_four (n + 4)
  have h3 := w_add_four (n + 8)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  have hf6 := fib_mod_four_add_six (n + 5)
  have hf7 := fib_mod_four_add_six (n + 6)
  have hstep1 : Nat.fib (n + 9) = Nat.fib (n + 8) + Nat.fib (n + 7) := fib_step (n + 7)
  have hstep2 : Nat.fib (n + 8) = Nat.fib (n + 7) + Nat.fib (n + 6) := fib_step (n + 6)
  have hstep3 : Nat.fib (n + 7) = Nat.fib (n + 6) + Nat.fib (n + 5) := fib_step (n + 5)
  have hstep4 : Nat.fib (n + 13) = Nat.fib (n + 12) + Nat.fib (n + 11) := fib_step (n + 11)
  have hstep5 : Nat.fib (n + 12) = Nat.fib (n + 11) + Nat.fib (n + 10) := fib_step (n + 10)
  have hstep6 : Nat.fib (n + 11) = Nat.fib (n + 10) + Nat.fib (n + 9) := fib_step (n + 9)
  have hstep7 : Nat.fib (n + 10) = Nat.fib (n + 9) + Nat.fib (n + 8) := fib_step (n + 8)
  omega

/-! ### 3. Odd and Even Bisections (Wasserman 2007: OEIS A064831 & A059840) -/

/-- Fibonacci addition identity `F_{a + b + 1} = F_{a + 1} * F_{b + 1} + F_a * F_b`. -/
theorem fib_add_succ (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib (a + 1) * Nat.fib (b + 1) + Nat.fib a * Nat.fib b := by
  induction a generalizing b with
  | zero => simp
  | succ k ih =>
    have h1 : k + 1 + b + 1 = k + (b + 1) + 1 := by omega
    rw [h1, ih (b + 1)]
    have hf1 : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := fib_step k
    have hf2 : Nat.fib (b + 2) = Nat.fib (b + 1) + Nat.fib b := fib_step b
    simp only [Nat.add_assoc, Nat.reduceAdd] at hf1 hf2 ⊢
    nlinarith

/-- Odd-index doubling identity `F_{2m + 1} = F_{m + 1}^2 + F_m^2`. -/
theorem fib_two_mul_add_one (m : ℕ) :
    Nat.fib (2 * m + 1) = Nat.fib (m + 1) ^ 2 + Nat.fib m ^ 2 := by
  have h := fib_add_succ m m
  rw [show m + m + 1 = 2 * m + 1 by omega] at h
  rw [h]
  ring

/-- Even-index doubling identity `F_{2m + 2} = F_{m + 2} * F_{m + 1} + F_{m + 1} * F_m`. -/
theorem fib_two_mul_add_two (m : ℕ) :
    Nat.fib (2 * m + 2) = Nat.fib (m + 2) * Nat.fib (m + 1) + Nat.fib (m + 1) * Nat.fib m := by
  have h := fib_add_succ (m + 1) m
  rw [show m + 1 + m + 1 = 2 * m + 2 by omega] at h
  exact h

/-- **Wasserman (2007) odd bisection (OEIS A064831)**:
for all `m ≥ 1`, `w (2 * m - 1) = F_{m + 1}^2 - [2 ∣ m]`. -/
theorem w_odd_bisection (m : ℕ) (hm : 1 ≤ m) :
    w (2 * m - 1) = Nat.fib (m + 1) ^ 2 - if 2 ∣ m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => decide
    | k + 2 =>
      have hih := ih (k + 1) (by omega) (by omega)
      have hrec := w_add_w_add_one (2 * k + 1)
      have hdbl := fib_two_mul_add_one (k + 2)
      have hidx1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have hidx2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hidx3 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
      rw [hidx1]
      rw [hidx2] at hih
      rw [hidx3] at hdbl
      simp only [Nat.add_assoc, Nat.reduceAdd] at hrec hdbl hih ⊢
      have hpos1 : 1 ≤ Nat.fib (k + 2) ^ 2 := by
        have := fib_pos_of_pos (show 1 ≤ k + 2 by omega)
        nlinarith
      have hpos2 : 1 ≤ Nat.fib (k + 3) ^ 2 := by
        have := fib_pos_of_pos (show 1 ≤ k + 3 by omega)
        nlinarith
      by_cases hd : 2 ∣ (k + 1)
      · have hnd : ¬ (2 ∣ (k + 2)) := by omega
        simp only [hd, hnd, ↓reduceIte] at hih ⊢
        omega
      · have hd2 : 2 ∣ (k + 2) := by omega
        simp only [hd, hd2, ↓reduceIte] at hih ⊢
        omega

/-- **Wasserman (2007) even bisection (OEIS A059840; Ohtsuka–Nakamura 2008)**:
for all `m ≥ 1`, `w (2 * m) = F_{m + 2} * F_{m + 1} - [2 ∣ m]`. -/
theorem w_even_bisection (m : ℕ) (hm : 1 ≤ m) :
    w (2 * m) = Nat.fib (m + 2) * Nat.fib (m + 1) - if 2 ∣ m then 1 else 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => decide
    | k + 2 =>
      have hih := ih (k + 1) (by omega) (by omega)
      have hrec := w_add_w_add_one (2 * k + 2)
      have hdbl := fib_two_mul_add_two (k + 2)
      have hidx1 : 2 * (k + 2) = 2 * k + 4 := by omega
      have hidx2 : 2 * (k + 1) = 2 * k + 2 := by omega
      have hidx3 : 2 * (k + 2) + 2 = 2 * k + 6 := by omega
      rw [hidx1]
      rw [hidx2] at hih
      rw [hidx3] at hdbl
      simp only [Nat.add_assoc, Nat.reduceAdd] at hrec hdbl hih ⊢
      have hpos1 : 1 ≤ Nat.fib (k + 3) * Nat.fib (k + 2) := by
        have h1 := fib_pos_of_pos (show 1 ≤ k + 3 by omega)
        have h2 := fib_pos_of_pos (show 1 ≤ k + 2 by omega)
        nlinarith
      have hpos2 : 1 ≤ Nat.fib (k + 4) * Nat.fib (k + 3) := by
        have h1 := fib_pos_of_pos (show 1 ≤ k + 4 by omega)
        have h2 := fib_pos_of_pos (show 1 ≤ k + 3 by omega)
        nlinarith
      by_cases hd : 2 ∣ (k + 1)
      · have hnd : ¬ (2 ∣ (k + 2)) := by omega
        simp only [hd, hnd, ↓reduceIte] at hih ⊢
        omega
      · have hd2 : 2 ∣ (k + 2) := by omega
        simp only [hd, hd2, ↓reduceIte] at hih ⊢
        omega

/-! ### 4. Binet Formula for Lucas Numbers, Detlefs's Floor Form, and Four-Way Equivalence -/

/-- **Binet formula for Lucas numbers**: `(lucas m : ℝ) = φ^m + ψ^m` for all `m : ℕ`. -/
theorem lucas_binet (m : ℕ) :
    (lucas m : ℝ) = Real.goldenRatio ^ m + Real.goldenConj ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [lucas]; norm_num
    | 1 =>
      simp only [lucas, Nat.cast_one, pow_one]
      exact Real.goldenRatio_add_goldenConj.symm
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 := ih k (by omega)
      have hL : (lucas (k + 2) : ℝ) = (lucas (k + 1) : ℝ) + (lucas k : ℝ) := by
        change ((lucas (k + 1) + lucas k : ℕ) : ℝ) = _
        push_cast
        rfl
      rw [hL, h1, h2]
      have hphi : Real.goldenRatio ^ (k + 2) =
          Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
        calc
          Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ k * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by ring
      have hpsi : Real.goldenConj ^ (k + 2) =
          Real.goldenConj ^ (k + 1) + Real.goldenConj ^ k := by
        calc
          Real.goldenConj ^ (k + 2) = Real.goldenConj ^ k * Real.goldenConj ^ 2 := by ring
          _ = Real.goldenConj ^ k * (Real.goldenConj + 1) := by rw [Real.goldenConj_sq]
          _ = Real.goldenConj ^ (k + 1) + Real.goldenConj ^ k := by ring
      linarith

/-- Strict magnitude bound `|ψ| < 1` for the golden conjugate `ψ = (1 - √5) / 2`. -/
theorem abs_goldenConj_lt_one : |Real.goldenConj| < 1 := by
  rw [abs_lt]
  exact ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg (by norm_num)⟩

/-- Strict Binet sandwich `w n < φ^(n + 3) / 5 < w n + 1` for all `n ≥ 1`. -/
theorem w_golden_sandwich (n : ℕ) (hn : 1 ≤ n) :
    (w n : ℝ) < Real.goldenRatio ^ (n + 3) / 5 ∧
      Real.goldenRatio ^ (n + 3) / 5 < (w n : ℝ) + 1 := by
  have hsand := lucas_sandwich_w n hn
  have hL1 : (5 : ℝ) * (w n : ℝ) + 1 ≤ (lucas (n + 3) : ℝ) := by exact_mod_cast hsand.1
  have hL2 : (lucas (n + 3) : ℝ) ≤ (5 : ℝ) * (w n : ℝ) + 4 := by exact_mod_cast hsand.2
  have hbinet := lucas_binet (n + 3)
  have habs : |Real.goldenConj ^ (n + 3)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) abs_goldenConj_lt_one (by omega)
  have hpsi_bounds := abs_lt.mp habs
  constructor <;> linarith

/-- **Detlefs (2011) golden-ratio floor formula**:
for every `n ≥ 1`, `(w n : ℤ) = ⌊φ^(n + 3) / 5⌋`. -/
theorem w_eq_floor_goldenRatio_div_five (n : ℕ) (hn : 1 ≤ n) :
    (w n : ℤ) = ⌊Real.goldenRatio ^ (n + 3) / 5⌋ := by
  symm
  rw [Int.floor_eq_iff]
  obtain ⟨hlo, hhi⟩ := w_golden_sandwich n hn
  simp only [Int.cast_natCast]
  exact ⟨le_of_lt hlo, hhi⟩

/-- **Four-Way Equivalence Theorem for Layman's Sequence `w`** (`n ≥ 1`):
unconditionally equates Layman's recurrence `w n` with Hajnal's `M4 (n + 1)`,
Mathar's Lucas floor `lucas (n + 3) / 5`, Reshetnikov's `⌊F_{n+3} / √5⌋`,
and Detlefs's `⌊φ^{n+3} / 5⌋`. -/
theorem w_four_way_equivalence (n : ℕ) (hn : 1 ≤ n) :
    (w n : ℤ) = (M4 (n + 1) : ℤ) ∧
    (w n : ℤ) = (lucas (n + 3) / 5 : ℤ) ∧
    (w n : ℤ) = ⌊(Nat.fib (n + 3) : ℝ) / Real.sqrt 5⌋ ∧
    (w n : ℤ) = ⌊Real.goldenRatio ^ (n + 3) / 5⌋ := by
  refine ⟨?_, ?_, w_eq_floor_fib_div_sqrt5 n hn, w_eq_floor_goldenRatio_div_five n hn⟩
  · exact_mod_cast (M4_eq_w n hn).symm
  · exact_mod_cast w_eq_lucas_div_five n hn

/-! ### 5. Exact Zeckendorf Representation of `w n` -/

/-- Support indices of Hajnal's `M4 k` sum: `{k, k - 4, ...} ∩ [2, ∞)`. -/
def m4Support : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | 2 => {2}
  | 3 => {3}
  | k + 4 => insert (k + 4) (m4Support k)

/-- Every index in `m4Support k` lies in `[2, k]`. -/
theorem m4Support_bounds (k i : ℕ) (hi : i ∈ m4Support k) : 2 ≤ i ∧ i ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [m4Support] at hi
    | 1 => simp [m4Support] at hi
    | 2 => simp [m4Support] at hi; omega
    | 3 => simp [m4Support] at hi; omega
    | m + 4 =>
      simp only [m4Support, Finset.mem_insert] at hi
      rcases hi with rfl | hmem
      · omega
      · have hb := ih m (by omega) hmem
        omega

/-- Distinct indices in `m4Support k` are separated by at least `4` (a fortiori non-consecutive). -/
theorem m4Support_gap_four (k i j : ℕ) (hi : i ∈ m4Support k) (hj : j ∈ m4Support k)
    (hne : i ≠ j) : i + 4 ≤ j ∨ j + 4 ≤ i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [m4Support] at hi
    | 1 => simp [m4Support] at hi
    | 2 => simp [m4Support] at hi hj; omega
    | 3 => simp [m4Support] at hi hj; omega
    | m + 4 =>
      simp only [m4Support, Finset.mem_insert] at hi hj
      rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
      · exact absurd rfl hne
      · right
        have hb := m4Support_bounds m j hj'
        omega
      · left
        have hb := m4Support_bounds m i hi'
        omega
      · exact ih m (by omega) hi' hj'

/-- The sum of `Nat.fib` over `m4Support k` equals `M4 k`. -/
theorem sum_fib_m4Support (k : ℕ) : (m4Support k).sum Nat.fib = M4 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [m4Support, M4]
    | 1 => simp [m4Support, M4]
    | 2 => simp [m4Support, M4]
    | 3 => simp [m4Support, M4]
    | m + 4 =>
      have hnotmem : m + 4 ∉ m4Support m := by
        intro hmem
        have hb := m4Support_bounds m (m + 4) hmem
        omega
      simp only [m4Support, M4, Finset.sum_insert hnotmem]
      rw [ih m (by omega)]

/-- **Zeckendorf Representation Theorem for Layman's Sequence**:
for every `n ≥ 1`, `m4Support (n + 1)` is a valid Zeckendorf representation of `w n`
(sum of `Nat.fib` equals `w n`, all indices `≥ 2`, distinct indices separated by `≥ 4`). -/
theorem w_zeckendorf (n : ℕ) (hn : 1 ≤ n) :
    (m4Support (n + 1)).sum Nat.fib = w n ∧
    (∀ i ∈ m4Support (n + 1), 2 ≤ i) ∧
    (∀ i ∈ m4Support (n + 1), ∀ j ∈ m4Support (n + 1), i ≠ j → i + 4 ≤ j ∨ j + 4 ≤ i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_fib_m4Support, M4_eq_w n hn]
  · intro i hi
    exact (m4Support_bounds (n + 1) i hi).1
  · intro i hi j hj hne
    exact m4Support_gap_four (n + 1) i j hi hj hne

end FibSumPerm
