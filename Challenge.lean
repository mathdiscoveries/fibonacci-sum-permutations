/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Palomar Challenge: Uniqueness Characterization of Fibonacci-Sum Permutations (Layman's Conjecture / Hajnal Conjecture 1)

A permutation `p` of `{1, ..., k}` is a Fibonacci-sum permutation when
`i + p(i)` is a positive Fibonacci number for every `i`.

This challenge covers all seven proved main results of the companion paper via
eight compared theorems:
- Theorem 1 (`hajnal_conjecture_1`): for every `k ≥ 1`, `fibPermCount k = 1`
  iff `k = w n` for some `n ≥ 1`, where `w` is Layman's sequence
  (`1, 2, 3, 5, 9, 15, 24, 39, 64, ...`).
- Corollary 2 (`hajnal_conjecture_1_M4`): equivalently, `fibPermCount k = 1`
  iff `k = M4 l` for some `l ≥ 2` (Hajnal's `M4` sequence).
- Proposition 3 (`M4_eq_w`): `M4 (n + 1) = w n` for all `n ≥ 1`.
- Proposition 4 (`extension_count_ge`): block-reversal extension bound
  `fibPermCount (s - k - 1) ≤ fibPermCount k` for any positive Fibonacci `s`
  with `k < s ≤ 2 * k`.
- Theorem 5 (`step_lemma`): the Step Lemma propagating uniqueness and absence
  of a forbidden Fibonacci sum along the Fibonacci scale.
- Theorem 6 (`layman_unique_strong`, with its uniqueness projection
  `layman_unique_if`): for every `n ≥ 1`, `fibPermCount (w n) = 1` and every
  valid permutation of `{1, ..., w n}` avoids sum `F_{n+1}`.
- Theorem 7 (`w_eq_floor_fib_div_sqrt5`): Reshetnikov's closed-form floor
  identity `w n = ⌊F_{n+3} / √5⌋` for all `n ≥ 1`.
-/

@[expose] public section

namespace FibSumPermChallenge

def IsFib (m : ℕ) : Prop :=
  0 < m ∧ ∃ j : ℕ, Nat.fib j = m

def IsValidFibPerm (k : ℕ) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ i : Fin k, IsFib ((i.1 + 1) + ((p i).1 + 1))

open Classical in
noncomputable def fibPermCount (k : ℕ) : ℕ :=
  Fintype.card { p : Equiv.Perm (Fin k) // IsValidFibPerm k p }

def w : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => Nat.fib (n + 5) - w (n + 1) - 1

def M4 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => Nat.fib 2
  | 3 => Nat.fib 3
  | k + 4 => Nat.fib (k + 4) + M4 k

theorem hajnal_conjecture_1 (k : ℕ) (hk : 1 ≤ k) :
    fibPermCount k = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ k = w n := by
  sorry

theorem hajnal_conjecture_1_M4 (k : ℕ) (hk : 1 ≤ k) :
    fibPermCount k = 1 ↔ ∃ l : ℕ, 2 ≤ l ∧ k = M4 l := by
  sorry

theorem M4_eq_w (n : ℕ) (hn : 1 ≤ n) : M4 (n + 1) = w n := by
  sorry

theorem extension_count_ge (k s : ℕ) (hs : IsFib s) (hks : k < s) (hs2k : s ≤ 2 * k) :
    fibPermCount (s - k - 1) ≤ fibPermCount k := by
  sorry

theorem step_lemma (j k t : ℕ) (hj : 3 ≤ j)
    (hGk : Nat.fib (j + 2) ≤ k)
    (hkFG : 2 * k < Nat.fib (j + 3) + Nat.fib (j + 2))
    (ht : t = Nat.fib (j + 3) - 1 - k)
    (ht1 : 1 ≤ t)
    (hHt : Nat.fib (j + 1) ≤ 2 * t)
    (htG : 2 * t < Nat.fib (j + 2))
    (huniq : fibPermCount t = 1)
    (hnoI : ∀ q : Equiv.Perm (Fin t), IsValidFibPerm t q →
      ∀ i : Fin t, (i.1 + 1) + ((q i).1 + 1) ≠ Nat.fib j) :
    fibPermCount k = 1 ∧
      ∀ p : Equiv.Perm (Fin k), IsValidFibPerm k p →
        ∀ i : Fin k, (i.1 + 1) + ((p i).1 + 1) ≠ Nat.fib (j + 2) := by
  sorry

theorem layman_unique_strong (n : ℕ) (hn : 1 ≤ n) :
    fibPermCount (w n) = 1 ∧
      ∀ p : Equiv.Perm (Fin (w n)), IsValidFibPerm (w n) p →
        ∀ i : Fin (w n), (i.1 + 1) + ((p i).1 + 1) ≠ Nat.fib (n + 1) := by
  sorry

theorem layman_unique_if (n : ℕ) (hn : 1 ≤ n) : fibPermCount (w n) = 1 := by
  sorry

theorem w_eq_floor_fib_div_sqrt5 (n : ℕ) (hn : 1 ≤ n) :
    (w n : ℤ) = ⌊(Nat.fib (n + 3) : ℝ) / Real.sqrt 5⌋ := by
  sorry

end FibSumPermChallenge
