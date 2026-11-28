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
public import FibSumPerm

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

private theorem fibPermCount_eq (k : ℕ) : fibPermCount k = FibSumPerm.fibPermCount k := by
  unfold fibPermCount FibSumPerm.fibPermCount
  classical
  exact Fintype.card_congr (Equiv.refl _)

private theorem w_eq (n : ℕ) : w n = FibSumPerm.w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
      simp only [w, FibSumPerm.w]
      rw [ih (m + 1) (by omega)]

private theorem M4_eq (k : ℕ) : M4 k = FibSumPerm.M4 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | m + 4 =>
      simp only [M4, FibSumPerm.M4]
      rw [ih m (by omega)]

theorem hajnal_conjecture_1 (k : ℕ) (hk : 1 ≤ k) :
    fibPermCount k = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ k = w n := by
  rw [fibPermCount_eq]
  simpa [w_eq] using FibSumPerm.hajnal_conjecture_1 k hk

theorem hajnal_conjecture_1_M4 (k : ℕ) (hk : 1 ≤ k) :
    fibPermCount k = 1 ↔ ∃ l : ℕ, 2 ≤ l ∧ k = M4 l := by
  rw [fibPermCount_eq]
  simpa [M4_eq] using FibSumPerm.hajnal_conjecture_1_M4 k hk

theorem M4_eq_w (n : ℕ) (hn : 1 ≤ n) : M4 (n + 1) = w n := by
  rw [M4_eq, w_eq]
  exact FibSumPerm.M4_eq_w n hn

theorem extension_count_ge (k s : ℕ) (hs : IsFib s) (hks : k < s) (hs2k : s ≤ 2 * k) :
    fibPermCount (s - k - 1) ≤ fibPermCount k := by
  rw [fibPermCount_eq, fibPermCount_eq]
  exact FibSumPerm.extension_count_ge hs hks hs2k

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
  rw [fibPermCount_eq] at huniq ⊢
  exact FibSumPerm.step_lemma hj hGk hkFG ht ht1 hHt htG huniq hnoI

theorem layman_unique_strong (n : ℕ) (hn : 1 ≤ n) :
    fibPermCount (w n) = 1 ∧
      ∀ p : Equiv.Perm (Fin (w n)), IsValidFibPerm (w n) p →
        ∀ i : Fin (w n), (i.1 + 1) + ((p i).1 + 1) ≠ Nat.fib (n + 1) := by
  rw [w_eq, fibPermCount_eq]
  exact FibSumPerm.layman_unique_strong n hn

theorem layman_unique_if (n : ℕ) (hn : 1 ≤ n) : fibPermCount (w n) = 1 := by
  rw [fibPermCount_eq, w_eq]
  exact FibSumPerm.layman_unique_if n hn

theorem w_eq_floor_fib_div_sqrt5 (n : ℕ) (hn : 1 ≤ n) :
    (w n : ℤ) = ⌊(Nat.fib (n + 3) : ℝ) / Real.sqrt 5⌋ := by
  rw [w_eq]
  exact FibSumPerm.w_eq_floor_fib_div_sqrt5 n hn

end FibSumPermChallenge
