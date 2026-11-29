/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FibSumPerm.SequenceFormulas
public import Mathlib.Data.Finset.Interval

import Mathlib.Tactic

/-!
# Explicit Structure of Unique Permutations `π_n`, Involution Parity, and Counting Lower Bounds

Unconditional Lean 4 formalization deepening `FibSumPerm` beyond the uniqueness
characterization `hajnal_conjecture_1`:

1. **General Involution Parity Lemma**: for any finite type with an involutive map,
   `card α - card (fixed points)` is even (so `card α ≡ card (fixed points) (mod 2)`).
2. **Explicit Structure of the Unique Permutation `π_n` on `[w n]`**:
   - Every unique valid permutation is an involution (`isValidFibPerm_symm_eq_of_unique`).
   - Explicit recursive block-reversal construction `uniqueFibPerm n : Equiv.Perm (Fin (w n))`
     proved valid, involutive, and equal to every valid permutation on `[w n]`.
   - Exact pair-sum spectrum of `uniqueFibPerm n`: precisely
     `{Nat.fib m | 3 ≤ m ≤ n + 2 ∧ m % 2 = n % 2}` (generalizing the forbidden-sum
     invariant to every opposite-parity Fibonacci index).
   - Exact fixed-point count closed form (`uniqueFibPerm_fixedPointCount`):
     `if n % 2 = 1 then (n + 5) / 6 else (n + 2) / 6`, satisfying period-6 increment `+1`,
     and exact 2-cycle parity (`Even (w n - fixedPointCount (uniqueFibPerm n))`).
3. **Counting Theorems Beyond `a(k) = 1`**:
   - **Involution Parity Theorem**: `fibPermCount k % 2 = fibInvolCount k % 2` and
     `Even (fibPermCount k - fibInvolCount k)` for all `k : ℕ`.
   - **Sun (2021) Corollary 1.1**: every `k : ℕ` admits a valid Fibonacci-sum *involution*
     (`1 ≤ fibInvolCount k`).
   - **General Disjoint Multi-Fibonacci Extension Sum Lower Bound**:
     `∑ s ∈ (Finset.Ioc k (2 * k)).filter IsFib, fibPermCount (s - k - 1) ≤ fibPermCount k`
     (and the exact same sum bound for `fibInvolCount k`, plus the two-Fibonacci specialization).
   - **Unconditional Exponential Lower Bounds at Fibonacci Peaks `k = F_j - 1` (`j ≥ 5`)**:
     `2 ^ (Nat.fib (j - 2) - 1) ≤ fibPermCount (Nat.fib j - 1)` and
     `2 ^ (Nat.fib (j - 2) / 2) ≤ fibInvolCount (Nat.fib j - 1)`.
-/

@[expose] public section

namespace FibSumPerm

/-! ### 1. General Finite Involution Parity Lemma -/

/-- For any finite set `s` closed under an involution `f`, the number of non-fixed elements
`s.card - (s.filter (fun x => f x = x)).card` is even. -/
theorem even_card_sub_fixed_finset {α : Type*} [DecidableEq α]
    (f : α → α) (hf : ∀ x, f (f x) = x) (s : Finset α)
    (hs : ∀ x ∈ s, f x ∈ s) :
    Even (s.card - (s.filter (fun x => f x = x)).card) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [← hn]
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_cases hfx : f x = x
      · let s' := s.erase x
        have hs' : ∀ y ∈ s', f y ∈ s' := by
          intro y hy
          rw [Finset.mem_erase] at hy ⊢
          refine ⟨?_, hs y hy.2⟩
          intro hfy
          apply hy.1
          have := congrArg f hfy
          rw [hf, hfx] at this
          exact this
        have hcard_s' : s'.card + 1 = s.card := Finset.card_erase_add_one hx
        have hfix : (s.filter (fun y => f y = y)) =
            insert x (s'.filter (fun y => f y = y)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, s']
          constructor
          · rintro ⟨hys, hfy⟩
            by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨⟨hyx, hys⟩, hfy⟩
          · rintro (rfl | ⟨⟨_, hys⟩, hfy⟩)
            · exact ⟨hx, hfx⟩
            · exact ⟨hys, hfy⟩
        have hx_not_mem : x ∉ s'.filter (fun y => f y = y) := by
          simp [s']
        have hfix_card : (s.filter (fun y => f y = y)).card =
            (s'.filter (fun y => f y = y)).card + 1 := by
          rw [hfix, Finset.card_insert_of_notMem hx_not_mem]
        have hih := ih s'.card (by omega) s' hs' rfl
        have hsub : s.card - (s.filter (fun y => f y = y)).card =
            s'.card - (s'.filter (fun y => f y = y)).card := by omega
        rwa [hsub]
      · let s1 := s.erase x
        let s' := s1.erase (f x)
        have hfx_mem_s1 : f x ∈ s1 := Finset.mem_erase.mpr ⟨hfx, hs x hx⟩
        have hs' : ∀ y ∈ s', f y ∈ s' := by
          intro y hy
          simp only [s', s1, Finset.mem_erase] at hy ⊢
          refine ⟨?_, ?_, hs y hy.2.2⟩
          · intro hfy
            apply hy.2.1
            have := congrArg f hfy
            rw [hf, hf] at this
            exact this
          · intro hfy
            apply hy.1
            have := congrArg f hfy
            rw [hf] at this
            exact this
        have hcard_s1 : s1.card + 1 = s.card := Finset.card_erase_add_one hx
        have hcard_s' : s'.card + 1 = s1.card := Finset.card_erase_add_one hfx_mem_s1
        have hfix_eq : s.filter (fun y => f y = y) = s'.filter (fun y => f y = y) := by
          ext y
          simp only [s', s1, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hys, hfy⟩
            refine ⟨⟨?_, ?_, hys⟩, hfy⟩
            · intro hyfx
              rw [hyfx, hf] at hfy
              exact hfx hfy.symm
            · intro hyx
              rw [hyx] at hfy
              exact hfx hfy
          · rintro ⟨⟨_, _, hys⟩, hfy⟩
            exact ⟨hys, hfy⟩
        have hih := ih s'.card (by omega) s' hs' rfl
        have hle : (s'.filter (fun y => f y = y)).card ≤ s'.card :=
          Finset.card_filter_le _ _
        have hsub : s.card - (s.filter (fun y => f y = y)).card =
            (s'.card - (s'.filter (fun y => f y = y)).card) + 2 := by
          rw [hfix_eq]
          omega
        rw [hsub]
        rcases hih with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩

/-- On any finite type `α` with an involution `f`, `Fintype.card α - Fintype.card {x // f x = x}`
is even. -/
theorem even_card_sub_fixed_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : ∀ x, f (f x) = x) :
    Even (Fintype.card α - Fintype.card { x : α // f x = x }) := by
  have h := even_card_sub_fixed_finset f hf Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ← Fintype.card_subtype] at h
  exact h

/-- Parity consequence: `Fintype.card α % 2 = Fintype.card {x // f x = x} % 2` for any
involution `f` on a finite type `α`. -/
theorem card_mod_two_eq_fixed_mod_two_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : ∀ x, f (f x) = x) :
    Fintype.card α % 2 = Fintype.card { x : α // f x = x } % 2 := by
  have heven := even_card_sub_fixed_of_involutive f hf
  have hle : Fintype.card { x : α // f x = x } ≤ Fintype.card α := Fintype.card_subtype_le _
  rcases heven with ⟨r, hr⟩
  omega

/-! ### 2. Involution Theorem and Explicit Recursive Construction of `π_n` -/

/-- **Uniqueness implies Involution**: if `fibPermCount k = 1`, then the unique valid
Fibonacci-sum permutation `p` satisfies `p.symm = p`. -/
theorem isValidFibPerm_symm_eq_of_unique {k : ℕ} (huniq : fibPermCount k = 1)
    {p : Equiv.Perm (Fin k)} (hp : IsValidFibPerm k p) : p.symm = p := by
  unfold fibPermCount at huniq
  rw [Fintype.card_eq_one_iff] at huniq
  obtain ⟨⟨p₀, _⟩, hp₀⟩ := huniq
  have h1 : (⟨p, hp⟩ : { q : Equiv.Perm (Fin k) // IsValidFibPerm k q }) = ⟨p₀, _⟩ := hp₀ _
  have h2 : (⟨p.symm, hp.symm⟩ : { q : Equiv.Perm (Fin k) // IsValidFibPerm k q }) = ⟨p₀, _⟩ :=
    hp₀ _
  exact congrArg Subtype.val (h2.trans h1.symm)

/-- Pointwise involution form of `isValidFibPerm_symm_eq_of_unique`: `p (p i) = i`. -/
theorem isValidFibPerm_involutive_of_unique {k : ℕ} (huniq : fibPermCount k = 1)
    {p : Equiv.Perm (Fin k)} (hp : IsValidFibPerm k p) (i : Fin k) :
    p (p i) = i := by
  have hsym := isValidFibPerm_symm_eq_of_unique huniq hp
  calc
    p (p i) = p.symm (p i) := by rw [hsym]
    _ = i := Equiv.symm_apply_apply p i

/-- Cast a permutation along a `ℕ`-equality `a = b` preserving underlying `Fin` values. -/
def castPerm {a b : ℕ} (h : a = b) (q : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  Equiv.permCongr (finCongr h) q

/-- Value-preservation lemma for `castPerm`. -/
theorem castPerm_val {a b : ℕ} (h : a = b) (q : Equiv.Perm (Fin a)) (i : Fin b) :
    (castPerm h q i).1 = (q ⟨i.1, h ▸ i.2⟩).1 := by
  subst h
  rfl

/-- `castPerm` commutes with `.symm`. -/
theorem castPerm_symm {a b : ℕ} (h : a = b) (q : Equiv.Perm (Fin a)) :
    (castPerm h q).symm = castPerm h q.symm := by
  subst h
  rfl

/-- `castPerm` preserves `IsValidFibPerm`. -/
theorem castPerm_valid {a b : ℕ} (h : a = b) {q : Equiv.Perm (Fin a)}
    (hq : IsValidFibPerm a q) : IsValidFibPerm b (castPerm h q) := by
  subst h
  exact hq

/-- `extendPerm` commutes with `.symm`. -/
theorem extendPerm_symm (k s : ℕ) (hks : k < s) (hs2k : s ≤ 2 * k)
    (q : Equiv.Perm (Fin (s - k - 1))) :
    (extendPerm k s hks hs2k q).symm = extendPerm k s hks hs2k q.symm := by
  ext i
  rfl

/-- **Explicit recursive block-reversal permutation `π_n`** on `Fin (w n)`:
`π_0 = 1`, `π_1 = 1`, and `π_{n + 2}` extends `π_n` by reversing `[w n + 1, w (n + 2)]`
with Fibonacci sum `F_{n + 4}`. -/
def uniqueFibPerm : (n : ℕ) → Equiv.Perm (Fin (w n))
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    extendPerm (w (n + 2)) (Nat.fib (n + 4))
      (by have h := w_add_w_add_one n; omega)
      (by
        have hb := (w_bounds (n + 2) (by omega)).2.2.1
        simpa [Nat.add_assoc, Nat.reduceAdd] using hb)
      (castPerm (by have h := w_add_w_add_one n; omega) (uniqueFibPerm n))

/-- `uniqueFibPerm n` is a valid Fibonacci-sum permutation for every `n : ℕ`. -/
theorem uniqueFibPerm_valid (n : ℕ) : IsValidFibPerm (w n) (uniqueFibPerm n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => intro i; exact Fin.elim0 i
    | 1 => intro i; fin_cases i; decide
    | m + 2 =>
      unfold uniqueFibPerm
      exact extendPerm_valid (isFib_fib (by omega)) _ _
        (castPerm_valid _ (ih m (by omega)))

/-- For every `n ≥ 1`, every valid Fibonacci-sum permutation of `[w n]` equals `uniqueFibPerm n`. -/
theorem uniqueFibPerm_eq_of_valid {n : ℕ} (hn : 1 ≤ n)
    {p : Equiv.Perm (Fin (w n))} (hp : IsValidFibPerm (w n) p) :
    p = uniqueFibPerm n := by
  have huniq := layman_unique_if n hn
  unfold fibPermCount at huniq
  rw [Fintype.card_eq_one_iff] at huniq
  obtain ⟨⟨p₀, _⟩, hp₀⟩ := huniq
  have h1 : (⟨p, hp⟩ : { q : Equiv.Perm (Fin (w n)) // IsValidFibPerm (w n) q }) = ⟨p₀, _⟩ :=
    hp₀ _
  have h2 : (⟨uniqueFibPerm n, uniqueFibPerm_valid n⟩ :
      { q : Equiv.Perm (Fin (w n)) // IsValidFibPerm (w n) q }) = ⟨p₀, _⟩ := hp₀ _
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- `uniqueFibPerm n` is an involution (`(uniqueFibPerm n).symm = uniqueFibPerm n`) for all `n`. -/
theorem uniqueFibPerm_symm (n : ℕ) : (uniqueFibPerm n).symm = uniqueFibPerm n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold uniqueFibPerm
      rw [extendPerm_symm, castPerm_symm, ih m (by omega)]

/-- Pointwise involution property of `uniqueFibPerm n`. -/
theorem uniqueFibPerm_involutive (n : ℕ) (i : Fin (w n)) :
    uniqueFibPerm n (uniqueFibPerm n i) = i := by
  calc
    uniqueFibPerm n (uniqueFibPerm n i) = (uniqueFibPerm n).symm (uniqueFibPerm n i) := by
      rw [uniqueFibPerm_symm n]
    _ = i := Equiv.symm_apply_apply (uniqueFibPerm n) i

/-! ### 3. Exact Pair-Sum Spectrum of `uniqueFibPerm n` -/

/-- Value of `uniqueFibPerm (n + 2)` on an index `i < w n`. -/
theorem uniqueFibPerm_step_low (n : ℕ) (i : Fin (w (n + 2))) (hi : i.1 < w n) :
    (uniqueFibPerm (n + 2) i).1 = (uniqueFibPerm n ⟨i.1, hi⟩).1 := by
  have hrec := w_add_w_add_one n
  have hcond : i.1 < Nat.fib (n + 4) - w (n + 2) - 1 := by omega
  have hks : w (n + 2) < Nat.fib (n + 4) := by omega
  have hs2k : Nat.fib (n + 4) ≤ 2 * w (n + 2) := by
    have hb := (w_bounds (n + 2) (by omega)).2.2.1
    simpa [Nat.add_assoc, Nat.reduceAdd] using hb
  have hcast : w n = Nat.fib (n + 4) - w (n + 2) - 1 := by omega
  change (extendPermFun (w (n + 2)) (Nat.fib (n + 4)) hks hs2k
    (castPerm hcast (uniqueFibPerm n)) i).1 = _
  dsimp only [extendPermFun]
  simp only [hcond, ↓reduceDIte]
  exact castPerm_val hcast (uniqueFibPerm n) ⟨i.1, hcond⟩

/-- Value of `uniqueFibPerm (n + 2)` on an index `w n ≤ i`. -/
theorem uniqueFibPerm_step_high (n : ℕ) (i : Fin (w (n + 2))) (hi : ¬ i.1 < w n) :
    (uniqueFibPerm (n + 2) i).1 = Nat.fib (n + 4) - 2 - i.1 := by
  have hrec := w_add_w_add_one n
  have hcond : ¬ i.1 < Nat.fib (n + 4) - w (n + 2) - 1 := by omega
  have hks : w (n + 2) < Nat.fib (n + 4) := by omega
  have hs2k : Nat.fib (n + 4) ≤ 2 * w (n + 2) := by
    have hb := (w_bounds (n + 2) (by omega)).2.2.1
    simpa [Nat.add_assoc, Nat.reduceAdd] using hb
  have hcast : w n = Nat.fib (n + 4) - w (n + 2) - 1 := by omega
  change (extendPermFun (w (n + 2)) (Nat.fib (n + 4)) hks hs2k
    (castPerm hcast (uniqueFibPerm n)) i).1 = _
  dsimp only [extendPermFun]
  simp only [hcond, ↓reduceDIte]

/-- Every pair sum of `uniqueFibPerm n` (`n ≥ 1`) is a Fibonacci number `F_m` with
`3 ≤ m ≤ n + 2` and `m ≡ n (mod 2)`. -/
theorem uniqueFibPerm_sum_mem (n : ℕ) (hn : 1 ≤ n) (i : Fin (w n)) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ n + 2 ∧ m % 2 = n % 2 ∧
      (i.1 + 1) + ((uniqueFibPerm n i).1 + 1) = Nat.fib m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      fin_cases i
      refine ⟨3, by omega, by omega, by omega, ?_⟩
      decide
    | 2 =>
      refine ⟨4, by omega, by omega, by omega, ?_⟩
      fin_cases i <;> decide
    | k + 3 =>
      by_cases hi : i.1 < w (k + 1)
      · rw [uniqueFibPerm_step_low (k + 1) i hi]
        obtain ⟨m, hm3, hmn, hpar, hsum⟩ := ih (k + 1) (by omega) (by omega) ⟨i.1, hi⟩
        exact ⟨m, hm3, by omega, by omega, hsum⟩
      · refine ⟨k + 5, by omega, by omega, by omega, ?_⟩
        rw [uniqueFibPerm_step_high (k + 1) i hi]
        have hi_lt : i.1 < w (k + 3) := i.2
        have hb := w_bounds (k + 3) (by omega)
        simp only [Nat.add_assoc, Nat.reduceAdd] at hb ⊢
        omega

/-- Conversely, every Fibonacci number `F_m` with `3 ≤ m ≤ n + 2` and `m ≡ n (mod 2)`
is achieved as a pair sum of `uniqueFibPerm n`. -/
theorem uniqueFibPerm_sum_achieved (n m : ℕ) (hm3 : 3 ≤ m) (hmn : m ≤ n + 2)
    (hpar : m % 2 = n % 2) :
    ∃ i : Fin (w n), (i.1 + 1) + ((uniqueFibPerm n i).1 + 1) = Nat.fib m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have hm_eq : m = 3 := by omega
      subst hm_eq
      exact ⟨⟨0, by decide⟩, by decide⟩
    | 2 =>
      have hm_eq : m = 4 := by omega
      subst hm_eq
      exact ⟨⟨0, by decide⟩, by decide⟩
    | k + 3 =>
      have hb1 := w_bounds (k + 1) (by omega)
      have hb3 := w_bounds (k + 3) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hb1 hb3
      have hlt_fib : Nat.fib (k + 3) < Nat.fib (k + 4) :=
        fib_strictMono_from_two (by omega) (by omega)
      have hw_lt : w (k + 1) < w (k + 3) := by omega
      by_cases htop : m = k + 5
      · subst htop
        have hw_pos : 1 ≤ w (k + 3) := by
          have := fib_pos_of_pos (show 1 ≤ k + 4 by omega)
          omega
        let idx : Fin (w (k + 1 + 2)) := ⟨w (k + 3) - 1, by change w (k + 3) - 1 < w (k + 3); omega⟩
        refine ⟨idx, ?_⟩
        have htop_idx : ¬ (idx.1 < w (k + 1)) := by dsimp only [idx]; omega
        have hstep := uniqueFibPerm_step_high (k + 1) idx htop_idx
        rw [hstep]
        dsimp only [idx]
        simp only [Nat.add_assoc, Nat.reduceAdd]
        omega
      · obtain ⟨i₀, hi₀⟩ := ih (k + 1) (by omega) (by omega) (by omega)
        have hi₀_lt : i₀.1 < w (k + 3) := by omega
        refine ⟨⟨i₀.1, hi₀_lt⟩, ?_⟩
        rw [uniqueFibPerm_step_low (k + 1) ⟨i₀.1, hi₀_lt⟩ i₀.2]
        exact hi₀

/-- No pair sum of `uniqueFibPerm n` (`n ≥ 1`) equals `Nat.fib m` for any `m ≥ 2`
with `m % 2 ≠ n % 2` (generalizing the forbidden-sum invariant `≠ F_{n + 1}`). -/
theorem uniqueFibPerm_no_opp_parity_sum (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hpar : m % 2 ≠ n % 2) (i : Fin (w n)) :
    (i.1 + 1) + ((uniqueFibPerm n i).1 + 1) ≠ Nat.fib m := by
  intro heq
  obtain ⟨r, hr3, _, hrpar, hrsum⟩ := uniqueFibPerm_sum_mem n hn i
  have hfib_eq : Nat.fib r = Nat.fib m := hrsum.symm.trans heq
  have hrm : r = m := by
    rcases lt_trichotomy r m with hlt | hEq | hgt
    · have := fib_strictMono_from_two (by omega) hlt
      omega
    · exact hEq
    · have := fib_strictMono_from_two hm hgt
      omega
  omega

/-! ### 4. Exact Fixed-Point Count and 2-Cycle Parity of `uniqueFibPerm n` -/

/-- Classical divisibility: `Nat.fib m` is even if and only if `3 ∣ m`. -/
theorem fib_even_iff_three_dvd (m : ℕ) : Even (Nat.fib m) ↔ 3 ∣ m := by
  have hmod : ∀ k, Nat.fib k % 2 = if 3 ∣ k then 0 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | r + 3 =>
        have hf2 : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := fib_step r
        have hf3 : Nat.fib (r + 3) = Nat.fib (r + 2) + Nat.fib (r + 1) := fib_step (r + 1)
        have h1 := ih (r + 1) (by omega)
        have h0 := ih r (by omega)
        by_cases hd0 : 3 ∣ r
        · have hd3 : 3 ∣ (r + 3) := by omega
          have hnd1 : ¬ (3 ∣ (r + 1)) := by omega
          simp only [hd0, hd3, hnd1, ↓reduceIte] at h0 h1 ⊢
          omega
        · have hnd3 : ¬ (3 ∣ (r + 3)) := by omega
          by_cases hd1 : 3 ∣ (r + 1)
          · simp only [hd0, hd1, hnd3, ↓reduceIte] at h0 h1 ⊢
            omega
          · simp only [hd0, hd1, hnd3, ↓reduceIte] at h0 h1 ⊢
            omega
  rw [Nat.even_iff, hmod m]
  split_ifs with h <;> simp [h]

/-- Number of fixed points of a permutation `p` of `Fin k`. -/
def fixedPointCount {k : ℕ} (p : Equiv.Perm (Fin k)) : ℕ :=
  Fintype.card { i : Fin k // p i = i }

/-- `castPerm` preserves `fixedPointCount`. -/
theorem fixedPointCount_castPerm {a b : ℕ} (h : a = b) (q : Equiv.Perm (Fin a)) :
    fixedPointCount (castPerm h q) = fixedPointCount q := by
  subst h
  rfl

/-- Fixed-point count of `extendPerm`: reversing `[s - k, k]` with sum `s` adds `1`
fixed point (namely `s / 2`) if `s` is even, and `0` if `s` is odd. -/
theorem fixedPointCount_extendPerm {k s : ℕ} (hks : k < s) (hs2k : s ≤ 2 * k)
    (q : Equiv.Perm (Fin (s - k - 1))) :
    fixedPointCount (extendPerm k s hks hs2k q) =
      fixedPointCount q + if Even s then 1 else 0 := by
  unfold fixedPointCount
  rw [Fintype.card_subtype, Fintype.card_subtype]
  let p := extendPerm k s hks hs2k q
  let fixAll : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p i = i)
  let lowSet : Finset (Fin k) := fixAll.filter (fun i => i.1 < s - k - 1)
  let highSet : Finset (Fin k) := fixAll.filter (fun i => ¬ i.1 < s - k - 1)
  have hdisj : Disjoint lowSet highSet := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
  have hunion : lowSet ∪ highSet = fixAll := by
    ext i
    simp only [lowSet, highSet, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : fixAll.card = lowSet.card + highSet.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change fixAll.card = _
  rw [hsplit]
  -- Low fixed points biject with fixed points of `q`.
  have hlow : lowSet.card = (Finset.univ.filter (fun a : Fin (s - k - 1) => q a = a)).card := by
    refine Finset.card_bij
      (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi
      simp only [lowSet, fixAll, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hval := congrArg Fin.val hi.1
      dsimp only [p, extendPerm, extendPermFun, Equiv.coe_fn_mk] at hval
      simp only [hi.2, ↓reduceDIte] at hval
      ext
      exact hval
    · intro i₁ _ i₂ _ h
      ext
      exact congrArg (fun a : Fin (s - k - 1) => a.1) h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨⟨a.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [lowSet, fixAll, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, a.2⟩
      ext
      dsimp only [p, extendPerm, extendPermFun, Equiv.coe_fn_mk]
      simp only [a.2, ↓reduceDIte]
      exact congrArg Fin.val ha
  -- High fixed points: `{⟨s / 2 - 1, _⟩}` if `Even s`, empty if `¬ Even s`.
  have hhigh : highSet.card = if Even s then 1 else 0 := by
    by_cases heven : Even s
    · simp only [heven, ↓reduceIte]
      rcases heven with ⟨r, hr⟩
      have hr_pos : 1 ≤ r := by omega
      have hr_lt : r - 1 < k := by omega
      let mid : Fin k := ⟨r - 1, hr_lt⟩
      have hset : highSet = {mid} := by
        ext i
        simp only [highSet, fixAll, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hpi, hnot⟩
          have hval := congrArg Fin.val hpi
          dsimp only [p, extendPerm, extendPermFun, Equiv.coe_fn_mk] at hval
          simp only [hnot, ↓reduceDIte] at hval
          ext
          dsimp only [mid]
          omega
        · rintro rfl
          have hnot : ¬ (mid.1 < s - k - 1) := by dsimp only [mid]; omega
          refine ⟨?_, hnot⟩
          ext
          dsimp only [p, extendPerm, extendPermFun, Equiv.coe_fn_mk]
          simp only [hnot, ↓reduceDIte]
          dsimp only [mid]
          omega
      rw [hset, Finset.card_singleton]
    · simp only [heven, ↓reduceIte]
      have hset : highSet = ∅ := by
        ext i
        simp only [highSet, fixAll, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨hpi, hnot⟩
        have hval := congrArg Fin.val hpi
        dsimp only [p, extendPerm, extendPermFun, Equiv.coe_fn_mk] at hval
        simp only [hnot, ↓reduceDIte] at hval
        apply heven
        exact ⟨i.1 + 1, by omega⟩
      rw [hset, Finset.card_empty]
  rw [hlow, hhigh]

/-- Step recurrence for the fixed-point count of `uniqueFibPerm`:
`fix(π_{n + 2}) = fix(π_n) + [3 ∣ (n + 4)]`. -/
theorem uniqueFibPerm_fixedPointCount_step (n : ℕ) :
    fixedPointCount (uniqueFibPerm (n + 2)) =
      fixedPointCount (uniqueFibPerm n) + if 3 ∣ (n + 4) then 1 else 0 := by
  change fixedPointCount (extendPerm (w (n + 2)) (Nat.fib (n + 4)) _ _
    (castPerm _ (uniqueFibPerm n))) = _
  rw [fixedPointCount_extendPerm, fixedPointCount_castPerm]
  simp only [fib_even_iff_three_dvd]

/-- **Exact Closed Form for Fixed Points of `π_n`** (`n ≥ 1`):
`fixedPointCount (uniqueFibPerm n) = if n % 2 = 1 then (n + 5) / 6 else (n + 2) / 6`. -/
theorem uniqueFibPerm_fixedPointCount (n : ℕ) (hn : 1 ≤ n) :
    fixedPointCount (uniqueFibPerm n) =
      if n % 2 = 1 then (n + 5) / 6 else (n + 2) / 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have h1 : fixedPointCount (uniqueFibPerm 1) = 1 := by
        unfold fixedPointCount uniqueFibPerm
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨⟨0, by decide⟩, rfl⟩, ?_⟩
        rintro ⟨i, _⟩
        ext
        fin_cases i
        rfl
      rw [h1]
      decide
    | 2 =>
      have h2 : fixedPointCount (uniqueFibPerm 2) = 0 := by
        unfold fixedPointCount
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨i, hi⟩ => ?_⟩
        have hval := congrArg Fin.val hi
        fin_cases i
        · exact (by decide : (uniqueFibPerm 2 ⟨0, by decide⟩).1 ≠ 0) hval
        · exact (by decide : (uniqueFibPerm 2 ⟨1, by decide⟩).1 ≠ 1) hval
      rw [h2]
      decide
    | m + 3 =>
      rw [uniqueFibPerm_fixedPointCount_step (m + 1), ih (m + 1) (by omega) (by omega)]
      have hmod : (m + 3) % 2 = (m + 1) % 2 := by omega
      rw [hmod]
      have hdvd : (3 ∣ m + 5) ↔ (m + 5) % 3 = 0 := Nat.dvd_iff_mod_eq_zero
      have h6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases h6 with h0 | h1 | h2 | h3 | h4 | h5 <;>
        by_cases hpar : (m + 1) % 2 = 1 <;>
        by_cases hd : 3 ∣ (m + 5) <;>
        simp only [hpar, hd, ↓reduceIte] <;>
        omega

/-- Exact period-6 increment:
`fixedPointCount (uniqueFibPerm (n + 6)) = fixedPointCount (uniqueFibPerm n) + 1`. -/
theorem uniqueFibPerm_fixedPointCount_add_six (n : ℕ) (hn : 1 ≤ n) :
    fixedPointCount (uniqueFibPerm (n + 6)) = fixedPointCount (uniqueFibPerm n) + 1 := by
  rw [uniqueFibPerm_fixedPointCount (n + 6) (by omega), uniqueFibPerm_fixedPointCount n hn]
  have hmod : (n + 6) % 2 = n % 2 := by omega
  rw [hmod]
  split_ifs <;> omega

/-- The non-fixed elements of `uniqueFibPerm n` decompose into `(w n - fix(π_n)) / 2`
disjoint 2-cycles (`w n - fixedPointCount (uniqueFibPerm n)` is even). -/
theorem even_w_sub_uniqueFibPerm_fixedPointCount (n : ℕ) :
    Even (w n - fixedPointCount (uniqueFibPerm n)) := by
  have h := even_card_sub_fixed_of_involutive (uniqueFibPerm n) (uniqueFibPerm_involutive n)
  simpa [fixedPointCount] using h

/-! ### 5. Involution Parity Theorem & Sun's Involution Existence (Corollary 1.1) -/

/-- Number of valid Fibonacci-sum *involutions* (`p.symm = p`) of `{1, ..., k}`. -/
def fibInvolCount (k : ℕ) : ℕ :=
  Fintype.card { p : Equiv.Perm (Fin k) // IsValidFibPerm k p ∧ p.symm = p }

/-- `fibInvolCount k ≤ fibPermCount k` for all `k : ℕ`. -/
theorem fibInvolCount_le_fibPermCount (k : ℕ) : fibInvolCount k ≤ fibPermCount k := by
  unfold fibInvolCount fibPermCount
  refine Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1⟩) ?_
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : { p : Equiv.Perm (Fin k) // IsValidFibPerm k p } => z.1) h

/-- **Exact Involution Parity Theorem**: for every `k : ℕ`,
`fibPermCount k - fibInvolCount k` is even (non-involutions pair up via `p ↦ p.symm`). -/
theorem even_fibPermCount_sub_fibInvolCount (k : ℕ) :
    Even (fibPermCount k - fibInvolCount k) := by
  let V := { p : Equiv.Perm (Fin k) // IsValidFibPerm k p }
  let invMap : V → V := fun x => ⟨x.1.symm, x.2.symm⟩
  have hinv : ∀ x : V, invMap (invMap x) = x := by
    intro x
    apply Subtype.ext
    exact Equiv.symm_symm x.1
  have heven := even_card_sub_fixed_of_involutive invMap hinv
  have hcard_fix : Fintype.card { x : V // invMap x = x } = fibInvolCount k := by
    unfold fibInvolCount
    refine Fintype.card_congr
      { toFun := fun ⟨⟨p, hp⟩, hfix⟩ => ⟨p, hp, congrArg Subtype.val hfix⟩
        invFun := fun ⟨p, hp, hsym⟩ => ⟨⟨p, hp⟩, Subtype.ext hsym⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [hcard_fix] at heven
  exact heven

/-- **Involution Parity Congruence**: `fibPermCount k % 2 = fibInvolCount k % 2` for all `k`. -/
theorem fibPermCount_mod_two_eq_fibInvolCount (k : ℕ) :
    fibPermCount k % 2 = fibInvolCount k % 2 := by
  have heven := even_fibPermCount_sub_fibInvolCount k
  have hle := fibInvolCount_le_fibPermCount k
  rcases heven with ⟨r, hr⟩
  omega

/-- Extension lower bound for valid involutions: `fibInvolCount (s - k - 1) ≤ fibInvolCount k`. -/
theorem extension_invol_count_ge {k s : ℕ} (hs : IsFib s) (hks : k < s) (hs2k : s ≤ 2 * k) :
    fibInvolCount (s - k - 1) ≤ fibInvolCount k := by
  unfold fibInvolCount
  refine Fintype.card_le_of_injective
    (fun q => ⟨extendPerm k s hks hs2k q.1,
      extendPerm_valid hs hks hs2k q.2.1,
      by rw [extendPerm_symm, q.2.2]⟩) ?_
  intro q₁ q₂ h
  apply Subtype.ext
  exact extendPerm_injective k s hks hs2k (congrArg Subtype.val h)

/-- For `k = 0`, `fibInvolCount 0 = 1`. -/
theorem fibInvolCount_zero : fibInvolCount 0 = 1 := by
  unfold fibInvolCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨1, fun i => Fin.elim0 i, rfl⟩, ?_⟩
  rintro ⟨p, _, _⟩
  apply Subtype.ext
  ext i
  exact Fin.elim0 i

/-- **Sun (2021) Corollary 1.1**: every `k : ℕ` admits at least one valid Fibonacci-sum
*involution* (`1 ≤ fibInvolCount k`). -/
theorem fibInvolCount_pos (k : ℕ) : 1 ≤ fibInvolCount k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [fibInvolCount_zero]
    | m + 1 =>
      obtain ⟨j, hj3, hFj_le, h2k_lt⟩ := exists_fib_scale (show 1 ≤ m + 1 by omega)
      have hstep : Nat.fib (j + 1) = Nat.fib j + Nat.fib (j - 1) := by
        have := fib_step (j - 1)
        have h1 : j - 1 + 2 = j + 1 := by omega
        have h2 : j - 1 + 1 = j := by omega
        rw [h1, h2] at this
        exact this
      have hlt_prev : Nat.fib (j - 1) < Nat.fib j :=
        fib_strictMono_from_two (by omega) (by omega)
      have hk_lt_Fj : m + 1 < Nat.fib j := by omega
      have ht_lt : Nat.fib j - (m + 1) - 1 < m + 1 := by omega
      have hih := ih (Nat.fib j - (m + 1) - 1) ht_lt
      have hext := extension_invol_count_ge (isFib_fib (by omega)) hk_lt_Fj hFj_le
      omega

/-! ### 6. General Disjoint Multi-Fibonacci Extension Sum Lower Bounds -/

/-- **General Disjoint Multi-Fibonacci Extension Sum Lower Bound**:
summing `fibPermCount (s - k - 1)` over ALL Fibonacci numbers `s ∈ (k, 2k]` yields a lower
bound on `fibPermCount k`, because extensions from distinct `s` disagree on `k - 1`. -/
theorem sum_fib_extensions_le (k : ℕ) :
    ((Finset.Ioc k (2 * k)).filter IsFib).sum (fun s => fibPermCount (s - k - 1)) ≤
      fibPermCount k := by
  let S := (Finset.Ioc k (2 * k)).filter IsFib
  let dom := Σ s : { s : ℕ // s ∈ S },
    { q : Equiv.Perm (Fin (s.1 - k - 1)) // IsValidFibPerm (s.1 - k - 1) q }
  have hcard_dom : Fintype.card dom = S.sum (fun s => fibPermCount (s - k - 1)) := by
    rw [Fintype.card_sigma]
    rw [← Finset.sum_coe_sort S (fun s => fibPermCount (s - k - 1))]
    rfl
  rw [← hcard_dom]
  unfold fibPermCount
  refine Fintype.card_le_of_injective
    (fun ⟨⟨s, hs⟩, ⟨q, hq⟩⟩ =>
      have hmem := Finset.mem_filter.mp hs
      have hIoc := Finset.mem_Ioc.mp hmem.1
      ⟨extendPerm k s hIoc.1 hIoc.2 q, extendPerm_valid hmem.2 hIoc.1 hIoc.2 hq⟩) ?_
  rintro ⟨⟨s₁, hs₁⟩, ⟨q₁, hq₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨q₂, hq₂⟩⟩ heq
  have hIoc₁ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs₁).1
  have hIoc₂ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs₂).1
  have hk_pos : 1 ≤ k := by omega
  have hlast := congrArg
    (fun x : { p : Equiv.Perm (Fin k) // IsValidFibPerm k p } => (x.1 ⟨k - 1, by omega⟩).1) heq
  rw [extendPerm_last k s₁ hIoc₁.1 hIoc₁.2 q₁,
      extendPerm_last k s₂ hIoc₂.1 hIoc₂.2 q₂] at hlast
  have hs_eq : s₁ = s₂ := by omega
  subst hs_eq
  have hq_eq : q₁ = q₂ := extendPerm_injective k s₁ hIoc₁.1 hIoc₁.2 (congrArg Subtype.val heq)
  subst hq_eq
  rfl

/-- **Two-Fibonacci Extension Sum Lower Bound**: whenever two distinct Fibonacci numbers
`s₁ < s₂` lie in `(k, 2k]`, `fibPermCount (s₁ - k - 1) + fibPermCount (s₂ - k - 1) ≤ fibPermCount k`. -/
theorem two_fibs_extension_sum_le {k s₁ s₂ : ℕ}
    (hs₁ : IsFib s₁) (hs₂ : IsFib s₂)
    (hk1 : k < s₁) (h12 : s₁ < s₂) (h2k : s₂ ≤ 2 * k) :
    fibPermCount (s₁ - k - 1) + fibPermCount (s₂ - k - 1) ≤ fibPermCount k := by
  let S := (Finset.Ioc k (2 * k)).filter IsFib
  have hmem₁ : s₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk1, by omega⟩, hs₁⟩
  have hmem₂ : s₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2k⟩, hs₂⟩
  have hsub : ({s₁, s₂} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem₁
    · exact hmem₂
  have hsum_le : ({s₁, s₂} : Finset ℕ).sum (fun s => fibPermCount (s - k - 1)) ≤
      S.sum (fun s => fibPermCount (s - k - 1)) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : s₁ ≠ s₂)] at hsum_le
  exact le_trans hsum_le (sum_fib_extensions_le k)

/-- **General Disjoint Multi-Fibonacci Extension Sum Lower Bound for Involutions**:
`∑ s ∈ (Finset.Ioc k (2 * k)).filter IsFib, fibInvolCount (s - k - 1) ≤ fibInvolCount k`. -/
theorem sum_fib_invol_extensions_le (k : ℕ) :
    ((Finset.Ioc k (2 * k)).filter IsFib).sum (fun s => fibInvolCount (s - k - 1)) ≤
      fibInvolCount k := by
  let S := (Finset.Ioc k (2 * k)).filter IsFib
  let dom := Σ s : { s : ℕ // s ∈ S },
    { q : Equiv.Perm (Fin (s.1 - k - 1)) // IsValidFibPerm (s.1 - k - 1) q ∧ q.symm = q }
  have hcard_dom : Fintype.card dom = S.sum (fun s => fibInvolCount (s - k - 1)) := by
    rw [Fintype.card_sigma]
    rw [← Finset.sum_coe_sort S (fun s => fibInvolCount (s - k - 1))]
    rfl
  rw [← hcard_dom]
  unfold fibInvolCount
  refine Fintype.card_le_of_injective
    (fun ⟨⟨s, hs⟩, ⟨q, hq, hsym⟩⟩ =>
      have hmem := Finset.mem_filter.mp hs
      have hIoc := Finset.mem_Ioc.mp hmem.1
      ⟨extendPerm k s hIoc.1 hIoc.2 q,
       extendPerm_valid hmem.2 hIoc.1 hIoc.2 hq,
       by rw [extendPerm_symm, hsym]⟩) ?_
  rintro ⟨⟨s₁, hs₁⟩, ⟨q₁, hq₁, hsym₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨q₂, hq₂, hsym₂⟩⟩ heq
  have hIoc₁ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs₁).1
  have hIoc₂ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs₂).1
  have hk_pos : 1 ≤ k := by omega
  have hlast := congrArg
    (fun x : { p : Equiv.Perm (Fin k) // IsValidFibPerm k p ∧ p.symm = p } =>
      (x.1 ⟨k - 1, by omega⟩).1) heq
  rw [extendPerm_last k s₁ hIoc₁.1 hIoc₁.2 q₁,
      extendPerm_last k s₂ hIoc₂.1 hIoc₂.2 q₂] at hlast
  have hs_eq : s₁ = s₂ := by omega
  subst hs_eq
  have hq_eq : q₁ = q₂ := extendPerm_injective k s₁ hIoc₁.1 hIoc₁.2 (congrArg Subtype.val heq)
  subst hq_eq
  rfl

/-! ### 7. Unconditional Exponential Lower Bounds along Fibonacci Peaks `k = F_j - 1` -/

/-- Helper Fibonacci relations at `j ≥ 5`: `F_j = F_{j-1} + F_{j-2}` and `F_{j+1} = F_j + F_{j-1}`. -/
private theorem peak_fib_rel (j : ℕ) (hj : 5 ≤ j) :
    Nat.fib j = Nat.fib (j - 1) + Nat.fib (j - 2) ∧
    Nat.fib (j + 1) = Nat.fib j + Nat.fib (j - 1) ∧
    2 ≤ Nat.fib (j - 2) ∧
    Nat.fib (j - 2) < Nat.fib (j - 1) ∧
    Nat.fib (j - 1) < Nat.fib j := by
  have h1 : Nat.fib j = Nat.fib (j - 1) + Nat.fib (j - 2) := by
    have := fib_step (j - 2)
    have ha : j - 2 + 2 = j := by omega
    have hb : j - 2 + 1 = j - 1 := by omega
    rw [ha, hb] at this
    exact this
  have h2 : Nat.fib (j + 1) = Nat.fib j + Nat.fib (j - 1) := by
    have := fib_step (j - 1)
    have ha : j - 1 + 2 = j + 1 := by omega
    have hb : j - 1 + 1 = j := by omega
    rw [ha, hb] at this
    exact this
  have h3 : 2 ≤ Nat.fib (j - 2) := by
    have : Nat.fib 3 = 2 := by decide
    have := Nat.fib_mono (show 3 ≤ j - 2 by omega)
    omega
  have h4 : Nat.fib (j - 2) < Nat.fib (j - 1) :=
    fib_strictMono_from_two (by omega) (by omega)
  have h5 : Nat.fib (j - 1) < Nat.fib j :=
    fib_strictMono_from_two (by omega) (by omega)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Underlying function for the independent detour-subset family on `Fin (F_j - 1)` (`j ≥ 5`).
Given `S ⊆ Fin (F_{j-2} - 1)`:
- On `L' = [1, F_{j-2} - 1]`: `y ↦ F_j - y` (detour into `T`, sum `F_j`) if `y ∈ S`,
  else `y ↦ F_{j-2} - y` (inside `L'`, sum `F_{j-2}`).
- On `V = [F_{j-2}, F_{j-1}]`: `v ↦ F_j - v` (inside `V`, sum `F_j`).
- On `T = [F_{j-1} + 1, F_j - 1]`, writing `u = F_{j-1} + y` (`y ∈ L'`):
  `u ↦ F_{j-2} - y` (return into `L'`, sum `F_j`) if `y ∈ S`,
  else `u ↦ F_j - y` (inside `T`, sum `F_{j+1}`). -/
def peakPermFun (j : ℕ) (hj : 5 ≤ j)
    (S : Finset (Fin (Nat.fib (j - 2) - 1)))
    (i : Fin (Nat.fib j - 1)) : Fin (Nat.fib j - 1) :=
  if hL : i.1 < Nat.fib (j - 2) - 1 then
    if ⟨i.1, hL⟩ ∈ S then
      ⟨Nat.fib j - 2 - i.1, by have := peak_fib_rel j hj; omega⟩
    else
      ⟨Nat.fib (j - 2) - 2 - i.1, by have := peak_fib_rel j hj; omega⟩
  else if hV : i.1 < Nat.fib (j - 1) then
    ⟨Nat.fib j - 2 - i.1, by have := peak_fib_rel j hj; omega⟩
  else
    let y : Fin (Nat.fib (j - 2) - 1) := ⟨i.1 - Nat.fib (j - 1), by have := peak_fib_rel j hj; omega⟩
    if y ∈ S then
      ⟨Nat.fib (j - 2) - 2 - y.1, by have := peak_fib_rel j hj; omega⟩
    else
      ⟨Nat.fib j - 2 - y.1, by have := peak_fib_rel j hj; omega⟩

/-- Inverse subset operator for `peakPermFun`: reflection under `z ↦ (m - 1) - z`. -/
def reflectFinset {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun z : Fin m => (⟨m - 1 - z.1, by omega⟩ : Fin m) ∈ S)

/-- `reflectFinset` is an involution on `Finset (Fin m)`. -/
theorem reflectFinset_involutive {m : ℕ} (S : Finset (Fin m)) :
    reflectFinset (reflectFinset S) = S := by
  ext z
  simp only [reflectFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (⟨m - 1 - (m - 1 - z.1), by omega⟩ : Fin m) = z := by
    ext; dsimp only; omega
  rw [heq]

/-- Left-inverse identity for `peakPermFun`:
`peakPermFun j hj (reflectFinset S) (peakPermFun j hj S i) = i`. -/
theorem peakPermFun_left_inv (j : ℕ) (hj : 5 ≤ j)
    (S : Finset (Fin (Nat.fib (j - 2) - 1))) (i : Fin (Nat.fib j - 1)) :
    peakPermFun j hj (reflectFinset S) (peakPermFun j hj S i) = i := by
  obtain ⟨hG, hF, hI2, hIH, hHG⟩ := peak_fib_rel j hj
  dsimp only [peakPermFun]
  by_cases hL : i.1 < Nat.fib (j - 2) - 1
  · simp only [hL, ↓reduceDIte]
    by_cases hS : (⟨i.1, hL⟩ : Fin (Nat.fib (j - 2) - 1)) ∈ S
    · simp only [hS, ↓reduceIte]
      have hnotL : ¬ (Nat.fib j - 2 - i.1 < Nat.fib (j - 2) - 1) := by omega
      have hnotV : ¬ (Nat.fib j - 2 - i.1 < Nat.fib (j - 1)) := by omega
      simp only [hnotL, hnotV, ↓reduceDIte]
      have hmemR : (⟨Nat.fib j - 2 - i.1 - Nat.fib (j - 1), by omega⟩ :
          Fin (Nat.fib (j - 2) - 1)) ∈ reflectFinset S := by
        simp only [reflectFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨Nat.fib (j - 2) - 1 - 1 - (Nat.fib j - 2 - i.1 - Nat.fib (j - 1)),
            by omega⟩ : Fin (Nat.fib (j - 2) - 1)) = ⟨i.1, hL⟩ := by
          ext; dsimp only; omega
        rw [heq]
        exact hS
      simp only [hmemR, ↓reduceIte]
      ext; dsimp only; omega
    · simp only [hS, ↓reduceIte]
      have hL' : Nat.fib (j - 2) - 2 - i.1 < Nat.fib (j - 2) - 1 := by omega
      simp only [hL', ↓reduceDIte]
      have hnotR : (⟨Nat.fib (j - 2) - 2 - i.1, hL'⟩ :
          Fin (Nat.fib (j - 2) - 1)) ∉ reflectFinset S := by
        simp only [reflectFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (⟨Nat.fib (j - 2) - 1 - 1 - (Nat.fib (j - 2) - 2 - i.1), by omega⟩ :
            Fin (Nat.fib (j - 2) - 1)) = ⟨i.1, hL⟩ := by
          ext; dsimp only; omega
        rw [heq]
        exact hS
      simp only [hnotR, ↓reduceIte]
      ext; dsimp only; omega
  · simp only [hL, ↓reduceDIte]
    by_cases hV : i.1 < Nat.fib (j - 1)
    · simp only [hV, ↓reduceDIte]
      have hnotL : ¬ (Nat.fib j - 2 - i.1 < Nat.fib (j - 2) - 1) := by omega
      have hV' : Nat.fib j - 2 - i.1 < Nat.fib (j - 1) := by omega
      simp only [hnotL, hV', ↓reduceDIte]
      ext; dsimp only; omega
    · simp only [hV, ↓reduceDIte]
      by_cases hS : (⟨i.1 - Nat.fib (j - 1), by omega⟩ : Fin (Nat.fib (j - 2) - 1)) ∈ S
      · simp only [hS, ↓reduceIte]
        have hL' : Nat.fib (j - 2) - 2 - (i.1 - Nat.fib (j - 1)) < Nat.fib (j - 2) - 1 := by omega
        simp only [hL', ↓reduceDIte]
        have hmemR : (⟨Nat.fib (j - 2) - 2 - (i.1 - Nat.fib (j - 1)), hL'⟩ :
            Fin (Nat.fib (j - 2) - 1)) ∈ reflectFinset S := by
          simp only [reflectFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨Nat.fib (j - 2) - 1 - 1 - (Nat.fib (j - 2) - 2 - (i.1 - Nat.fib (j - 1))),
              by omega⟩ : Fin (Nat.fib (j - 2) - 1)) = ⟨i.1 - Nat.fib (j - 1), by omega⟩ := by
            ext; dsimp only; omega
          rw [heq]
          exact hS
        simp only [hmemR, ↓reduceIte]
        ext; dsimp only; omega
      · simp only [hS, ↓reduceIte]
        have hnotL : ¬ (Nat.fib j - 2 - (i.1 - Nat.fib (j - 1)) < Nat.fib (j - 2) - 1) := by omega
        have hnotV : ¬ (Nat.fib j - 2 - (i.1 - Nat.fib (j - 1)) < Nat.fib (j - 1)) := by omega
        simp only [hnotL, hnotV, ↓reduceDIte]
        have hnotR : (⟨Nat.fib j - 2 - (i.1 - Nat.fib (j - 1)) - Nat.fib (j - 1), by omega⟩ :
            Fin (Nat.fib (j - 2) - 1)) ∉ reflectFinset S := by
          simp only [reflectFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨Nat.fib (j - 2) - 1 - 1 -
              (Nat.fib j - 2 - (i.1 - Nat.fib (j - 1)) - Nat.fib (j - 1)),
              by omega⟩ : Fin (Nat.fib (j - 2) - 1)) = ⟨i.1 - Nat.fib (j - 1), by omega⟩ := by
            ext; dsimp only; omega
          rw [heq]
          exact hS
        simp only [hnotR, ↓reduceIte]
        ext; dsimp only; omega

/-- Bijective permutation `peakPerm j hj S` on `Fin (F_j - 1)` for every subset
`S ⊆ Fin (F_{j-2} - 1)`. -/
def peakPerm (j : ℕ) (hj : 5 ≤ j)
    (S : Finset (Fin (Nat.fib (j - 2) - 1))) : Equiv.Perm (Fin (Nat.fib j - 1)) where
  toFun := peakPermFun j hj S
  invFun := peakPermFun j hj (reflectFinset S)
  left_inv := peakPermFun_left_inv j hj S
  right_inv := by
    intro i
    have h := peakPermFun_left_inv j hj (reflectFinset S) i
    rwa [reflectFinset_involutive] at h

/-- Every `peakPerm j hj S` is a valid Fibonacci-sum permutation of `[F_j - 1]`. -/
theorem peakPerm_valid (j : ℕ) (hj : 5 ≤ j)
    (S : Finset (Fin (Nat.fib (j - 2) - 1))) :
    IsValidFibPerm (Nat.fib j - 1) (peakPerm j hj S) := by
  intro i
  obtain ⟨hG, hF, hI2, hIH, hHG⟩ := peak_fib_rel j hj
  dsimp only [peakPerm, peakPermFun, Equiv.coe_fn_mk]
  by_cases hL : i.1 < Nat.fib (j - 2) - 1
  · simp only [hL, ↓reduceDIte]
    split_ifs
    · have hsum : (i.1 + 1) + (Nat.fib j - 2 - i.1 + 1) = Nat.fib j := by omega
      rw [hsum]
      exact isFib_fib (by omega)
    · have hsum : (i.1 + 1) + (Nat.fib (j - 2) - 2 - i.1 + 1) = Nat.fib (j - 2) := by omega
      rw [hsum]
      exact isFib_fib (by omega)
  · simp only [hL, ↓reduceDIte]
    by_cases hV : i.1 < Nat.fib (j - 1)
    · simp only [hV, ↓reduceDIte]
      have hsum : (i.1 + 1) + (Nat.fib j - 2 - i.1 + 1) = Nat.fib j := by omega
      rw [hsum]
      exact isFib_fib (by omega)
    · simp only [hV, ↓reduceDIte]
      split_ifs
      · have hsum : (i.1 + 1) + (Nat.fib (j - 2) - 2 - (i.1 - Nat.fib (j - 1)) + 1) =
            Nat.fib j := by omega
        rw [hsum]
        exact isFib_fib (by omega)
      · have hsum : (i.1 + 1) + (Nat.fib j - 2 - (i.1 - Nat.fib (j - 1)) + 1) =
            Nat.fib (j + 1) := by omega
        rw [hsum]
        exact isFib_fib (by omega)

/-- The map `S ↦ peakPerm j hj S` is injective. -/
theorem peakPerm_injective (j : ℕ) (hj : 5 ≤ j) :
    Function.Injective (peakPerm j hj) := by
  intro S₁ S₂ heq
  obtain ⟨hG, hF, hI2, hIH, hHG⟩ := peak_fib_rel j hj
  ext y
  have hval := congrArg (fun p : Equiv.Perm (Fin (Nat.fib j - 1)) =>
    (p ⟨y.1, by omega⟩).1) heq
  dsimp only [peakPerm, peakPermFun, Equiv.coe_fn_mk] at hval
  simp only [y.2, ↓reduceDIte] at hval
  have hfin : (⟨y.1, y.2⟩ : Fin (Nat.fib (j - 2) - 1)) = y := by ext; rfl
  rw [hfin] at hval
  by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte] at hval
    omega
  · simp only [h1, h2, ↓reduceIte] at hval
    omega
  · simp [h1, h2]

/-- **Unconditional Exponential Lower Bound along Fibonacci Peaks (`k = F_j - 1`)**:
for every `j ≥ 5`, `2 ^ (F_{j - 2} - 1) ≤ fibPermCount (F_j - 1)`.
(Asymptotically gives `(a(F_j - 1))^(1 / (F_j - 1)) ≥ 2^(φ^(-2)) ≈ 1.3031`.) -/
theorem fibPermCount_peak_ge_two_pow (j : ℕ) (hj : 5 ≤ j) :
    2 ^ (Nat.fib (j - 2) - 1) ≤ fibPermCount (Nat.fib j - 1) := by
  have hcard : Fintype.card (Finset (Fin (Nat.fib (j - 2) - 1))) =
      2 ^ (Nat.fib (j - 2) - 1) := by
    rw [Fintype.card_finset, Fintype.card_fin]
  rw [← hcard]
  unfold fibPermCount
  refine Fintype.card_le_of_injective
    (fun S => ⟨peakPerm j hj S, peakPerm_valid j hj S⟩) ?_
  intro S₁ S₂ h
  exact peakPerm_injective j hj (congrArg Subtype.val h)

/-- When `S` is reflection-symmetric (`reflectFinset S = S`), `peakPerm j hj S` is an involution. -/
theorem peakPerm_symm_of_symmetric (j : ℕ) (hj : 5 ≤ j)
    (S : Finset (Fin (Nat.fib (j - 2) - 1))) (hsym : reflectFinset S = S) :
    (peakPerm j hj S).symm = peakPerm j hj S := by
  ext i
  change (peakPermFun j hj (reflectFinset S) i).1 = (peakPermFun j hj S i).1
  rw [hsym]

/-- Symmetrize a subset of the lower half `Fin (m / 2)` into a reflection-symmetric subset
of `Fin (m - 1)`. -/
def symmetrizeHalf (m : ℕ) (T : Finset (Fin (m / 2))) : Finset (Fin (m - 1)) :=
  Finset.univ.filter (fun z : Fin (m - 1) =>
    (∃ h : z.1 < m / 2, ⟨z.1, h⟩ ∈ T) ∨
    (∃ h : m - 2 - z.1 < m / 2, ⟨m - 2 - z.1, h⟩ ∈ T))

/-- `symmetrizeHalf m T` is always reflection-symmetric (`reflectFinset = id`). -/
theorem reflectFinset_symmetrizeHalf (m : ℕ) (hm : 2 ≤ m) (T : Finset (Fin (m / 2))) :
    reflectFinset (symmetrizeHalf m T) = symmetrizeHalf m T := by
  ext z
  simp only [reflectFinset, symmetrizeHalf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, hT⟩ | ⟨h, hT⟩)
    · right
      refine ⟨by omega, ?_⟩
      have heq : (⟨m - 2 - z.1, by omega⟩ : Fin (m / 2)) = ⟨m - 1 - 1 - z.1, h⟩ := by
        ext; dsimp only; omega
      rw [heq]
      exact hT
    · left
      refine ⟨by omega, ?_⟩
      have heq : (⟨z.1, by omega⟩ : Fin (m / 2)) = ⟨m - 2 - (m - 1 - 1 - z.1), h⟩ := by
        ext; dsimp only; omega
      rw [heq]
      exact hT
  · rintro (⟨h, hT⟩ | ⟨h, hT⟩)
    · right
      refine ⟨by omega, ?_⟩
      have heq : (⟨m - 2 - (m - 1 - 1 - z.1), by omega⟩ : Fin (m / 2)) = ⟨z.1, h⟩ := by
        ext; dsimp only; omega
      rw [heq]
      exact hT
    · left
      refine ⟨by omega, ?_⟩
      have heq : (⟨m - 1 - 1 - z.1, by omega⟩ : Fin (m / 2)) = ⟨m - 2 - z.1, h⟩ := by
        ext; dsimp only; omega
      rw [heq]
      exact hT

/-- `symmetrizeHalf m` is injective for all `m ≥ 2`. -/
theorem symmetrizeHalf_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (symmetrizeHalf m) := by
  intro T₁ T₂ heq
  ext x
  have hmem := Finset.ext_iff.mp heq ⟨x.1, by omega⟩
  simp only [symmetrizeHalf, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  constructor
  · intro hx1
    have hL : (∃ h : x.1 < m / 2, ⟨x.1, h⟩ ∈ T₁) ∨
        (∃ h : m - 2 - x.1 < m / 2, ⟨m - 2 - x.1, h⟩ ∈ T₁) :=
      Or.inl ⟨x.2, by convert hx1⟩
    rcases hmem.mp hL with ⟨_, hx2⟩ | ⟨h2, hx2⟩
    · convert hx2
    · have hxeq : m - 2 - x.1 = x.1 := by omega
      have hfin : (⟨m - 2 - x.1, h2⟩ : Fin (m / 2)) = x := by ext; exact hxeq
      rwa [hfin] at hx2
  · intro hx2
    have hR : (∃ h : x.1 < m / 2, ⟨x.1, h⟩ ∈ T₂) ∨
        (∃ h : m - 2 - x.1 < m / 2, ⟨m - 2 - x.1, h⟩ ∈ T₂) :=
      Or.inl ⟨x.2, by convert hx2⟩
    rcases hmem.mpr hR with ⟨_, hx1⟩ | ⟨h1, hx1⟩
    · convert hx1
    · have hxeq : m - 2 - x.1 = x.1 := by omega
      have hfin : (⟨m - 2 - x.1, h1⟩ : Fin (m / 2)) = x := by ext; exact hxeq
      rwa [hfin] at hx1

/-- **Unconditional Exponential Lower Bound for Valid Involutions along Fibonacci Peaks**:
for every `j ≥ 5`, `2 ^ (F_{j - 2} / 2) ≤ fibInvolCount (F_j - 1)`. -/
theorem fibInvolCount_peak_ge_two_pow (j : ℕ) (hj : 5 ≤ j) :
    2 ^ (Nat.fib (j - 2) / 2) ≤ fibInvolCount (Nat.fib j - 1) := by
  obtain ⟨_, _, hI2, _, _⟩ := peak_fib_rel j hj
  have hcard : Fintype.card (Finset (Fin (Nat.fib (j - 2) / 2))) =
      2 ^ (Nat.fib (j - 2) / 2) := by
    rw [Fintype.card_finset, Fintype.card_fin]
  rw [← hcard]
  unfold fibInvolCount
  refine Fintype.card_le_of_injective
    (fun T =>
      let S := symmetrizeHalf (Nat.fib (j - 2)) T
      ⟨peakPerm j hj S,
       peakPerm_valid j hj S,
       peakPerm_symm_of_symmetric j hj S (reflectFinset_symmetrizeHalf _ hI2 T)⟩) ?_
  intro T₁ T₂ h
  have hS := peakPerm_injective j hj (congrArg Subtype.val h)
  exact symmetrizeHalf_injective (Nat.fib (j - 2)) hI2 hS

end FibSumPerm
