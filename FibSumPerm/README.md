# `FibSumPerm`: Formalization of Unique Fibonacci-Sum Permutations (Hajnal 2022 Conjecture 1 / Layman 2004 OEIS A097083), Closed Forms, Explicit Involution Structure, and Peak Growth Bounds

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) pure-kernel formalization of the full bi-directional proof of Hajnal (2022) Conjecture 1 / Layman (2004, OEIS A097083), unconditional proofs of every historical OEIS A097083 closed form and recurrence (Hajnal's `M4`, Mathar's Lucas floor and order-5 recurrence, Reshetnikov's `⌊F_{n+3}/√5⌋`, Detlefs's `⌊φ^{n+3}/5⌋` and triangular-parity recurrence, Wasserman's odd/even bisections A064831 & A059840, and exact Zeckendorf support), the explicit recursive block-reversal structure and exact fixed-point formula for the unique permutations `π_n`, the involution-parity theorem (`a(k) ≡ i(k) (mod 2)`), Sun's (2021) involution existence theorem, the general disjoint multi-Fibonacci extension sum bound, and unconditional exponential lower bounds along Fibonacci peaks `k = F_j - 1`.

## Per-Module Declaration Counts (112 Verified Public Theorems)

| Module | Public `theorem`/`lemma` count | Scope |
|---|---:|---|
| `FibSumPerm/Defs.lean` | 21 | Faithful definitions (`IsFib`, `IsValidFibPerm`, `fibPermCount`, `w`, `M4`, `lucas`), scale/gap lemmas, `w_bounds`, `M4_eq_w`, Cassini & Lucas identities |
| `FibSumPerm/StepLemma.lean` | 7 | Block-reversal extension (`extendPerm`), Extension Lemma, Sun/Hajnal existence, two-Fibonacci lower bound, Step Lemma |
| `FibSumPerm/Main.lean` | 18 | Hand cases `k = 1..6, 10`, strengthened induction (`layman_unique_strong`), "if" and "only if" directions, `hajnal_conjecture_1`, `hajnal_conjecture_1_M4`, Reshetnikov's floor formula `⌊F_{n+3}/√5⌋` |
| `FibSumPerm/SequenceFormulas.lean` | 23 | Lucas floor `L_{n+3}/5` & mod-5 cycle, Detlefs & Mathar recurrences, period-12 mod-4 cycle, Wasserman bisections (`A064831`, `A059840`), Lucas Binet formula, Detlefs's `⌊φ^{n+3}/5⌋`, Four-Way Equivalence, Zeckendorf support |
| `FibSumPerm/StructureAndCounts.lean` | 43 | General involution parity, explicit recursive `uniqueFibPerm n`, involution & exact pair-sum spectrum, exact fixed-point closed form & 2-cycle parity, `a(k) ≡ i(k) (mod 2)`, Sun (2021) Cor. 1.1 (`1 ≤ i(k)`), general disjoint multi-Fibonacci extension sum bounds, exponential lower bounds `2^(F_{j-2}-1) ≤ a(F_j-1)` and `2^(F_{j-2}/2) ≤ i(F_j-1)` |
| **Total (`Verify.lean`)** | **112** | **100% public theorem/lemma coverage; `allow_native_decide: false`; standard 3 axioms only** |

## Main Results Formalized

Let `fibPermCount k` denote the number `a(k)` of permutations `p` of `{1, ..., k}` (modeled faithfully via `Equiv.Perm (Fin k)` with 1-indexed values `i.1 + 1`) such that `(i + 1) + (p(i) + 1)` is a positive Fibonacci number (`Nat.fib j > 0`) for every `i` (OEIS A097082), and let `fibInvolCount k` denote the number `i(k)` of valid Fibonacci-sum *involutions* (`p.symm = p`). Let `w : ℕ → ℕ` be Layman's sequence (`w 0 = 0`, `w 1 = 1`, `w 2 = 2`, `w (n + 3) = F_{n+5} - w (n + 1) - 1`, giving `1, 2, 3, 5, 9, 15, 24, 39, 64, ...`), and `M4 k = ∑_{j ≥ 0, k - 4*j ≥ 2} F_{k - 4*j}` (summing downward in steps of `4` and stopping at indices `≥ 2`, so `F_1` is excluded; e.g. `M4 5 = F_5 = 5`) be Hajnal's partial-sum representation.

1. **Full Bi-Directional Characterization (`hajnal_conjecture_1`, `hajnal_conjecture_1_M4`)**:
   `∀ k ≥ 1, fibPermCount k = 1 ↔ ∃ n ≥ 1, k = w n` (equivalently `∃ l ≥ 2, k = M4 l`).
2. **Complete Family of Closed Forms, Recurrences, Bisections, and Zeckendorf Support for `w n` (`SequenceFormulas.lean`)**:
   - **Four-Way Equivalence (`w_four_way_equivalence`)**: for all `n ≥ 1`,
     `w n = M4 (n + 1) = lucas (n + 3) / 5 = ⌊F_{n+3} / √5⌋ = ⌊φ^{n+3} / 5⌋`.
   - **Linear Recurrences**: Detlefs's Fibonacci-plus-triangular-parity recurrence (`w_detlefs_recurrence`), order-4 inhomogeneous recurrence (`w_order_four_recurrence`), Mathar's order-5 homogeneous recurrence identity (`w_order_five_recurrence`; minimality not formalized), and period-12 mod-4 periodicity (`w_mod_four_add_twelve`).
   - **Wasserman Bisections (`w_odd_bisection`, `w_even_bisection`)**: for all `m ≥ 1`,
     `w (2 * m - 1) = F_{m+1}^2 - [2 ∣ m]` (OEIS A064831) and
     `w (2 * m) = F_{m+2} * F_{m+1} - [2 ∣ m]` (OEIS A059840 / Ohtsuka–Nakamura 2008).
   - **Zeckendorf Representation (`w_zeckendorf`)**: `w n = ∑_{i ∈ m4Support (n + 1)} F_i` with all indices `≥ 2` and pairwise separated by `≥ 4`.
3. **Explicit Structure of the Unique Permutations `π_n` (`StructureAndCounts.lean`)**:
   - **Involution Theorem (`isValidFibPerm_symm_eq_of_unique`, `uniqueFibPerm_symm`)**: every unique Fibonacci-sum permutation is an involution (`p.symm = p`, `p (p i) = i`).
   - **Explicit Recursive Construction (`uniqueFibPerm n`, `uniqueFibPerm_eq_of_valid`)**: constructs `π_n` explicitly by recursive block reversal in `O(w n)` steps and proves it equals every valid permutation on `[w n]`.
   - **Exact Pair-Sum Spectrum (`uniqueFibPerm_sum_mem`, `uniqueFibPerm_sum_achieved`, `uniqueFibPerm_no_opp_parity_sum`)**: the pair sums achieved by `π_n` are *precisely* `{F_m | 3 ≤ m ≤ n + 2 ∧ m % 2 = n % 2}`.
   - **Exact Fixed-Point Closed Form (`uniqueFibPerm_fixedPointCount`, `uniqueFibPerm_fixedPointCount_add_six`, `even_w_sub_uniqueFibPerm_fixedPointCount`)**: for all `n ≥ 1`,
     `fixedPointCount (uniqueFibPerm n) = if n % 2 = 1 then (n + 5) / 6 else (n + 2) / 6`,
     increasing by `1` every `6` steps, with the remaining `w n - fix(π_n)` elements forming `(w n - fix(π_n)) / 2` disjoint 2-cycles.
4. **Counting & Exponential Growth Theorems Beyond `a(k) = 1` (`StructureAndCounts.lean`)**:
   - **Exact Involution Parity Theorem (`even_fibPermCount_sub_fibInvolCount`, `fibPermCount_mod_two_eq_fibInvolCount`)**: `a(k) - i(k)` is even and `a(k) ≡ i(k) (mod 2)` for every `k : ℕ`.
   - **Sun (2021) Corollary 1.1 (`fibInvolCount_pos`)**: `1 ≤ i(k)` for every `k : ℕ`.
   - **General Disjoint Multi-Fibonacci Extension Sum Lower Bounds (`sum_fib_extensions_le`, `two_fibs_extension_sum_le`, `sum_fib_invol_extensions_le`)**:
     `∑_{s ∈ (k, 2k], IsFib s} a(s - k - 1) ≤ a(k)` (and identically for `i(k)`).
   - **Unconditional Exponential Lower Bounds at Fibonacci Peaks (`fibPermCount_peak_ge_two_pow`, `fibInvolCount_peak_ge_two_pow`)**: for every `j ≥ 5`,
     `2 ^ (F_{j - 2} - 1) ≤ a(F_j - 1)` and `2 ^ (F_{j - 2} / 2) ≤ i(F_j - 1)`.

## File Layout

- `FibSumPerm.lean` — Root library file re-exporting all 5 modules.
- `FibSumPerm/Defs.lean` — Core definitions, decidability, scale/gap lemmas, `w_bounds`, `M4_eq_w`, Lucas/Cassini identities (21 theorems).
- `FibSumPerm/StepLemma.lean` — Canonical block-reversal extension, Extension Lemma, existence, two-Fibonacci lower bound, Step Lemma (7 theorems).
- `FibSumPerm/Main.lean` — Small hand cases, `layman_unique_strong`, both directions of `hajnal_conjecture_1`, `hajnal_conjecture_1_M4`, Reshetnikov's floor formula (18 theorems).
- `FibSumPerm/SequenceFormulas.lean` — Lucas floor & mod-5 cycle, Detlefs & Mathar recurrences, Wasserman bisections, Lucas Binet formula, Detlefs's golden-ratio floor, Four-Way Equivalence, Zeckendorf support (23 theorems).
- `FibSumPerm/StructureAndCounts.lean` — General involution parity, explicit `uniqueFibPerm n`, pair-sum spectrum, exact fixed-point formula & 2-cycle parity, involution parity theorem, Sun's involution existence, disjoint multi-Fibonacci extension sum bounds, exponential peak lower bounds (43 theorems).
- `FibSumPerm/Verify.lean` — Kernel axiom audit (`#print axioms`) on all 112 explicitly listed public library theorems.
- `FibSumPerm/Sanity.lean` — Pure-kernel definition sanity tests and hypothesis-satisfiability witnesses for `Challenge.lean`.
- `FibSumPerm/receipt.json` — Kernel-bound verification receipt (full archive at https://mathdiscoveries.org/results/fibonacci-sum-permutations).

## Theorem-to-Lean Mapping

| English statement | Lean declaration | Module |
|---|---|---|
| Positive Fibonacci predicate, valid permutation `IsValidFibPerm`, count `a(k)` | `IsFib`, `IsValidFibPerm`, `fibPermCount` | `Defs.lean` |
| Inverse validity, `a(0) = 1`, Fibonacci scale/gap lemmas, `w_bounds`, `M4_eq_w`, Cassini/Lucas identities | `IsValidFibPerm.symm`, `exists_fib_scale`, `w_bounds`, `M4_eq_w`, `cassini_identity`, `lucas_sandwich_w` | `Defs.lean` |
| Block-reversal extension, Extension Lemma, Sun/Hajnal existence, two-Fibonacci lower bound, Step Lemma | `extendPerm`, `extension_count_ge`, `fibPermCount_pos`, `two_le_fibPermCount_of_two_fibs`, `step_lemma` | `StepLemma.lean` |
| Small hand cases `a(1..6)`, `2 ≤ a(10)`, strengthened induction `C(n)`, both directions of Hajnal Conjecture 1, Reshetnikov's `⌊F_{n+3}/√5⌋` | `layman_unique_strong`, `layman_unique_if`, `layman_unique_only_if`, `hajnal_conjecture_1`, `hajnal_conjecture_1_M4`, `w_eq_floor_fib_div_sqrt5` | `Main.lean` |
| Lucas floor `L_{n+3}/5` & period-4 mod-5 cycle (`L_m % 5 ≠ 0`) | `w_eq_lucas_div_five`, `lucas_mod_five_add_four`, `lucas_mod_five_cycle`, `lucas_mod_five_ne_zero` | `SequenceFormulas.lean` |
| Detlefs triangular-parity recurrence, order-4 recurrence, Mathar order-5 homogeneous recurrence identity (minimality unformalized), period-12 mod-4 cycle | `w_detlefs_recurrence`, `w_order_four_recurrence`, `w_order_five_recurrence`, `w_mod_four_add_twelve` | `SequenceFormulas.lean` |
| Wasserman odd/even bisections (`A064831`, `A059840`) & Fibonacci addition/doubling identities | `fib_add_succ`, `fib_two_mul_add_one`, `fib_two_mul_add_two`, `w_odd_bisection`, `w_even_bisection` | `SequenceFormulas.lean` |
| Lucas Binet formula, Detlefs's `⌊φ^{n+3}/5⌋`, Four-Way Equivalence Theorem | `lucas_binet`, `w_golden_sandwich`, `w_eq_floor_goldenRatio_div_five`, `w_four_way_equivalence` | `SequenceFormulas.lean` |
| Zeckendorf representation of `w n` with pairwise gap `≥ 4` | `m4Support`, `m4Support_bounds`, `m4Support_gap_four`, `sum_fib_m4Support`, `w_zeckendorf` | `SequenceFormulas.lean` |
| General finite involution parity (`card α - card Fix` even; `card α ≡ card Fix (mod 2)`) | `even_card_sub_fixed_finset`, `even_card_sub_fixed_of_involutive`, `card_mod_two_eq_fixed_mod_two_of_involutive` | `StructureAndCounts.lean` |
| Uniqueness implies involution; explicit recursive `uniqueFibPerm n` proved valid, unique, involutive | `isValidFibPerm_symm_eq_of_unique`, `uniqueFibPerm`, `uniqueFibPerm_valid`, `uniqueFibPerm_eq_of_valid`, `uniqueFibPerm_symm`, `uniqueFibPerm_involutive` | `StructureAndCounts.lean` |
| Exact pair-sum spectrum `{F_m : 3 ≤ m ≤ n+2, m ≡ n (mod 2)}` and opposite-parity exclusion | `uniqueFibPerm_sum_mem`, `uniqueFibPerm_sum_achieved`, `uniqueFibPerm_no_opp_parity_sum` | `StructureAndCounts.lean` |
| `Even F_m ↔ 3 ∣ m`, `fixedPointCount_extendPerm`, exact closed form `fix(π_n)`, period-6 increment, 2-cycle parity | `fib_even_iff_three_dvd`, `fixedPointCount_extendPerm`, `uniqueFibPerm_fixedPointCount`, `uniqueFibPerm_fixedPointCount_add_six`, `even_w_sub_uniqueFibPerm_fixedPointCount` | `StructureAndCounts.lean` |
| Involution count `i(k)`, Involution Parity Theorem (`a(k) ≡ i(k) (mod 2)`), Sun (2021) Cor. 1.1 (`1 ≤ i(k)`) | `fibInvolCount`, `fibInvolCount_le_fibPermCount`, `even_fibPermCount_sub_fibInvolCount`, `fibPermCount_mod_two_eq_fibInvolCount`, `fibInvolCount_pos` | `StructureAndCounts.lean` |
| General disjoint multi-Fibonacci extension sum bounds for `a(k)` and `i(k)` | `sum_fib_extensions_le`, `two_fibs_extension_sum_le`, `sum_fib_invol_extensions_le` | `StructureAndCounts.lean` |
| Unconditional exponential lower bounds at Fibonacci peaks: `2^(F_{j-2}-1) ≤ a(F_j-1)` and `2^(F_{j-2}/2) ≤ i(F_j-1)` (`j ≥ 5`) | `peakPerm`, `peakPerm_valid`, `peakPerm_injective`, `fibPermCount_peak_ge_two_pow`, `fibInvolCount_peak_ge_two_pow` | `StructureAndCounts.lean` |

## Trust Boundary

- **Axioms**: Every one of the 112 public theorems depends ONLY on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Zero unproved hypotheses or domain truncations**: All theorems hold unconditionally over the true mathematical objects (`Nat.fib`, `Equiv.Perm (Fin k)`, `Fintype.card`, `Real.sqrt`, `Real.goldenRatio`, `Int.floor`).
- **Verification receipt (`FibSumPerm/receipt.json`)**: `status: PASS`, `source_files: 8` (`3,179` lines across `FibSumPerm.lean` + `7` modules in `FibSumPerm/`, `3,408` lines across `10` files including `Challenge.lean` and `Solution.lean`), `declarations_verified: 112`, `allow_native_decide: false`, `axioms_stdout_sha256: 3325e17888f18f404ca9ea20d52080bbef4909307db7005c583d4ab27bd05bc4`.
- **Scope note**: The companion open conjecture (that `a(k)^(1/k)` attains strict records *precisely* at `k = F_j - 1` for `j ≥ 5`) remains open and is not claimed as proved; the unconditional exponential lower bounds `2^(F_{j-2}-1) ≤ a(F_j-1)` and `2^(F_{j-2}/2) ≤ i(F_j-1)` formalize a substantial explicit fragment of the peak growth.
