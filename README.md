# Fibonacci-Sum Permutations (Layman's Conjecture / Hajnal Conjecture 1)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490757.svg)](https://doi.org/10.5281/zenodo.24490757)

Companion paper, verification archive, and prior-work search logs: https://mathdiscoveries.org/results/fibonacci-sum-permutations.

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization proving that, for every
integer $k \ge 1$, there is exactly one permutation $p$ of $\{1, \dots, k\}$ with
every $i + p(i)$ a Fibonacci number if and only if $k = w(n)$ for some $n \ge 1$
(equivalently, $k = M_4(\ell)$ for some $\ell \ge 2$), where Layman's sequence is
$w(n) = \lfloor F_{n+3}/\sqrt{5} \rfloor$ for $n \ge 1$.

Main results: 7 of 7 in pure-kernel Lean 4 (100%, all 7 compared in Palomar; 0 certificate-only, 0 written-only; Conjecture 8 open and not counted). Abstract claims: 6 of 6 in pure-kernel Lean 4 (100%).

## Compared Theorems (`Challenge.lean` / `comparator.json`)

- **Theorem 1** (`FibSumPermChallenge.hajnal_conjecture_1`): complete uniqueness characterization $a(k) = 1 \iff \exists\, n \ge 1,\, k = w(n)$.
- **Corollary 2** (`FibSumPermChallenge.hajnal_conjecture_1_M4`): Hajnal's $M_4$ formulation $a(k) = 1 \iff \exists\, \ell \ge 2,\, k = M_4(\ell)$.
- **Proposition 3** (`FibSumPermChallenge.M4_eq_w`): $M_4(n + 1) = w(n)$ for all $n \ge 1$.
- **Proposition 4** (`FibSumPermChallenge.extension_count_ge`): block-reversal extension bound $a(s - k - 1) \le a(k)$ for positive Fibonacci $s \in (k, 2k]$.
- **Theorem 5** (`FibSumPermChallenge.step_lemma`): Step Lemma propagating uniqueness and absence of sum $F_{j+2}$ from $[t]$ to $[k]$.
- **Theorem 6** (`FibSumPermChallenge.layman_unique_strong`, with uniqueness projection `FibSumPermChallenge.layman_unique_if`): for all $n \ge 1$, $a(w(n)) = 1$ and every valid permutation of $[w(n)]$ avoids sum $F_{n+1}$.
- **Theorem 7** (`FibSumPermChallenge.w_eq_floor_fib_div_sqrt5`): Reshetnikov's floor formula $w(n) = \lfloor F_{n+3}/\sqrt{5} \rfloor$ for all $n \ge 1$.

AI systems built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution FibSumPerm
lake env lean FibSumPerm/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```

## Prior Work and Antecedents

- **Peter Hajnal**, *"A short note on Layman permutations"* ([doi:10.2478/ausm-2022-0015](https://doi.org/10.2478/ausm-2022-0015)) — Proves the 'only if' direction of the uniqueness characterization (using the block-reversal extension bound formalized in extension_count_ge), formalized as part of hajnal_conjecture_1 and hajnal_conjecture_1_M4 by way of the companion paper's self-contained proof, which follows Hajnal's, and poses the 'if' direction as Conjecture 1, which the companion paper proves (Theorem 6, formalized in layman_unique_strong and layman_unique_if).
- **John W. Layman**, *"OEIS A097083: Numbers k having a unique Fibonacci-sum permutation"* ([OEIS A097083](https://oeis.org/A097083)) — Introduces the uniqueness sequence (alongside counts in OEIS A097082), notes D. Wasserman's (2007) block-reversal lower bound (extension_count_ge), and records V. Reshetnikov's (2015) conjectured closed form w(n) = floor(F_{n+3} / sqrt(5)). The entry gives no proof; the floor formula is proved in the companion paper (Theorem 7) and formalized in w_eq_floor_fib_div_sqrt5.
- **Zhi-Wei Sun**, *"On permutations of {1,...,n} and related topics"* ([arXiv:1811.10503](https://arxiv.org/abs/1811.10503), [doi:10.1007/s10801-021-01028-8](https://doi.org/10.1007/s10801-021-01028-8)) — arXiv v6 read in full (19 pp.); all Fibonacci-sum material is in Section 1, pp. 1-2. Remark 1.1 (p. 2) reports a Mathematica count of the Fibonacci-sum permutations for n <= 20, "(f(1), ..., f(20)) = (1, 1, 1, 2, 1, 2, 4, 2, 1, 4, 4, 20, 4, 5, 1, 20, 24, 8, 96, 200)", and gives "(2, 3)(4, 9)(5, 8)(6, 7)" as "the unique permutation in S9". Since w(1), ..., w(6) = 1, 2, 3, 5, 9, 15, layman_unique_if and layman_unique_strong independently prove those uniqueness counts. Sun also proves, in Corollary 1.1, that a valid involution exists for every positive k.
