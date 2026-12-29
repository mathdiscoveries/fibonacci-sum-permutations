# Fibonacci-Sum Permutations (Layman's Conjecture / Hajnal Conjecture 1)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490757.svg)](https://doi.org/10.5281/zenodo.24490757)

Companion paper, verification archive, and prior-work search logs: https://mathdiscoveries.org/results/fibonacci-sum-permutations.

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization proving that, for every
integer $k \ge 1$, there is exactly one permutation $p$ of $\{1, \dots, k\}$ with
every $i + p(i)$ a Fibonacci number if and only if $k = w(n)$ for some $n \ge 1$
(equivalently, $k = M_4(\ell)$ for some $\ell \ge 2$), where Layman's sequence is
$w(n) = \lfloor F_{n+3}/\sqrt{5} \rfloor$ for $n \ge 1$.

Main theorems: 4 of 4 in pure-kernel Lean 4 (100%: Theorems 1, 5, 6, 7); supporting results: 3 of 3 in pure-kernel Lean 4 (Corollary 2, Propositions 3–4; 7 of 7 numbered proved results total; 0 certificate-only, 0 written-only; Conjecture 8 open and excluded from proved denominators). Abstract claims: 6 of 6 in pure-kernel Lean 4 (100%). The standalone package configures 8 compared theorems in `Challenge.lean`/`comparator.json` covering all 4 main theorems and 3 supporting results (including the uniqueness projection of Theorem 6); this package is registered as PALOMAR-2026-11-22-000029, and version 3 of that entry lists these 8 theorems.

## Compared Theorems (`Challenge.lean` / `comparator.json`)

- **Theorem 1** (`FibSumPermChallenge.hajnal_conjecture_1`): complete uniqueness characterization $a(k) = 1 \iff \exists\, n \ge 1,\, k = w(n)$.
- **Corollary 2** (`FibSumPermChallenge.hajnal_conjecture_1_M4`): Hajnal's $M_4$ formulation $a(k) = 1 \iff \exists\, \ell \ge 2,\, k = M_4(\ell)$.
- **Proposition 3** (`FibSumPermChallenge.M4_eq_w`): $M_4(n + 1) = w(n)$ for all $n \ge 1$.
- **Proposition 4** (`FibSumPermChallenge.extension_count_ge`): block-reversal extension bound $a(s - k - 1) \le a(k)$ for positive Fibonacci $s \in (k, 2k]$.
- **Theorem 5** (`FibSumPermChallenge.step_lemma`): Step Lemma propagating uniqueness and absence of sum $F_j$ on $[t]$ to uniqueness and absence of sum $F_{j+2}$ on $[k]$.
- **Theorem 6** (`FibSumPermChallenge.layman_unique_strong`, with uniqueness projection `FibSumPermChallenge.layman_unique_if`): for all $n \ge 1$, $a(w(n)) = 1$ and every valid permutation of $[w(n)]$ avoids sum $F_{n+1}$.
- **Theorem 7** (`FibSumPermChallenge.w_eq_floor_fib_div_sqrt5`): Reshetnikov's floor formula $w(n) = \lfloor F_{n+3}/\sqrt{5} \rfloor$ for all $n \ge 1$.

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build Challenge Solution FibSumPerm
lake env lean FibSumPerm/Verify.lean
lake env lean FibSumPerm/Sanity.lean
```

Palomar Comparator checking (`Challenge.lean` against `Solution.lean` via `comparator.json`) is not bundled as a local `lake` command in this repository's `lakefile.toml`; it runs externally in the pinned Palomar preflight workflow (`.github/workflows/palomar-preflight.yml`) or against a separate Palomar Comparator installation.

## Prior Work and Antecedents

- **Peter Hajnal**, *"A short note on Layman permutations"* (`https://doi.org/10.2478/ausm-2022-0015`) — Proves the 'only if' direction of the uniqueness characterization (using the block-reversal extension bound formalized in extension_count_ge), formalized as part of hajnal_conjecture_1 and hajnal_conjecture_1_M4 by way of the companion paper's self-contained proof, which follows Hajnal's, and poses the 'if' direction as Conjecture 1, which the companion paper proves (Theorem 6, formalized in layman_unique_strong and layman_unique_if).
- **John W. Layman (2004)**, *"OEIS A097083: Numbers k having a unique Fibonacci-sum permutation"* (`https://oeis.org/A097083`) — Introduces the uniqueness sequence (alongside counts in OEIS A097082), notes D. Wasserman's (2007) block-reversal lower bound (extension_count_ge), records R. J. Mathar (2011) and G. Detlefs (2011) recurrences and closed-form comments formalized in uncompared `SequenceFormulas.lean`, and records V. Reshetnikov's (2015) conjectured closed form w(n) = floor(F_{n+3} / sqrt(5)). The entry gives no proof; the floor formula is proved in the companion paper (Theorem 7) and formalized in w_eq_floor_fib_div_sqrt5.
- **Zhi-Wei Sun**, *"On permutations of {1,...,n} and related topics"* (`https://doi.org/10.1007/s10801-021-01028-8`; preprint `https://arxiv.org/abs/1811.10503`, J. Algebraic Combin. 54(3), 2021) — arXiv v6 read in full (19 pp.); all Fibonacci-sum material is in Section 1, pp. 1-2. Corollary 1.1 proves that a valid involution exists for every positive $k$; Remark 1.1 (p. 2) tabulates Fibonacci-sum permutation counts for $n \le 20$ and notes the unique permutation $(2, 3)(4, 9)(5, 8)(6, 7)$ in $S_9$ (uniqueness is proved there only for power-of-two sums, not Fibonacci sums). Since $w(1), \dots, w(6) = 1, 2, 3, 5, 9, 15$, `layman_unique_if` and `layman_unique_strong` independently prove those uniqueness counts.
- **A. Arman, D. S. Gunderson, and P. C. Li**, *"Properties of the Fibonacci-sum graph"* (`https://arxiv.org/abs/1710.10303`, 2017) — neighbouring background result studying Hamiltonian paths, degrees, and bipartiteness of the simple loop-free Fibonacci-sum graph rather than permutation counts (abstract and targeted search only; not formalized here).
- **T. P. Chalebgwa and L. Szalay**, *"Representations with k-generalized Fibonacci numbers"* (`https://arxiv.org/abs/2608.23193`, 2026) — neighbouring background result encountering the numerical sequence A097083 in Tribonacci-representation counts without treating permutations (abstract and targeted passage check only; not formalized here).
- **E. G. Mphako-Banda, J. Kok and S. Naduvath**, *"Some Properties of Fibonacci-Sum Set-Graphs"* (`https://arxiv.org/abs/1802.02452`, 2018) — a neighbouring result: colouring properties of Fibonacci-sum set-graphs; nothing on permutations.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
