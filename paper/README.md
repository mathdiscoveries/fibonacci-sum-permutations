# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/figures/make_figures.py` | Generate all three 300-DPI body figures for fibonacci-sum-permutations in the unified hughes-article palette. | Section 7 | 2 s |
| `paper/figures/make_hero.py` | Generate 1:1 print-scale 300-DPI Page-1 Hero Graphic for fibonacci-sum-permutations. | Section 7 | 1 s |
| `paper/recompute.py` | Exact-arithmetic verifier for findings/fibonacci-sum-permutations/paper/draft4/. | Sections 1, 4, 7 | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-26-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. Each listed file is the original the paper was built with.
