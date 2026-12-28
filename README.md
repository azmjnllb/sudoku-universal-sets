# Universal sets of positions in Sudoku with rectangular boxes

Which cells of a Sudoku board must be read to know the whole grid, whatever the grid is? Call a set of positions **universal** if any two completed grids that agree on it are equal. For boxes with a rows and b columns, a,b ≥ 2, let N = ab and m = min(a,b).

- **C2(a,b)** is the largest size of a universal set that is minimal under inclusion. We prove **C2(a,b) = N² − 3N + a + b** for all a,b ≥ 2.
- **C1(a,b)** is the smallest size of a universal set. We prove upper bounds and determine two small cases.

| Result | Range | Evidence |
|---|---|---|
| C2 = N² − 3N + a + b | all a,b ≥ 2 | [proof](PROOF.md), Lean `Gen.main_C2` |
| C1 ≤ N² − 3N + a + b − m(a−1)(b−1) | all a,b ≥ 2 | [proof](PROOF.md), Lean `Gen.main_C1` |
| C1(2,b) = C1(b,2) ≤ (b−1)(4b−3) | b ≥ 3 | [proof](PROOF.md), Lean `Gen.main_C1_two`, `Gen.main_C1_two'` |
| C1(2,3) = 18, C1(2,4) = 39 | 6×6 and 8×8 boards | upper bounds in Lean, **lower bounds by exhaustive computer search** |

| Board (boxes) | C2 | C1 |
|---|---|---|
| 4×4 (2×2) | 8 | 5 (previously known) |
| 6×6 (2×3) | 23 | 18 |
| 8×8 (2×4) | 46 | 39 |
| 9×9 (3×3) | 60 | 48 (previously known, lower bound not reproved here) |
| 10×10 (2×5) | 77 | ≤ 68 |
| 12×12 (3×4) | 115 | ≤ 97 |
| 12×12 (2×6) | 116 | ≤ 105 |
| 16×16 (4×4) | 216 | ≤ 180 |

Exact values of C1 in general are open. The rank formula behind the upper bound for C2, the 9×9 value of C1 and the 4×4 value of C1 are earlier work by others. See [related work](RELATED.md). A short summary in Japanese is in [README.ja.md](README.ja.md).

## Contents

| Path | Content |
|---|---|
| [PROOF.md](PROOF.md) | Definitions and complete proofs |
| [lean/](lean/Statements.lean) | Lean 4 sources, 12 modules, no Mathlib. Start with Statements.lean and [Base.lean](lean/Base.lean) |
| data/c2_AxB.json | For 10 box sizes, a hidden set and one pair of completed grids for each visible cell showing that the cell is needed |
| data/c1_patterns.json | Hidden sets for the C1 bounds, 36 of the general family and 8 of the two-row family |
| data/trades_2xB.json | Pairs of completed grids whose difference sets give the C1 lower bounds |
| checks/ | Checkers for the data and the exhaustive searches, Python standard library only |
| [supplementary/](supplementary/README.md) | Original generators and separate implementations using C++ and SAT solvers |

File names use A for the number of rows of a box and B for the number of its columns. Cells are numbered 0,…,N²−1 row by row, and symbols are 0,…,N−1, written with the digits 0–9 and then a, b, c, …. In c2 files `grid` is a completed grid and `swap` lists the cells on which its two symbols are exchanged to give the second grid.

## Reproduction

Use Python 3.10 or later and Lean 4.36.0 with [elan](https://github.com/leanprover/elan). From a fresh extraction run

~~~text
python verify.py
~~~

This checks file hashes, runs everything in checks/, and rebuilds all Lean modules in an empty temporary directory. It takes about 6 to 10 minutes, most of it in one Lean module. Success is reported by the last line `PASS ALL`. `python verify.py --no-lean` takes less than a minute. The Lean proofs use only the axioms propext, Classical.choice and Quot.sound.

## Credits and status

Soichiro Kanamori. AI systems contributed as follows. Muse proposed the formula for C2 as a conjecture. Claude (Anthropic) wrote the proofs in prose and the Lean verification, and prepared this release. Codex (OpenAI) audited the results. The upper bound for C2 and the modules Base, Count, Dimension, C1 and C2 come from the author's preceding project on extremal clue sets. Rinne is the author's nickname for Muse. The project notes therefore call the C2 formula the "Rinne conjecture", and the Lean theorem is named `Gen.rinne`. This work has not been peer reviewed. No priority claim is made.

<!-- citation -->
## Citation

Soichiro Kanamori (2026). Universal sets of positions in Sudoku with rectangular boxes (v1.0.0) [Dataset]. [Zenodo](https://doi.org/10.5281/zenodo.25719639) · [GitHub Release](https://github.com/azmjnllb/sudoku-universal-sets/releases/tag/v1.0.0) · [License scope](LICENSE.md)
