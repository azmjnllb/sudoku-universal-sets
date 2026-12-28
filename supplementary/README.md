# Supplementary programs

These are the programs used during the research, unchanged. Comments and messages are in Japanese. The main verification does not need them. They are kept because they are separate implementations of the same checks. Expected results are in [results.txt](results.txt).

Requirements: Python 3.10 or later, `pip install ortools python-sat`, and g++ on a Unix-like system.

| Program | Purpose |
|---|---|
| 01_C2_rinne/rinne_construct.py | Builds the sets and grids of PROOF.md sections 1–6 by the matching arguments, 29 box sizes |
| 02_C1/c1_construct.py | General C1 construction |
| 02_C1/c1_two.py | Two-row C1 construction, universality by SAT. Run with argument 6 |
| 03_verification/check_existing.py | Rank formula for small sizes, exhaustive 4×4 and order 3 |
| 03_verification/c66.py, cross.py | C2 examples checked with CP-SAT |
| 03_verification/sat2.py | A 39-cell universal set for 2×4 boxes, checked with two SAT solvers |
| 03_verification/enum6.cpp | 18-cell universal set for 2×3 boxes, checked on all 28,200,960 completed grids. Needs about 0.5 GB |
| 03_verification/tri.cpp, drive.py | C1(2,3) ≥ 18, C++ search. Run `python3 drive.py 19` |
| 03_verification/lazy.py | C1(2,3) ≥ 18 with CP-SAT. Run `python3 lazy.py 2 3 19 300` |
| 03_verification/q24.cpp, lb24_check.py | C1(2,4) ≥ 39, C++ search |

~~~text
cd supplementary/03_verification
g++ -O3 -o enum6 enum6.cpp
g++ -O3 -march=native -o tri tri.cpp
g++ -O3 -march=native -o q24 q24.cpp
~~~

The older conjecture (N−m)(N−1) printed by c1_construct.py as 元の予想 is refuted by these constructions whenever a ≠ b.
