# Proofs

Boxes have a rows and b columns, N = ab, and a,b ≥ 2 unless stated otherwise. Let m = min(a,b). Indices start at 0.

- Row (i,j) is row j of band i, with i < b and j < a. Column (k,l) is column l of stack k, with k < a and l < b. Box (i,k) is the intersection of band i and stack k. A *house* is a row, a column or a box.
- A set S of cells is **universal** if two completed grids that agree on S agree everywhere. It is **minimal** if no proper subset is universal. Since supersets of universal sets are universal, it suffices to test the removal of single cells.
- **C1(a,b)** is the smallest size of a universal set. **C2(a,b)** is the largest size of a minimal universal set.
- Permuting bands, rows within a band, stacks, and columns within a stack maps completed grids to completed grids. Transposition exchanges (a,b) and (b,a), so C1 and C2 are symmetric.

## Part I. C2(a,b) = N² − 3N + a + b

### 1. The hidden set H

Put β(0) = 0 and β(k) = 1 for k ≥ 1, σ(0) = 1 and σ(i) = 0 for i ≥ 1. Then σ(β(k)) ≠ k for every k. Hide the following cells.

- **Row segments.** For each stack k, the b cells of box (β(k),k) in row ρ_k = (β(k),0).
- **Column segments.** For each band i, the a cells of box (i,σ(i)) in column γ_i = (σ(i),0).
- **Single cells.** The top left cell of each remaining box.

Because σ(β(k)) ≠ k, the a boxes with row segments and the b boxes with column segments are distinct. So |H| = ab + ab + (ab − a − b) = 3N − a − b. Let S be the complement of H.

### 2. S is universal

Given the symbols on S, each hidden cell can be found as the last unknown cell of a house, in this order.

1. Single cells, by their box.
2. Cells of row segments in columns with l ≠ 0, by column. Column segments only use columns with l = 0.
3. The remaining cell of each row segment, by its box.
4. Cells of column segments, by row.

The same order shows that a rational vector supported on H whose sum over every house is 0 must vanish. So the |H| columns of the house–cell incidence matrix that belong to H are linearly independent.

### 3. Upper bound

Let T be any minimal universal set. For v ∈ T there are completed grids that agree on T∖{v} and are not equal. They differ at v because T is universal. Read symbols as the integers 0,…,N−1 and let d_v be the difference of the two grids. Every house sum of d_v is 0, and on T the vector d_v is nonzero only at v. So the vectors d_v are linearly independent and |T| is at most the dimension of the space of vectors with zero house sums. By section 2 the incidence matrix has rank at least 3N − a − b, so this dimension is at most N² − 3N + a + b. (The rank is exactly 3N − a − b, which is known. See [RELATED.md](RELATED.md).)

### 4. Every cell of S is needed: reduction to three shapes

Let v = (r,c) ∈ S lie in box (i,k). In each case below, all cells of the listed support except v lie in H. For a single cell (r₀,c₀) we write r₀ = (i,0) and c₀ = (k,0).

| Box of v | Support | Shape |
|---|---|---|
| has a row segment (then r ≠ ρ_k) | {r,ρ_k} × {c,γ_i} | I |
| has a column segment (then c ≠ γ_i) | {r,ρ_k} × {c,γ_i} | II |
| has a single cell, r = r₀ | {r,ρ_k} × {c,c₀} | II |
| has a single cell, c = c₀ | {r,r₀} × {c,γ_i} | I |
| has a single cell, r ≠ r₀ and c ≠ c₀ | (r,c), (r₀,γ_i), (ρ_k,c₀) and (r₀,c₀), (r,γ_i), (ρ_k,c) | III |

- **Shape I**: a rectangle with two rows in one band and two columns in different stacks.
- **Shape II**: the transpose of shape I.
- **Shape III**: rows r,r₀ in one band and ρ_k in another, columns c,c₀ in one stack and γ_i in another. The first three cells carry a symbol x and the other three a symbol y.

In each shape, every house that meets the support contains x once and y once. So if a completed grid carries this arrangement of x and y, exchanging x and y on the support gives another completed grid, and the pair differs in S only at v. Board symmetries act transitively on the supports of each shape. It therefore suffices to find **one completed grid for each shape**. Shape II for (a,b) is the transpose of shape I for (b,a).

Two facts are used. **(K)** A bipartite multigraph of maximum degree Δ has a proper edge colouring with Δ colours (Kőnig). **(B)** A nonnegative integer matrix with all row and column sums equal to s is a sum of s permutation matrices (Birkhoff–Kőnig).

### 5. A completed grid for shape I

Subtract the identity and the transposition (0 1) from the a×a matrix with all entries b. The result is nonnegative with line sums N − 2. By (B) there are permutations π_z of {0,…,a−1}, one for each symbol z, with π_x = id, π_y = (0 1), such that for all k and j exactly b symbols satisfy π_z(k) = j.

In band 0, put symbol z in row π_z(k) of box (0,k). Each row of each box receives b symbols, and their order within the row is free. In boxes (0,0) and (0,1) put x and y in column l = 0. Obtain band i from band 0 by shifting the columns within each stack cyclically by i, that is l ↦ l + i mod b. Rows and boxes are correct. Column (k,l) meets each column of box (0,k) once as i varies, so it contains every symbol once. Rows 0 and 1 of band 0 and columns (0,0) and (1,0) carry x y / y x.

### 6. A completed grid for shape III

For (a,b) = (2,2) there are no single cells, so shape III does not occur. Otherwise, since shape III is preserved by transposition, assume a ≥ 3. The target rows are r = (0,0), r₀ = (0,1), ρ = (1,0) and the target columns are c = (0,0), c₀ = (0,1), γ = (1,0).

1. **Two systems of permutations.** As in section 5 take N permutations π of {0,…,a−1} containing id and (0 1) and covering each pair b times, and N permutations ψ of {0,…,b−1} containing id and (0 1) and covering each pair a times. Identify symbols with the cells (j,l) of box (0,0). Assign the b permutations with π(0) = j to the cells of row j, and the a permutations with ψ(0) = l to the cells of column l, counting repeated permutations separately, and do this so that both identities go to (0,0) and both transpositions go to (1,1). Each symbol z now has a pair π_z, ψ_z with z = (π_z(0),ψ_z(0)). Let x = (0,0) and y = (1,1).
2. **Band 0, stacks 0 and 1.** Fill box (0,0) by the identification. In box (0,1) put z in row π_z(1), with x and y both in column γ. No row repeats a symbol since π_z(0) ≠ π_z(1). Here x is in row 1 and y in row 0.
3. **Column contents.** For i ≥ 1, column l of box (i,0) receives the set D_l = {z : ψ_z(i) = l}. Column l of box (i,1) receives E_l, the contents of column l + i mod b of box (0,1). In both stacks every column receives each symbol once.
4. **Rows of band i ≥ 1.** Join the 2b columns to the symbols they contain. Columns have degree a and symbols have degree 2. By (K) and a ≥ 3 there is a colouring with a colours. Colours are the rows, and no row repeats a symbol.
5. **Extra condition in band 1.** Here y ∈ D₀ and x ∈ D₁, and these two edges must lie in the same row ρ. It suffices to find a matching that contains both edges and covers all 2b columns, because the remaining graph has maximum degree at most a − 1 on the columns and at most 2 ≤ a − 1 on the symbols. Check Hall's condition for p further columns of type D and q of type E after removing x and y. The D sets are disjoint and avoid x and y, so p of them contain ap symbols. The E sets are disjoint, so q of them keep at least aq − 2. If p ≥ q, then ap ≥ 3p ≥ p + q. If q > p, then aq − 2 ≥ 3q − 2 ≥ 2q − 1 ≥ p + q.
6. **Remaining stacks.** In band i join each row j to the symbols not yet in row (i,j). Symbols have degree a − 2 and rows have degree b(a − 2). Split each row into b vertices of degree a − 2. The graph is (a − 2)-regular, hence a union of a − 2 perfect matchings, which are assigned to stacks 2,…,a−1. Finally, within each stack the graph of N rows and N symbols is b-regular. Colour it with b colours and use the colours as columns.

The symbol x occupies (r,c), (r₀,γ), (ρ,c₀) and y occupies (r₀,c₀), (r,γ), (ρ,c). ∎

Step 6 is also a case of the completion theorem of Cameron, Hilton and Vaughan ([RELATED.md](RELATED.md)).

**Conclusion.** S is a minimal universal set with N² − 3N + a + b cells and the upper bound holds for all minimal universal sets. ∎

**The condition a,b ≥ 2.** For 1×3 boxes (Latin squares of order 3) the formula would give 4, but C2(1,3) = 3 by exhaustion ([check](checks/check_small.py)).

## Part II. Upper bounds for C1

### 7. General construction: C1(a,b) ≤ N² − 3N + a + b − m(a−1)(b−1)

By symmetry let a ≤ b. Hide

- all cells of the diagonal boxes (k,k), k < a, which is aN cells,
- the top left cell of every other box in bands i < a, which is a(a−1) cells,
- in each band i ≥ a, the a cells of column (0,0) in box (i,0) and the top left cell of each box (i,k) with k ≥ 1, which is (b−a)(2a−1) cells.

Recover the single cells by box, then the column segments in bands i ≥ a by row. Now all unknown cells lie in the diagonal boxes, and no row or column meets two of them. The row and the column of each symbol in a diagonal box are therefore determined from outside the box. The number of visible cells is as claimed. For a ≠ b this is smaller than (N−m)(N−1), by (m−1)|a−b| cells. ∎

### 8. Boxes with two rows: C1(2,b) ≤ (b−1)(4b−3) for b ≥ 3

This is one less than the bound of section 7. Write the columns of stack 0 as 0,…,b−1 and those of stack 1 as 0′,…,(b−1)′. Hide the following 7b − 3 cells.

- Band 0: all of box (0,0) and the top left cell of box (0,1).
- Band i, 1 ≤ i ≤ b−2: the four cells of box (i,1) in columns i′ and (i+1)′, and the top left cell of box (i,0). In band 1 also the two cells of column 0′.
- Band b−1, with rows r and r′: P = (r,0), Q = (r′,1), R = (r,1′), S = (r′,(b−1)′).

Suppose completed grids G ≠ G′ agree on all visible cells. Boxes with one hidden cell agree. So for 1 ≤ i ≤ b−2 each symbol of box (i,1) lies in the same row in G and G′. In column 0′ the only cells still undetermined are the two in band 1. They contain the same two symbols in both grids, and these symbols have fixed rows, so the two cells agree. Below, a symbol that changes its column in box (1,1) therefore never uses column 0′.

P and Q are the last two cells of their box, so either both agree or their symbols are exchanged.

**P and Q agree.** Then R and S agree by rows. The undetermined cells of column (b−1)′ lie in band b−2. Their symbols are known and have fixed rows, so they agree. Repeating this for columns (b−2)′,…,2′ and then 1′ settles stack 1. Box (0,0) follows as in section 7. So G = G′, a contradiction.

**P and Q are exchanged.** Let P = x, Q = y in G and P = y, Q = x in G′. By rows, R = y and S = x in G, and the reverse in G′.

- Column (b−1)′ must contain y in band b−2 in G and x in G′. The other symbol in the two undetermined cells is the same in both grids, and rows are fixed, so x and y lie in the same row of box (b−2,1). Hence in G the symbol x lies in the same row in the adjacent column (b−2)′. Repeating this down to band 1, both x and y use exactly the columns 1′,…,(b−1)′ in bands 1,…,b−1 of G.
- So in box (0,1) both x and y lie in column 0′.
- In column 0, the exchange at P forces box (0,0) to contain y in G and x in G′ at a cell of that column. Box (0,1) agrees in both grids, so rows of symbols in box (0,0) are fixed. Hence x and y lie in the same row of box (0,0).
- Band 0 has only two rows, so x and y both lie in the other row of box (0,1). They also share column 0′, so one cell contains two symbols, a contradiction. ∎

## Part III. Exact values of C1 for small boxes

- **C1(2,2) = 5.** All 288 completed grids and all 2¹⁶ position sets are enumerated. This value already follows from Fontana, Rapallo and Rogantin.
- **C1(2,3) = 18 and C1(2,4) = 39.** The upper bounds are section 8. For the lower bounds, a hidden set cannot contain the set of cells where two completed grids differ. [checks/lower_bound.py](checks/lower_bound.py) verifies explicit pairs of grids for 4 and 14 such difference sets, forms their images under board symmetries, and shows by exhaustive search that every set of 19 respectively 26 cells contains an image. These lower bounds are **computer-assisted and are not verified in Lean**.
- **C1(3,3) = 48** is known. The construction and the lower-bound argument are due to others ([RELATED.md](RELATED.md)). No proof of this lower bound is included here.

**Conjecture.** The bounds of sections 7 (for m ≥ 3) and 8 (for m = 2, N > 4) are equalities. The first untested cases are 2×5 (bound 68) and 3×4 (bound 97).

## Relation to the Lean proofs

| Statement | Lean theorem | Remarks |
|---|---|---|
| Part I, all a,b ≥ 2 | `Gen.rinne`, restated as `Gen.main_C2` | The completed grids of sections 5 and 6 are replaced by explicit formulas in [Grids.lean](lean/Grids.lean), so the matching arguments above are not themselves formalised. |
| Section 7, all a,b ≥ 2 | `Gen.c1gen`, `Gen.main_C1` | The cells are chosen slightly differently, with the same count. |
| Section 8, all b ≥ 3 | `Gen.c1two`, `Gen.main_C1_two` | Same hidden set. The transposed statement is `Gen.main_C1_two'`. |
| Part III | none | Python and C++ enumeration. |
