import C1count
/-!
The three main theorems restated, with the definitions they depend on unfolded one level.
Definitions are in Base.lean. A cell is ((band, row in band), (stack, column in stack)).
`Size` has fields a, b with 2 ≤ a, 2 ≤ b, and N d = d.a * d.b.
The last theorem is the transpose of `c1two`, added for this release.
-/
namespace Gen

/-- A completed grid: every row, column and box is a permutation of 0, …, N-1. -/
example (d : Size) (g : Grid) :
    Valid d g ↔ ∀ u, House d u → (u.map g).Perm (List.range (N d)) := Iff.rfl

/-- A universal set: completed grids that agree on it agree everywhere. -/
example (d : Size) (s : List Cell) :
    Universal d s ↔ ∀ g h, Valid d g → Valid d h →
      (∀ i ∈ s, g i = h i) → ∀ i ∈ cells d, g i = h i := Iff.rfl

example (d : Size) (s : List Cell) :
    Minimal d s ↔ (s.Nodup ∧ s ⊆ cells d) ∧ Universal d s ∧
      ∀ i ∈ s, ¬ Universal d (s.erase i) := Iff.rfl

/-- C2(a,b) = N²-3N+a+b. -/
theorem main_C2 (d : Size) :
    (∃ s, Minimal d s ∧ s.length + 3*N d = N d*N d + d.a + d.b) ∧
    (∀ s, Minimal d s → s.length + 3*N d ≤ N d*N d + d.a + d.b) := rinne d

/-- C1(a,b) ≤ N²-3N+a+b - min(a,b)(a-1)(b-1). -/
theorem main_C1 (d : Size) : ∃ s, Pattern d s ∧ Universal d s ∧
    s.length + 3*N d + min d.a d.b*(d.a-1)*(d.b-1) = N d*N d + d.a + d.b := c1gen d

/-- C1(2,b) ≤ (b-1)(4b-3) for b ≥ 3. -/
theorem main_C1_two (d : Size) (ha : d.a = 2) (hb : 3 ≤ d.b) :
    ∃ s, Pattern d s ∧ Universal d s ∧ s.length = (d.b-1)*(4*d.b-3) := c1two ha hb

/-- C1(a,2) ≤ (a-1)(4a-3) for a ≥ 3. -/
theorem main_C1_two' (d : Size) (hb : d.b = 2) (ha : 3 ≤ d.a) :
    ∃ s, Pattern d s ∧ Universal d s ∧ s.length = (d.a-1)*(4*d.a-3) := by
  obtain ⟨s,p,u,l⟩ := c1two (d := d.tr) hb ha
  exact ⟨s.map flip,patternTr p,universalTr u,by rw [List.length_map]; exact l⟩

#print axioms main_C2
#print axioms main_C1
#print axioms main_C1_two
#print axioms main_C1_two'
end Gen
