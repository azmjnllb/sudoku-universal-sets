import Base
-- Generalized from Sudoku9/Theory.lean, using arbitrary rectangular houses.
namespace Gen
set_option maxHeartbeats 2000000
abbrev Vec := Cell → Int
variable {d : Size}
def ZeroOn (v : Vec) (s : List Cell) := ∀ i ∈ s, v i = 0
def Linear (d : Size) (v : Vec) := ∀ u, House d u → (u.map v).sum = 0
def Determines (d : Size) (s : List Cell) := ∀ v, Linear d v → ZeroOn v s → ZeroOn v (cells d)

theorem permSum {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

def delta (g h : Grid) : Vec := fun i => (g i : Int) - h i

theorem subSum (u : List Cell) (f g : Vec) :
    (u.map fun i => f i - g i).sum = (u.map f).sum - (u.map g).sum := by
  induction u with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem mulSum (u : List Cell) (a : Int) (v : Vec) :
    (u.map fun i => a * v i).sum = a * (u.map v).sum := by
  induction u with
  | nil => simp
  | cons i l ih => simp [ih,Int.mul_add]

theorem linearDelta {g h : Grid} (hg : Valid d g) (hh : Valid d h) :
    Linear d (delta g h) := by
  intro u hu
  have p := permSum (((hg u hu).trans (hh u hu).symm).map (fun x : Nat => (x : Int)))
  simp only [List.map_map,Function.comp_def] at p
  unfold delta
  rw [subSum u (fun i => (g i : Int)) (fun i => (h i : Int)),p,Int.sub_self]

theorem universalOf {s} (det : Determines d s) : Universal d s := by
  intro g h hg hh he i hi
  have z : ZeroOn (delta g h) s := by
    intro x hx
    simp [delta,he x hx]
  have := det _ (linearDelta hg hh) z i hi
  unfold delta at this
  omega

-- A family of perturbations with independent private coordinates.
def Private (d : Size) (s z : List Cell) := ∀ i ∈ s, ∃ v, Linear d v ∧ ZeroOn v z ∧
  v i ≠ 0 ∧ ∀ j ∈ s, j ≠ i → v j = 0

theorem priv {s} (h : Minimal d s) : Private d s [] := by
  intro i hi
  have n := h.2.2 i hi
  unfold Universal Agree at n
  simp only [Classical.not_forall] at n
  obtain ⟨g,b,hg,hb,e,x,hx,ne⟩ := n
  have diff : g i ≠ b i := by
    intro eq
    apply ne
    apply h.2.1 g b hg hb _ x hx
    intro j hj
    by_cases a : j = i
    · exact a ▸ eq
    · exact e j ((List.mem_erase_of_ne a).mpr hj)
  refine ⟨delta g b,linearDelta hg hb,by simp [ZeroOn],?_,?_⟩
  · unfold delta; omega
  · intro j hj a
    simp [delta,e j ((List.mem_erase_of_ne a).mpr hj)]

theorem eliminate {s z : List Cell} {i x : Cell} (p : Private d s z)
    (v : Vec) (lv : Linear d v) (zv : ZeroOn v z) (vx : v x ≠ 0)
    (vi : ∀ j ∈ s, j ≠ i → v j = 0) (nd : s.Nodup) :
    Private d (s.erase i) (x::z) := by
  intro j hj
  have neq : j ≠ i := by intro e; subst j; exact nd.not_mem_erase hj
  have js := List.mem_of_mem_erase hj
  obtain ⟨w,lw,zw,wj,w0⟩ := p j js
  refine ⟨fun t => v x * w t - w x * v t,?_,?_,?_,?_⟩
  · intro u hu
    rw [subSum u (fun t => v x * w t) (fun t => w x * v t),mulSum,mulSum,lw u hu,lv u hu]
    simp
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [Int.mul_comm]
    · simp [zw t ht,zv t ht]
  · simpa [vi j js neq] using Int.mul_ne_zero vx wj
  · intro t ht nt
    have ti : t ≠ i := by intro e; subst t; exact nd.not_mem_erase ht
    simp [w0 t (List.mem_of_mem_erase ht) nt,vi t (List.mem_of_mem_erase ht) ti]

theorem dimension (r s z : List Cell) (nd : s.Nodup) (sub : s ⊆ (cells d))
    (p : Private d s z) (det : Determines d (r ++ z)) : s.length ≤ r.length := by
  induction r generalizing s z with
  | nil =>
    cases s with
    | nil => exact Nat.le_refl _
    | cons i l =>
      have hi : i ∈ i::l := by simp
      obtain ⟨v,lv,zv,n,_⟩ := p i hi
      exact False.elim (n (det v lv zv i (sub hi)))
  | cons x r ih =>
    have de : Determines d (r ++ (x::z)) := by
      intro v lv zv
      apply det v lv
      simp only [ZeroOn,List.mem_append,List.mem_cons] at *
      grind
    by_cases pivot : ∃ i ∈ s, ∃ v, Linear d v ∧ ZeroOn v z ∧ v x ≠ 0 ∧
        ∀ j ∈ s, j ≠ i → v j = 0
    · obtain ⟨i,hi,v,lv,zv,vx,vi⟩ := pivot
      have b := ih _ _ (nd.erase i) (fun _ h => sub (List.mem_of_mem_erase h))
        (eliminate p v lv zv vx vi nd) de
      rw [List.length_erase_of_mem hi] at b
      simp only [List.length_cons]; omega
    · have p' : Private d s (x::z) := by
        intro i hi
        obtain ⟨v,lv,zv,vn,vi⟩ := p i hi
        refine ⟨v,lv,?_,vn,vi⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact Classical.byContradiction (fun n => pivot ⟨i,hi,v,lv,zv,n,vi⟩)
        · exact zv t ht
      exact Nat.le.step (ih s _ nd sub p' de)

theorem upper {r} (det : Determines d r) (s) (h : Minimal d s) : s.length ≤ r.length :=
  dimension (d := d) r s [] h.1.1 h.1.2 (priv h) (by simpa using det)

end Gen

