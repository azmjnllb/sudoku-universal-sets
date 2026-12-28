import Count
import Dimension
namespace Gen
set_option maxHeartbeats 2000000
variable {d : Size}
theorem last {v : Vec} (lv : Linear d v) {u x} (hu : House d u) (hx : x ∈ u)
    (rest : ∀ y ∈ u, y ≠ x → v y = 0) : v x = 0 := by
  have e : (u.erase x).map v = (u.erase x).map (fun _ => (0 : Int)) := by
    apply List.map_inj_left.mpr
    intro y hy
    obtain ⟨n,m⟩ := (hnd d hu).mem_erase_iff.mp hy
    exact rest y m n
  have p := permSum ((List.perm_cons_erase hx).map v)
  have zero (l : List Cell) : (l.map (fun _ => (0 : Int))).sum = 0 := by
    induction l <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Int.add_zero]
  rw [lv u hu,List.map_cons,List.sum_cons,e,zero,Int.add_zero] at p
  exact p.symm

def mark (p : Pair) : Cell := ((p.1,0),(p.2,0))
def tail (n : Nat) := (List.range n).erase 0
theorem tm (n i) : i ∈ tail n ↔ i ≠ 0 ∧ i < n := by
  rw [tail,List.nodup_range.mem_erase_iff,List.mem_range]
theorem tl (n) (h : 2 ≤ n) : (tail n).length = n-1 := by
  rw [tail,List.length_erase_of_mem (by simp;omega),List.length_range]
def inner (d : Size) := cross ((rows d).erase (0,0)) ((cols d).erase (0,0))
def marks (d : Size) := (cross (tail d.b) (tail d.a)).map mark
theorem im (r c : Pair) : (r,c) ∈ inner d ↔
    (r ≠ (0,0) ∧ r ∈ rows d) ∧ (c ≠ (0,0) ∧ c ∈ cols d) := by
  rw [inner,cmem,(rnd d).mem_erase_iff,(knd d).mem_erase_iff]
theorem ms (d : Size) : marks d ⊆ inner d := by
  intro x m
  obtain ⟨⟨i,j⟩,h,rfl⟩ := List.mem_map.mp m
  simp [tm] at h
  have := d.ha
  have := d.hb
  rw [mark,im]
  simp [rows,cols];omega

theorem peel {s} (spec : ∀ x, x ∈ s ↔ x ∈ inner d ∧ x ∉ marks d) : Determines d s := by
  intro v lv z
  have step (x) (m : x ∈ inner d) : v x = 0 := by
    by_cases h : x ∈ marks d
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
      unfold mark at *
      obtain ⟨⟨ni,ri⟩,nj,cj⟩ := (im _ _).mp m
      obtain ⟨hu,hx⟩ := ibox d ri cj
      apply last lv hu hx
      intro y hy ne
      obtain ⟨⟨a,b⟩,p,rfl⟩ := List.mem_map.mp hy
      simp [rows,cols] at ri cj p
      apply z
      rw [spec,im]
      constructor
      · simp [rows,cols];grind
      · intro k
        obtain ⟨⟨l,t⟩,_,e⟩ := List.mem_map.mp k
        simp [mark] at e
        grind
    · exact z x ((spec x).mpr ⟨m,h⟩)
  have side (r c : Pair) (hr : r ∈ rows d) (hc : c ∈ cols d) (nr : r ≠ (0,0)) :
      v (r,c) = 0 := by
    by_cases f : c = (0,0)
    · subst c
      apply last lv (.inl ⟨r,hr,rfl⟩) ((rm d).mpr hc)
      intro y hy ne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact step _ ((im r j).mpr ⟨⟨nr,hr⟩,fun e => ne (by rw [e]),hj⟩)
    · exact step _ ((im r c).mpr ⟨⟨nr,hr⟩,f,hc⟩)
  rintro ⟨r,c⟩ m
  obtain ⟨hr,hc⟩ := cmem.mp m
  by_cases e : r = (0,0)
  · subst r
    apply last lv (.inr (.inl ⟨c,hc,rfl⟩)) ((km d).mpr hr)
    intro y hy ne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact side i c hi hc (fun f => ne (by rw [f]))
  · exact side r c hr hc e

theorem count (a b n : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (e : n = a*b) :
    (n-1)*(n-1)-(b-1)*(a-1) + 3*n ≤ n*n+a+b := by
  have p := Nat.mul_le_mul ha hb
  have l : (n-1)*(n-1)+2*n = n*n+1 := by
    cases n with
    | zero => omega
    | succ n => simp only [Nat.add_one_sub_one]; grind
  have q : (b-1)*(a-1)+a+b = n+1 := by
    cases a <;> cases b <;> first | omega | (simp only [Nat.add_one_sub_one]; grind)
  have r := Nat.mul_le_mul (show 3 ≤ n by omega) (Nat.le_refl n)
  omega

theorem c2 (d : Size) (s) (h : Minimal d s) :
    s.length + 3*N d ≤ N d*N d + d.a + d.b := by
  have mn : (marks d).Nodup := ndmap (cnd (List.nodup_range.erase _) (List.nodup_range.erase _))
    (by intro i j; cases i; cases j; simp [mark])
  obtain ⟨t,_,lt,mt⟩ := remove (cnd ((rnd d).erase _) ((knd d).erase _)) mn (ms d)
  have u := upper (peel mt) s h
  change t.length = (inner d).length - (marks d).length at lt
  rw [inner,marks,clen,List.length_erase_of_mem (r0 d),List.length_erase_of_mem (c0 d),
    rl,cl,List.length_map,clen,tl _ d.hb,tl _ d.ha] at lt
  rw [lt] at u
  exact Nat.le_trans (Nat.add_le_add_right u _) (count _ _ _ d.ha d.hb rfl)
#print axioms c2
end Gen

