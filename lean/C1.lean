import Count
namespace Gen
set_option maxHeartbeats 1600000
theorem injMap (f : Grid) (u : List Cell) (nd : (u.map f).Nodup)
    {x y} (hx : x ∈ u) (hy : y ∈ u) (e : f x = f y) : x = y := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl|ux <;> rcases List.mem_cons.mp hy with rfl|uy
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,uy,e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,ux,e⟩))
    · exact ih nd.2 ux uy

variable {d : Size} {g h : Grid}
theorem locate (v : Valid d g) (w : Valid d h) {u} (hu : House d u)
    {x} (hx : x ∈ u) (ne : g x ≠ h x) :
    ∃ y ∈ u, h y = g x ∧ g y ≠ h y := by
  have p := v u hu
  obtain ⟨y,hy,e⟩ := List.mem_map.mp ((p.trans (w u hu).symm).mem_iff.mp
    (List.mem_map.mpr ⟨x,hx,rfl⟩))
  refine ⟨y,hy,e,fun eq => ?_⟩
  have a := injMap g u (p.symm.nodup List.nodup_range) hy hx (eq.trans e)
  subst y
  exact ne e.symm

def shuffle (x : Cell) : Cell := ((x.1.1,x.2.1),(x.1.2,x.2.2))
theorem c1 (d : Size) : ∃ s, Pattern d s ∧ Universal d s ∧
    s.length = (N d - min d.a d.b)*(N d - 1) := by
  let diag := (List.range (min d.a d.b)).map fun i => (i,i)
  have dm (x : Pair) (m : x ∈ rows d) : x ∈ diag ↔ x.1 = x.2 := by
    obtain ⟨i,j⟩ := x
    simp [rows] at m
    simp [diag,Nat.lt_min]; grind
  have sub : diag ⊆ rows d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp [Nat.lt_min] at hi
    simp [rows,hi]
  obtain ⟨t,nt,lt,mt⟩ := remove (rnd d) (ndmap List.nodup_range
    (f:=fun i : Nat => (i,i)) (by simp)) sub
  let s := (cross t ((cols d).erase (0,0))).map shuffle
  have mem (r c : Pair) : (r,c) ∈ s ↔
      r ∈ rows d ∧ c ∈ cols d ∧ r.1 ≠ c.1 ∧ (r.2,c.2) ≠ (0,0) := by
    constructor
    · intro m
      obtain ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,a,e⟩ := List.mem_map.mp m
      simp [shuffle] at e
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨p,q⟩ := cmem.mp a
      obtain ⟨b,n⟩ := (mt _).mp p
      rw [dm _ b] at n
      obtain ⟨f,y⟩ := (knd d).mem_erase_iff.mp q
      simp [rows,cols] at b y ⊢
      grind
    · rintro ⟨hr,hc,n,e⟩
      simp [rows,cols] at hr hc
      have b : (r.1,c.1) ∈ rows d := by simp [rows,hr,hc]
      refine List.mem_map.mpr ⟨((r.1,c.1),(r.2,c.2)),cmem.mpr ⟨(mt _).mpr
        ⟨b,fun z => n ((dm _ b).mp z)⟩,(knd d).mem_erase_iff.mpr ⟨e,?_⟩⟩,rfl⟩
      simp [cols,hr,hc]
  refine ⟨s,⟨ndmap (cnd nt ((knd d).erase _)) (fun i j e => congrArg shuffle e),?_⟩,?_,?_⟩
  · rintro ⟨r,c⟩ m
    exact cmem.mpr ⟨((mem r c).mp m).1,((mem r c).mp m).2.1⟩
  · intro g h v w ag
    have diagOnly (r c : Pair) (hr : r ∈ rows d) (hc : c ∈ cols d)
        (ne : g (r,c) ≠ h (r,c)) : r.1 = c.1 := by
      apply Classical.byContradiction
      intro n
      have hole (i j : Pair) (a : i ∈ rows d) (b : j ∈ cols d) (f : i.1 ≠ j.1)
          (k : g (i,j) ≠ h (i,j)) : (i.2,j.2) = (0,0) :=
        Classical.byContradiction fun e => k (ag _ ((mem i j).mpr ⟨a,b,f,e⟩))
      have z := hole r c hr hc n ne
      obtain ⟨hu,hx⟩ := ibox d hr hc
      obtain ⟨y,hy,e,ny⟩ := locate v w hu hx ne
      obtain ⟨⟨i,j⟩,m,rfl⟩ := List.mem_map.mp hy
      simp [rows,cols] at hr hc m
      have a := hole (r.1,i) (c.1,j) (by simp [rows,hr,m]) (by simp [cols,hc,m]) n ny
      have eq : ((r.1,i),(c.1,j)) = (r,c) := by grind
      rw [eq] at e
      exact ne e.symm
    rintro ⟨r,c⟩ m
    obtain ⟨hr,hc⟩ := cmem.mp m
    apply Classical.byContradiction
    intro ne
    have z := diagOnly r c hr hc ne
    obtain ⟨y,hy,e,ny⟩ := locate v w (.inl ⟨r,hr,rfl⟩) ((rm d).mpr hc) ne
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨x,hx,f,nx⟩ := locate v w (.inr (.inl ⟨c,hc,rfl⟩)) ((km d).mpr hr) ne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have a := diagOnly r j hr hj ny
    have b := diagOnly i c hi hc nx
    obtain ⟨u,p⟩ := ibox d hr hj
    have q := (ibox d hi hc).2
    rw [show i.1 = r.1 from b.trans z.symm,show c.1 = j.1 from z.symm.trans a] at q
    have eq := injMap h _ ((w _ u).symm.nodup List.nodup_range) p q (e.trans f.symm)
    have : j = c := congrArg Prod.snd eq
    subst j
    exact ne e.symm
  · simp [s,lt,List.length_erase_of_mem (c0 d),rl,cl]
#print axioms c1
end Gen
