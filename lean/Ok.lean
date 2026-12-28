import Count
-- 完成盤の判定を「各ハウスで単射」の形に言い換え、盤の付け替え・転置・2数字の交換を扱う。
namespace Gen
set_option maxHeartbeats 2000000

def RowOk (d : Size) (r : Pair) := r.1 < d.b ∧ r.2 < d.a
def ColOk (d : Size) (c : Pair) := c.1 < d.a ∧ c.2 < d.b

/-- 値が N 未満で、行・列・箱のそれぞれで単射な盤。 -/
structure Ok (d : Size) (g : Grid) : Prop where
  lt : ∀ r c, RowOk d r → ColOk d c → g (r,c) < N d
  row : ∀ r c c', RowOk d r → ColOk d c → ColOk d c' → g (r,c) = g (r,c') → c = c'
  col : ∀ r r' c, RowOk d r → RowOk d r' → ColOk d c → g (r,c) = g (r',c) → r = r'
  box : ∀ r r' c c', RowOk d r → RowOk d r' → ColOk d c → ColOk d c' →
    r.1 = r'.1 → c.1 = c'.1 → g (r,c) = g (r',c') → r = r' ∧ c = c'

variable {d : Size}

theorem memR {r : Pair} : r ∈ rows d ↔ RowOk d r := by
  obtain ⟨i,j⟩ := r; simp [rows,RowOk]
theorem memC {c : Pair} : c ∈ cols d ↔ ColOk d c := by
  obtain ⟨i,j⟩ := c; simp [cols,ColOk]
theorem memCells {p : Cell} : p ∈ cells d ↔ RowOk d p.1 ∧ ColOk d p.2 := by
  obtain ⟨r,c⟩ := p; simp only [cells,cmem,memR,memC]

-- 鳩の巣: 重複なく n 未満の値を n 個並べると、n 未満の値をすべて含む。
theorem pig : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    l.length ≤ n ∧ (l.length = n → ∀ m, m < n → m ∈ l)
  | 0, l, _, h => by
    cases l with
    | nil => simp
    | cons a t => exact absurd (h a (by simp)) (Nat.not_lt_zero _)
  | n+1, l, nd, h => by
    by_cases m : n ∈ l
    · have nd' := nd.erase n
      have h' : ∀ x ∈ l.erase n, x < n := by
        intro x hx
        obtain ⟨ne,xl⟩ := nd.mem_erase_iff.mp hx
        have := h x xl; omega
      obtain ⟨le,full⟩ := pig n _ nd' h'
      rw [List.length_erase_of_mem m] at le full
      refine ⟨by omega,fun e k hk => ?_⟩
      by_cases kn : k = n
      · exact kn ▸ m
      · exact List.mem_of_mem_erase (full (by omega) k (by omega))
    · have h' : ∀ x ∈ l, x < n := by
        intro x hx
        have := h x hx
        have : x ≠ n := fun e => m (e ▸ hx)
        omega
      have := (pig n l nd h').1
      exact ⟨by omega,fun e => by omega⟩

theorem permRange {l : List Nat} {n : Nat} (nd : l.Nodup) (h : ∀ x ∈ l, x < n)
    (len : l.length = n) : l.Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro m
  rw [List.mem_range]
  exact ⟨h m,fun hm => (pig n l nd h).2 len m hm⟩

theorem mapNodup {α β : Type} {l : List α} {f : α → β}
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨fun m => ?_,ih (fun x hx y hy e => inj x (by simp [hx]) y (by simp [hy]) e) nt⟩
    obtain ⟨y,hy,e⟩ := List.mem_map.mp m
    exact na ((inj a (by simp) y (by simp [hy]) e.symm) ▸ hy)

theorem okValid {g : Grid} (h : Ok d g) : Valid d g := by
  intro u hu
  rcases hu with ⟨r,hr,rfl⟩|⟨c,hc,rfl⟩|⟨p,hp,rfl⟩
  · have hr := memR.mp hr
    rw [row,List.map_map]
    refine permRange (mapNodup ?_ (knd d)) ?_ (by simp [cl])
    · intro x hx y hy e
      exact h.row r x y hr (memC.mp hx) (memC.mp hy) e
    · intro x hx
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      exact h.lt r c hr (memC.mp hc)
  · have hc := memC.mp hc
    rw [col,List.map_map]
    refine permRange (mapNodup ?_ (rnd d)) ?_ (by simp [rl])
    · intro x hx y hy e
      exact h.col x y c (memR.mp hx) (memR.mp hy) hc e
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact h.lt r c (memR.mp hr) hc
  · have hp := memR.mp hp
    rw [box,List.map_map]
    have rk : ∀ t ∈ cols d, RowOk d (p.1,t.1) ∧ ColOk d (p.2,t.2) := by
      intro t ht
      have := memC.mp ht
      exact ⟨⟨hp.1,this.1⟩,⟨hp.2,this.2⟩⟩
    refine permRange (mapNodup ?_ (knd d)) ?_ (by simp [cl])
    · intro x hx y hy e
      obtain ⟨a,b⟩ := h.box _ _ _ _ (rk x hx).1 (rk y hy).1 (rk x hx).2 (rk y hy).2 rfl rfl e
      obtain ⟨x1,x2⟩ := x
      obtain ⟨y1,y2⟩ := y
      simp only [Prod.mk.injEq] at a b
      simp [a.2,b.2]
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact h.lt _ _ (rk t ht).1 (rk t ht).2

/-! ## 盤の付け替え（帯の置換と帯内の行の置換、縦帯と縦帯内の列の置換） -/

/-- F は外側の番号 (< n) の置換、f i は内側の番号 (< m) の置換。 -/
structure Re (n m : Nat) (F : Nat → Nat) (f : Nat → Nat → Nat) : Prop where
  Fl : ∀ i, i < n → F i < n
  Fi : ∀ i i', i < n → i' < n → F i = F i' → i = i'
  fl : ∀ i j, i < n → j < m → f i j < m
  fi : ∀ i j j', i < n → j < m → j' < m → f i j = f i j' → j = j'

def ap (F : Nat → Nat) (f : Nat → Nat → Nat) (p : Pair) : Pair := (F p.1, f p.1 p.2)

theorem Re.ok {n m F f} (R : Re n m F f) {p : Pair} (h : p.1 < n ∧ p.2 < m) :
    (ap F f p).1 < n ∧ (ap F f p).2 < m := ⟨R.Fl _ h.1,R.fl _ _ h.1 h.2⟩

theorem Re.inj {n m F f} (R : Re n m F f) {p q : Pair} (hp : p.1 < n ∧ p.2 < m)
    (hq : q.1 < n ∧ q.2 < m) (e : ap F f p = ap F f q) : p = q := by
  obtain ⟨p1,p2⟩ := p
  obtain ⟨q1,q2⟩ := q
  simp only [ap,Prod.mk.injEq] at e hp hq
  have a := R.Fi _ _ hp.1 hq.1 e.1
  subst a
  rw [R.fi _ _ _ hp.1 hp.2 hq.2 e.2]

def reGrid (g : Grid) (F : Nat → Nat) (f : Nat → Nat → Nat) (G : Nat → Nat)
    (e : Nat → Nat → Nat) : Grid := fun p => g (ap F f p.1, ap G e p.2)

theorem Ok.re {g : Grid} (h : Ok d g) {F f G e} (R : Re d.b d.a F f) (C : Re d.a d.b G e) :
    Ok d (reGrid g F f G e) where
  lt r c hr hc := h.lt _ _ (R.ok hr) (C.ok hc)
  row r c c' hr hc hc' eq := C.inj hc hc' (h.row _ _ _ (R.ok hr) (C.ok hc) (C.ok hc') eq)
  col r r' c hr hr' hc eq := R.inj hr hr' (h.col _ _ _ (R.ok hr) (R.ok hr') (C.ok hc) eq)
  box r r' c c' hr hr' hc hc' b1 b2 eq := by
    obtain ⟨x,y⟩ := h.box _ _ _ _ (R.ok hr) (R.ok hr') (C.ok hc) (C.ok hc')
      (by simp [ap,b1]) (by simp [ap,b2]) eq
    exact ⟨R.inj hr hr' x,C.inj hc hc' y⟩

/-! ## 転置 -/

def Size.tr (d : Size) : Size := ⟨d.b,d.a,d.hb,d.ha⟩
theorem ntr : N d.tr = N d := by simp [N,Size.tr,Nat.mul_comm]

def trGrid (g : Grid) : Grid := fun p => g (p.2,p.1)

theorem Ok.tr {g : Grid} (h : Ok d.tr g) : Ok d (trGrid g) where
  lt r c hr hc := ntr (d := d) ▸ h.lt c r hc hr
  row r c c' hr hc hc' eq := h.col c c' r hc hc' hr eq
  col r r' c hr hr' hc eq := h.row c r r' hc hr hr' eq
  box r r' c c' hr hr' hc hc' b1 b2 eq := by
    obtain ⟨x,y⟩ := h.box c c' r r' hc hc' hr hr' b2 b1 eq
    exact ⟨y,x⟩

/-! ## 2つの数字の交換 -/

def sw (p q x : Nat) : Nat := if x = p then q else if x = q then p else x

theorem swInj {p q x y : Nat} (e : sw p q x = sw p q y) : x = y := by
  unfold sw at e; grind
theorem swLt {p q x n : Nat} (hp : p < n) (hq : q < n) (hx : x < n) : sw p q x < n := by
  unfold sw; grind
@[simp] theorem swL (p q : Nat) : sw p q p = q := by simp [sw]
@[simp] theorem swR (p q : Nat) : sw p q q = p := by unfold sw; grind

def swapGrid (g : Grid) (D : List Cell) (x y : Nat) : Grid :=
  fun p => if p ∈ D then sw x y (g p) else g p

theorem Ok.swap {g : Grid} (h : Ok d g) (D : List Cell) (x y : Nat) (hx : x < N d) (hy : y < N d)
    (hD : ∀ p ∈ D, RowOk d p.1 ∧ ColOk d p.2)
    (pr : ∀ p ∈ D, ∃ q ∈ D, q.1 = p.1 ∧ g q = sw x y (g p))
    (pc : ∀ p ∈ D, ∃ q ∈ D, q.2 = p.2 ∧ g q = sw x y (g p))
    (pb : ∀ p ∈ D, ∃ q ∈ D, q.1.1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ g q = sw x y (g p)) :
    Ok d (swapGrid g D x y) where
  lt r c hr hc := by
    unfold swapGrid; split
    · exact swLt hx hy (h.lt r c hr hc)
    · exact h.lt r c hr hc
  row r c c' hr hc hc' eq := by
    unfold swapGrid at eq
    by_cases m : (r,c) ∈ D <;> by_cases m' : (r,c') ∈ D <;> simp only [m,m',ite_true,ite_false] at eq
    · exact h.row r c c' hr hc hc' (swInj eq)
    · obtain ⟨q,hq,e1,e2⟩ := pr _ m
      obtain ⟨q1,q2⟩ := q
      simp only at e1; subst e1
      have := h.row _ _ _ hr (hD _ hq).2 hc' (e2.trans eq)
      subst this; exact absurd hq m'
    · obtain ⟨q,hq,e1,e2⟩ := pr _ m'
      obtain ⟨q1,q2⟩ := q
      simp only at e1; subst e1
      have := h.row _ _ _ hr (hD _ hq).2 hc (e2.trans eq.symm)
      subst this; exact absurd hq m
    · exact h.row r c c' hr hc hc' eq
  col r r' c hr hr' hc eq := by
    unfold swapGrid at eq
    by_cases m : (r,c) ∈ D <;> by_cases m' : (r',c) ∈ D <;> simp only [m,m',ite_true,ite_false] at eq
    · exact h.col r r' c hr hr' hc (swInj eq)
    · obtain ⟨q,hq,e1,e2⟩ := pc _ m
      obtain ⟨q1,q2⟩ := q
      simp only at e1; subst e1
      have := h.col _ _ _ (hD _ hq).1 hr' hc (e2.trans eq)
      subst this; exact absurd hq m'
    · obtain ⟨q,hq,e1,e2⟩ := pc _ m'
      obtain ⟨q1,q2⟩ := q
      simp only at e1; subst e1
      have := h.col _ _ _ (hD _ hq).1 hr hc (e2.trans eq.symm)
      subst this; exact absurd hq m
    · exact h.col r r' c hr hr' hc eq
  box r r' c c' hr hr' hc hc' b1 b2 eq := by
    unfold swapGrid at eq
    by_cases m : (r,c) ∈ D <;> by_cases m' : (r',c') ∈ D <;> simp only [m,m',ite_true,ite_false] at eq
    · exact h.box r r' c c' hr hr' hc hc' b1 b2 (swInj eq)
    · obtain ⟨q,hq,e1,e2,e3⟩ := pb _ m
      have := h.box _ _ _ _ (hD _ hq).1 hr' (hD _ hq).2 hc' (e1.trans b1) (e2.trans b2) (e3.trans eq)
      obtain ⟨q1,q2⟩ := q
      simp only [] at this
      obtain ⟨rfl,rfl⟩ := this
      exact absurd hq m'
    · obtain ⟨q,hq,e1,e2,e3⟩ := pb _ m'
      have := h.box _ _ _ _ (hD _ hq).1 hr (hD _ hq).2 hc (e1.trans b1.symm) (e2.trans b2.symm)
        (e3.trans eq.symm)
      obtain ⟨q1,q2⟩ := q
      simp only [] at this
      obtain ⟨rfl,rfl⟩ := this
      exact absurd hq m
    · exact h.box r r' c c' hr hr' hc hc' b1 b2 eq

end Gen
