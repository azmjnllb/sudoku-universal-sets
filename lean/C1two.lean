import C1b
-- 姉妹予想 C1 の m=2 の上界（ノート第3節）：2×b ブロック（a=2, b≥3）で
-- (b−1)(4b−3) マスの普遍配置がある。
namespace Gen
set_option maxHeartbeats 8000000

variable {d : Size}

/-! ## 一般の補題 -/

theorem surj {g : Grid} (v : Valid d g) {u} (hu : House d u) {z} (hz : z < N d) :
    ∃ y ∈ u, g y = z := by
  obtain ⟨y,hy,e⟩ := List.mem_map.mp ((v u hu).mem_iff.mpr (List.mem_range.mpr hz))
  exact ⟨y,hy,e⟩

/-- ハウスの中で2マス以外が一致し、片方が異なれば、2マスの値が入れ替わっている。 -/
theorem sw2 {g h : Grid} (v : Valid d g) (w : Valid d h) {u} (hu : House d u) {x1 x2}
    (h1 : x1 ∈ u) (h2 : x2 ∈ u) (n12 : x1 ≠ x2) (rest : ∀ y ∈ u, y ≠ x1 → y ≠ x2 → g y = h y)
    (dx : g x1 ≠ h x1) : h x2 = g x1 ∧ h x1 = g x2 := by
  obtain ⟨y,hy,e,ny⟩ := locate v w hu h1 dx
  have a : h x2 = g x1 := by
    by_cases y1 : y = x1
    · subst y1; exact absurd e.symm dx
    · by_cases y2 : y = x2
      · subst y2; exact e
      · exact absurd (rest y hy y1 y2) ny
  refine ⟨a,?_⟩
  have ne : g x1 ≠ g x2 := fun q =>
    n12 (injMap g u ((v u hu).symm.nodup List.nodup_range) h1 h2 q)
  obtain ⟨y',hy',e',ny'⟩ := locate v w hu h2 (fun q => ne (q.trans a).symm)
  by_cases y1 : y' = x1
  · subst y1; exact e'
  · by_cases y2 : y' = x2
    · subst y2; exact absurd e'.symm ny'
    · exact absurd (rest y' hy' y1 y2) ny'

/-- 帯 i の縦帯 k の外が一致していれば、各数字の箱 (i,k) 内の行は両盤で同じ。 -/
theorem rowFix {g h : Grid} (v : Valid d g) (w : Valid d h) {i k : Nat}
    (out : ∀ j k' l, j < d.a → k' < d.a → l < d.b → k' ≠ k → g ((i,j),(k',l)) = h ((i,j),(k',l)))
    {j j' l l' : Nat} (hi : i < d.b) (hj : j < d.a) (hj' : j' < d.a) (hk : k < d.a)
    (hl : l < d.b) (hl' : l' < d.b) (e : g ((i,j),(k,l)) = h ((i,j'),(k,l'))) : j = j' := by
  have og := okOfValid v
  have oh := okOfValid w
  obtain ⟨y,hy,ey⟩ := surj w (.inl ⟨(i,j),memR.mpr ⟨hi,hj⟩,rfl⟩) (og.lt (i,j) (k,l) ⟨hi,hj⟩ ⟨hk,hl⟩)
  obtain ⟨⟨k'',l''⟩,hc,rfl⟩ := List.mem_map.mp hy
  have hc := memC.mp hc
  by_cases kk : k'' = k
  · subst kk
    have := oh.box (i,j) (i,j') (k'',l'') (k'',l') ⟨hi,hj⟩ ⟨hi,hj'⟩ hc ⟨hk,hl'⟩ rfl rfl (ey.trans e)
    exact congrArg Prod.snd this.1
  · have := og.row (i,j) (k'',l'') (k,l) ⟨hi,hj⟩ hc ⟨hk,hl⟩
      ((out j k'' l'' hj hc.1 hc.2 kk).trans ey)
    exact absurd (congrArg Prod.fst this) kk

/-- 箱 (i0,k0) の外がすべて一致すれば、全体が一致する。 -/
theorem boxFix {g h : Grid} (v : Valid d g) (w : Valid d h) {i0 k0 : Nat}
    (off : ∀ r c, RowOk d r → ColOk d c → (r.1,c.1) ≠ (i0,k0) → g (r,c) = h (r,c)) :
    ∀ p ∈ cells d, g p = h p := by
  rintro ⟨r,c⟩ m
  obtain ⟨hr,hc⟩ := memCells.mp m
  apply Classical.byContradiction
  intro ne
  have z : (r.1,c.1) = (i0,k0) := Classical.byContradiction fun n => ne (off r c hr hc n)
  obtain ⟨y,hy,e,ny⟩ := locate v w (.inl ⟨r,memR.mpr hr,rfl⟩) ((rm d).mpr (memC.mpr hc)) ne
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  obtain ⟨x,hx,f,nx⟩ := locate v w (.inr (.inl ⟨c,memC.mpr hc,rfl⟩)) ((km d).mpr (memR.mpr hr)) ne
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have a : (r.1,j.1) = (i0,k0) := Classical.byContradiction fun n => ny (off r j hr (memC.mp hj) n)
  have b : (i.1,c.1) = (i0,k0) := Classical.byContradiction fun n => nx (off i c (memR.mp hi) hc n)
  simp only [Prod.mk.injEq] at z a b
  obtain ⟨u,p⟩ := ibox d (memR.mpr hr) hj
  have q := (ibox d hi (memC.mpr hc)).2
  rw [show i.1 = r.1 by omega,show c.1 = j.1 by omega] at q
  have eq := injMap h _ ((w _ u).symm.nodup List.nodup_range) p q (e.trans f.symm)
  have : j = c := congrArg Prod.snd eq
  subst j
  exact ne e.symm

/-- a=2 の列で、帯 t の2マスと、帯 t の外の1マス Z（g で x、h で y）だけが異なりうるなら、
帯 t のある行 p で g が y、h が x になり、もう一方の行は一致する。 -/
theorem colStep {g h : Grid} (v : Valid d g) (w : Valid d h) (ha2 : d.a = 2) {t : Nat} {c : Pair}
    (ht : t < d.b) (hc : ColOk d c) {Z : Pair} (hZr : RowOk d Z) (hZt : Z.1 ≠ t) {x y : Nat}
    (gZ : g (Z,c) = x) (hZ : h (Z,c) = y) (xy : x ≠ y)
    (rest : ∀ r, RowOk d r → r.1 ≠ t → r ≠ Z → g (r,c) = h (r,c))
    (out : ∀ j k' l, j < d.a → k' < d.a → l < d.b → k' ≠ c.1 →
      g ((t,j),(k',l)) = h ((t,j),(k',l))) :
    ∃ p, p < 2 ∧ g ((t,p),c) = y ∧ h ((t,p),c) = x ∧ g ((t,1-p),c) = h ((t,1-p),c) := by
  have og := okOfValid v
  have oh := okOfValid w
  have cH : House d (col d c) := .inr (.inl ⟨c,memC.mpr hc,rfl⟩)
  have cm : ∀ r, RowOk d r → (r,c) ∈ col d c := fun r hr => (km d).mpr (memR.mpr hr)
  have rt : ∀ j, j < 2 → RowOk d (t,j) := fun j hj => ⟨ht,by omega⟩
  -- h の x は帯 t にある
  obtain ⟨y0,hy0,e0⟩ := surj w cH (gZ ▸ og.lt Z c hZr hc)
  obtain ⟨r0,hr0,rfl⟩ := List.mem_map.mp hy0
  have hr0 := memR.mp hr0
  have r0t : r0.1 = t := by
    apply Classical.byContradiction; intro n
    by_cases rz : r0 = Z
    · subst rz; exact xy (e0.symm.trans hZ)
    · have := og.col r0 Z c hr0 hZr hc ((rest r0 hr0 n rz).trans (e0.trans gZ.symm))
      exact rz this
  obtain ⟨t',q⟩ := r0
  simp only at r0t; subst r0t
  -- g の y も帯 t にある
  obtain ⟨y1,hy1,e1⟩ := surj v cH (hZ ▸ oh.lt Z c hZr hc)
  obtain ⟨r1,hr1,rfl⟩ := List.mem_map.mp hy1
  have hr1 := memR.mp hr1
  have r1t : r1.1 = t' := by
    apply Classical.byContradiction; intro n
    by_cases rz : r1 = Z
    · subst rz; exact xy (gZ.symm.trans e1)
    · have := oh.col r1 Z c hr1 hZr hc ((rest r1 hr1 n rz).symm.trans (e1.trans hZ.symm))
      exact rz this
  obtain ⟨t'',p⟩ := r1
  simp only at r1t; subst r1t
  have hq : q < 2 := ha2 ▸ hr0.2
  have hp : p < 2 := ha2 ▸ hr1.2
  have zt : ∀ j, (t'',j) ≠ Z := fun j e => hZt (by rw [← e])
  -- p = q
  have pq : p = q := by
    apply Classical.byContradiction; intro n
    have gq : g ((t'',q),c) ≠ h ((t'',q),c) := by
      rw [e0]; intro e
      exact zt q (og.col _ _ c (rt q hq) hZr hc (e.trans gZ.symm))
    obtain ⟨y',hy',e',ny'⟩ := locate v w cH (cm _ (rt q hq)) gq
    obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hy'
    have hr' := memR.mp hr'
    by_cases rz : r' = Z
    · subst rz
      have := og.col _ _ c (rt q hq) (rt p hp) hc (e'.symm.trans (hZ.trans e1.symm))
      simp at this; omega
    · by_cases r1 : r'.1 = t''
      · obtain ⟨t3,p''⟩ := r'
        simp only at r1; subst t3
        have hp'' : p'' < 2 := ha2 ▸ hr'.2
        by_cases e2 : p'' = q
        · subst e2; exact ny' e'.symm
        · have : p'' = p := by omega
          subst this
          have := rowFix v w (k := c.1) out ht (by omega) (by omega) hc.1 hc.2 hc.2
            (show g ((t'',q),(c.1,c.2)) = h ((t'',p''),(c.1,c.2)) from e'.symm)
          omega
      · exact ny' (rest r' hr' r1 rz)
  subst pq
  refine ⟨p,hp,e1,e0,?_⟩
  apply Classical.byContradiction; intro dx
  obtain ⟨y',hy',e',ny'⟩ := locate v w cH (cm _ (rt (1-p) (by omega))) dx
  obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hy'
  have hr' := memR.mp hr'
  by_cases rz : r' = Z
  · subst rz
    have := og.col _ _ c (rt (1-p) (by omega)) (rt p hp) hc (e'.symm.trans (hZ.trans e1.symm))
    simp at this; omega
  · by_cases r1 : r'.1 = t''
    · obtain ⟨t3,p''⟩ := r'
      simp only at r1; subst t3
      have hp'' : p'' < 2 := ha2 ▸ hr'.2
      by_cases e2 : p'' = 1 - p
      · subst e2; exact ny' e'.symm
      · have : p'' = p := by omega
        subst this
        exact zt (1-p'') (og.col _ _ c (rt (1-p'') (by omega)) hZr hc (e'.symm.trans (e0.trans gZ.symm)))
    · exact ny' (rest r' hr' r1 rz)

/-- a=2 の列で、帯 t の2マス以外が一致し、帯 t の箱の外も一致すれば、2マスも一致する。 -/
theorem col2 {g h : Grid} (v : Valid d g) (w : Valid d h) (ha2 : d.a = 2) {t : Nat} {c : Pair}
    (ht : t < d.b) (hc : ColOk d c)
    (rest : ∀ r, RowOk d r → r.1 ≠ t → g (r,c) = h (r,c))
    (out : ∀ j k' l, j < d.a → k' < d.a → l < d.b → k' ≠ c.1 →
      g ((t,j),(k',l)) = h ((t,j),(k',l))) :
    ∀ j, j < 2 → g ((t,j),c) = h ((t,j),c) := by
  intro j hj
  apply Classical.byContradiction; intro dx
  obtain ⟨y',hy',e',ny'⟩ := locate v w (.inr (.inl ⟨c,memC.mpr hc,rfl⟩))
    ((km d).mpr (memR.mpr ⟨ht,by omega⟩)) dx
  obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hy'
  have hr' := memR.mp hr'
  by_cases r1 : r'.1 = t
  · obtain ⟨t3,p''⟩ := r'
    simp only at r1; subst t3
    have := rowFix v w (k := c.1) out ht (by omega) hr'.2 hc.1 hc.2 hc.2
      (show g ((t,j),(c.1,c.2)) = h ((t,p''),(c.1,c.2)) from e'.symm)
    subst this; exact ny' e'.symm
  · exact ny' (rest r' hr' r1)

/-! ## 隠すマス -/

/-- 2×b（a=2）の隠すマス T（計 7b−3）。成分 (帯 i, 行 j, 縦帯 k, 列 l)。 -/
def HT (B i j k l : Nat) : Prop :=
  (i = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 0) ∨
  (1 ≤ i ∧ i + 2 ≤ B ∧ k = 1 ∧ (l = i ∨ l = i + 1)) ∨
  (1 ≤ i ∧ i + 2 ≤ B ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 1 ∧ k = 1 ∧ l = 0) ∨
  (i + 1 = B ∧ ((j = 0 ∧ k = 0 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 1) ∨
    (j = 0 ∧ k = 1 ∧ l = 1) ∨ (j = 1 ∧ k = 1 ∧ l + 1 = B)))
/-- 1マスだけの箱を除いた、未決定のマス。 -/
def UT (B i j k l : Nat) : Prop :=
  (i = 0 ∧ k = 0) ∨
  (1 ≤ i ∧ i + 2 ≤ B ∧ k = 1 ∧ (l = i ∨ l = i + 1)) ∨ (i = 1 ∧ k = 1 ∧ l = 0) ∨
  (i + 1 = B ∧ ((j = 0 ∧ k = 0 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 1) ∨
    (j = 0 ∧ k = 1 ∧ l = 1) ∨ (j = 1 ∧ k = 1 ∧ l + 1 = B)))

instance (B i j k l : Nat) : Decidable (HT B i j k l) := by unfold HT; infer_instance
def HidT (d : Size) (p : Cell) : Prop := HT d.b p.1.1 p.1.2 p.2.1 p.2.2
instance : DecidablePred (HidT d) := fun p => by unfold HidT HT; infer_instance

def visT (d : Size) : List Cell := (cells d).filter fun p => !decide (HidT d p)
theorem memVisT {p : Cell} : p ∈ visT d ↔ p ∈ cells d ∧ ¬ HidT d p := by simp [visT]

/-! ## 普遍性 -/

theorem universalT (ha2 : d.a = 2) (hb3 : 3 ≤ d.b) : Universal d (visT d) := by
  intro g h v w ag
  have og := okOfValid v
  have oh := okOfValid w
  have hb := d.hb
  have vz : ∀ i j k l, i < d.b → j < 2 → k < 2 → l < d.b → ¬ HT d.b i j k l →
      g ((i,j),(k,l)) = h ((i,j),(k,l)) := fun i j k l hi hj hk hl hn =>
    ag _ (memVisT.mpr ⟨memCells.mpr ⟨⟨hi,show j < d.a by omega⟩,⟨show k < d.a by omega,hl⟩⟩,hn⟩)
  -- 1マスだけの箱
  have s1 : ∀ i, 1 ≤ i → i + 2 ≤ d.b → g ((i,0),(0,0)) = h ((i,0),(0,0)) := by
    intro i h1 h2
    obtain ⟨hu,hx⟩ := ibox d (r := (i,0)) (c := (0,0)) (memR.mpr ⟨by omega,by omega⟩)
      (memC.mpr ⟨by omega,by omega⟩)
    apply lastG v w hu hx
    intro y hy ne
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    have := ht.1
    have : ¬ (t1 = 0 ∧ t2 = 0) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
    exact vz _ _ _ _ (by omega) (by omega) (by omega) ht.2 (by simp only [HT]; omega)
  have s2 : g ((0,0),(1,0)) = h ((0,0),(1,0)) := by
    obtain ⟨hu,hx⟩ := ibox d (r := (0,0)) (c := (1,0)) (memR.mpr ⟨by omega,by omega⟩)
      (memC.mpr ⟨by omega,by omega⟩)
    apply lastG v w hu hx
    intro y hy ne
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    have := ht.1
    have : ¬ (t1 = 0 ∧ t2 = 0) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
    exact vz _ _ _ _ (by omega) (by omega) (by omega) ht.2 (by simp only [HT]; omega)
  have kn : ∀ i j k l, i < d.b → j < 2 → k < 2 → l < d.b → ¬ UT d.b i j k l →
      g ((i,j),(k,l)) = h ((i,j),(k,l)) := by
    intro i j k l hi hj hk hl hn
    by_cases hh : HT d.b i j k l
    · have : (i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 0) ∨ (1 ≤ i ∧ i + 2 ≤ d.b ∧ j = 0 ∧ k = 0 ∧ l = 0) := by
        simp only [HT,UT] at hh hn; omega
      rcases this with ⟨rfl,rfl,rfl,rfl⟩|⟨a,b,rfl,rfl,rfl⟩
      · exact s2
      · exact s1 i a b
    · exact vz i j k l hi hj hk hl hh
  have outT : ∀ t j k' l, 1 ≤ t → t + 2 ≤ d.b → j < d.a → k' < d.a → l < d.b → k' ≠ 1 →
      g ((t,j),(k',l)) = h ((t,j),(k',l)) := fun t j k' l a b hj hk hl n =>
    kn _ _ _ _ (by omega) (by omega) (by omega) hl (by simp only [UT]; omega)
  -- 帯1の列 0′
  have c10 : ∀ j, j < 2 → g ((1,j),(1,0)) = h ((1,j),(1,0)) :=
    col2 v w ha2 (t := 1) (c := (1,0)) (by omega) ⟨by omega,by omega⟩
      (fun ⟨i,j⟩ hr n => by
        simp only [RowOk] at hr n
        exact kn _ _ _ _ hr.1 (by omega) (by omega) (by omega) (by simp only [UT]; omega))
      (fun j k' l hj hk hl n => outT 1 j k' l (by omega) (by omega) hj hk hl n)
  -- 帯 b−1 の4マス
  have rowOf : ∀ i j, i < d.b → j < 2 → ∀ y ∈ row d (i,j), ∃ k l, k < 2 ∧ l < d.b ∧ y = ((i,j),(k,l)) := by
    intro i j _ _ y hy
    obtain ⟨⟨k,l⟩,hc,rfl⟩ := List.mem_map.mp hy
    have hc := memC.mp hc
    exact ⟨k,l,by have := hc.1; omega,hc.2,rfl⟩
  have rowH : ∀ i j, i < d.b → j < 2 → House d (row d (i,j)) := fun i j hi hj =>
    .inl ⟨(i,j),memR.mpr ⟨hi,by omega⟩,rfl⟩
  have rowM : ∀ i j k l, i < d.b → j < 2 → k < 2 → l < d.b → ((i,j),(k,l)) ∈ row d (i,j) :=
    fun i j k l _ _ hk hl => (rm d).mpr (memC.mpr ⟨by omega,hl⟩)
  have boxB := ibox d (r := (d.b-1,1)) (c := (0,1)) (memR.mpr ⟨by omega,by omega⟩)
    (memC.mpr ⟨by omega,by omega⟩)
  have boxP : ((d.b-1,0),(0,0)) ∈ box d (d.b-1,0) := (bm d).mpr (memC.mpr ⟨by omega,by omega⟩)
  have boxOf : ∀ y ∈ box d (d.b-1,0), ∃ j l, j < 2 ∧ l < d.b ∧ y = ((d.b-1,j),(0,l)) := by
    intro y hy
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    exact ⟨t1,t2,by have := ht.1; omega,ht.2,rfl⟩
  have Bk : ∀ i j k l, i < d.b → j < 2 → k < 2 → l < d.b → RowOk d (i,j) ∧ ColOk d (k,l) :=
    fun i j k l hi hj hk hl => ⟨⟨hi,by omega⟩,⟨by omega,hl⟩⟩
  by_cases cP : g ((d.b-1,0),(0,0)) = h ((d.b-1,0),(0,0))
  · ---------------- 場合1：P が一致
    have cR : g ((d.b-1,0),(1,1)) = h ((d.b-1,0),(1,1)) := by
      apply lastG v w (rowH _ _ (by omega) (by omega)) (rowM _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      intro y hy ne
      obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) (by omega) y hy
      by_cases e : k = 0 ∧ l = 0
      · obtain ⟨rfl,rfl⟩ := e; exact cP
      · have : ¬ (k = 1 ∧ l = 1) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) (by omega) hk hl (by simp only [UT]; omega)
    have cQ : g ((d.b-1,1),(0,1)) = h ((d.b-1,1),(0,1)) := by
      apply lastG v w boxB.1 boxB.2
      intro y hy ne
      obtain ⟨j,l,hj,hl,rfl⟩ := boxOf y hy
      by_cases e : j = 0 ∧ l = 0
      · obtain ⟨rfl,rfl⟩ := e; exact cP
      · have : ¬ (j = 1 ∧ l = 1) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) hj (by omega) hl (by simp only [UT]; omega)
    have cS : g ((d.b-1,1),(1,d.b-1)) = h ((d.b-1,1),(1,d.b-1)) := by
      apply lastG v w (rowH _ _ (by omega) (by omega)) (rowM _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      intro y hy ne
      obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) (by omega) y hy
      by_cases e : k = 0 ∧ l = 1
      · obtain ⟨rfl,rfl⟩ := e; exact cQ
      · have : ¬ (k = 1 ∧ l = d.b-1) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) (by omega) hk hl (by simp only [UT]; omega)
    -- 帯 m 以降がすべて一致
    let D := fun m => ∀ i j k l, m ≤ i → i < d.b → j < 2 → k < 2 → l < d.b →
      g ((i,j),(k,l)) = h ((i,j),(k,l))
    have D0 : D (d.b-1) := by
      intro i j k l h1 hi hj hk hl
      have : i = d.b-1 := by omega
      subst this
      rcases (show (j = 0 ∧ k = 0 ∧ l = 0) ∨ (j = 1 ∧ k = 0 ∧ l = 1) ∨ (j = 0 ∧ k = 1 ∧ l = 1) ∨
          (j = 1 ∧ k = 1 ∧ l = d.b-1) ∨ ¬ UT d.b (d.b-1) j k l by simp only [UT]; omega) with
        ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|n
      · exact cP
      · exact cQ
      · exact cR
      · exact cS
      · exact kn _ _ _ _ hi hj hk hl n
    have Dn : ∀ n, n + 2 ≤ d.b → D (d.b-1-n) := by
      intro n
      induction n with
      | zero => intro _; exact D0
      | succ n ih =>
        intro hn
        have Dt := ih (by omega)
        have e1 : d.b-1-n = (d.b-1-(n+1)) + 1 := by omega
        rw [e1] at Dt
        have t1 : 1 ≤ d.b-1-(n+1) := by omega
        have t2 : d.b-1-(n+1) + 2 ≤ d.b := by omega
        generalize d.b-1-(n+1) = t at Dt t1 t2 ⊢
        -- 列 (1,t+1) の帯 t
        have c1 : ∀ j, j < 2 → g ((t,j),(1,t+1)) = h ((t,j),(1,t+1)) :=
          col2 v w ha2 (t := t) (c := (1,t+1)) (by omega) ⟨by omega,by omega⟩
            (fun ⟨i,j⟩ hr n => by
              simp only [RowOk] at hr n
              by_cases it : t + 1 ≤ i
              · exact Dt i j 1 (t+1) it hr.1 (by omega) (by omega) (by omega)
              · exact kn _ _ _ _ hr.1 (by omega) (by omega) (by omega) (by simp only [UT]; omega))
            (fun j k' l hj hk hl n => outT t j k' l t1 t2 hj hk hl n)
        -- 次に列 (1,t)（行から）
        have c2 : ∀ j, j < 2 → g ((t,j),(1,t)) = h ((t,j),(1,t)) := by
          intro j hj
          apply lastG v w (rowH _ _ (by omega) hj) (rowM _ _ _ _ (by omega) hj (by omega) (by omega))
          intro y hy ne
          obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) hj y hy
          by_cases e : k = 1 ∧ l = t+1
          · obtain ⟨rfl,rfl⟩ := e; exact c1 j hj
          · by_cases e' : t = 1 ∧ k = 1 ∧ l = 0
            · obtain ⟨rfl,rfl,rfl⟩ := e'; exact c10 j hj
            · have : ¬ (k = 1 ∧ l = t) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
              exact kn _ _ _ _ (by omega) hj hk hl (by simp only [UT]; omega)
        intro i j k l h1 hi hj hk hl
        by_cases it : t + 1 ≤ i
        · exact Dt i j k l it hi hj hk hl
        · have : i = t := by omega
          subst this
          by_cases e : k = 1 ∧ l = i+1
          · obtain ⟨rfl,rfl⟩ := e; exact c1 j hj
          · by_cases e2 : k = 1 ∧ l = i
            · obtain ⟨rfl,rfl⟩ := e2; exact c2 j hj
            · by_cases e' : i = 1 ∧ k = 1 ∧ l = 0
              · obtain ⟨rfl,rfl,rfl⟩ := e'; exact c10 j hj
              · exact kn _ _ _ _ hi hj hk hl (by simp only [UT]; omega)
    have D1 : D 1 := by
      have := Dn (d.b-2) (by omega)
      rwa [show d.b-1-(d.b-2) = 1 by omega] at this
    -- 箱 (0,0) は外から決まる
    intro p hp
    apply boxFix (i0 := 0) (k0 := 0) v w ?_ p hp
    rintro ⟨i,j⟩ ⟨k,l⟩ hr hc n
    simp only [RowOk,ColOk,ne_eq,Prod.mk.injEq] at hr hc n
    by_cases i1 : 1 ≤ i
    · exact D1 i j k l i1 hr.1 (by omega) (by omega) hc.2
    · exact kn _ _ _ _ hr.1 (by omega) (by omega) hc.2 (by simp only [UT]; omega)
  · ---------------- 場合2：P が入れ替わる
    have bQ : ((d.b-1,1),(0,1)) ∈ box d (d.b-1,0) := boxB.2
    obtain ⟨hQ,hP⟩ := sw2 (u := box d (d.b-1,0)) v w boxB.1 boxP bQ (by simp)
      (fun y hy n1 n2 => by
        obtain ⟨j,l,hj,hl,rfl⟩ := boxOf y hy
        have : ¬ (j = 0 ∧ l = 0) := fun ⟨a,b⟩ => n1 (by subst a; subst b; rfl)
        have : ¬ (j = 1 ∧ l = 1) := fun ⟨a,b⟩ => n2 (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) hj (by omega) hl (by simp only [UT]; omega)) cP
    obtain ⟨x,ex⟩ : ∃ x, g ((d.b-1,0),(0,0)) = x := ⟨_,rfl⟩
    obtain ⟨y,ey⟩ : ∃ y, g ((d.b-1,1),(0,1)) = y := ⟨_,rfl⟩
    have xy : x ≠ y := fun e => by
      have := og.box (d.b-1,0) (d.b-1,1) (0,0) (0,1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
        ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ rfl rfl (ex.trans (e.trans ey.symm))
      simp at this
    -- 帯 b−1 の行
    obtain ⟨hR,hP'⟩ := sw2 v w (rowH (d.b-1) 0 (by omega) (by omega))
      (rowM _ _ 0 0 (by omega) (by omega) (by omega) (by omega))
      (rowM _ _ 1 1 (by omega) (by omega) (by omega) (by omega)) (by simp)
      (fun z hz n1 n2 => by
        obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) (by omega) z hz
        have : ¬ (k = 0 ∧ l = 0) := fun ⟨a,b⟩ => n1 (by subst a; subst b; rfl)
        have : ¬ (k = 1 ∧ l = 1) := fun ⟨a,b⟩ => n2 (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) (by omega) hk hl (by simp only [UT]; omega)) cP
    have gR : g ((d.b-1,0),(1,1)) = y := hP'.symm.trans (hP.trans ey)
    have hRx : h ((d.b-1,0),(1,1)) = x := hR.trans ex
    have hQx : h ((d.b-1,1),(0,1)) = x := hQ.trans ex
    obtain ⟨hS,hQ'⟩ := sw2 v w (rowH (d.b-1) 1 (by omega) (by omega))
      (rowM _ _ 0 1 (by omega) (by omega) (by omega) (by omega))
      (rowM _ _ 1 (d.b-1) (by omega) (by omega) (by omega) (by omega)) (by simp)
      (fun z hz n1 n2 => by
        obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) (by omega) z hz
        have : ¬ (k = 0 ∧ l = 1) := fun ⟨a,b⟩ => n1 (by subst a; subst b; rfl)
        have : ¬ (k = 1 ∧ l = d.b-1) := fun ⟨a,b⟩ => n2 (by subst a; subst b; rfl)
        exact kn _ _ _ _ (by omega) (by omega) hk hl (by simp only [UT]; omega))
      (fun e => xy (hQx.symm.trans (e.symm.trans ey)))
    have gS : g ((d.b-1,1),(1,d.b-1)) = x := hQ'.symm.trans hQx
    have hSy : h ((d.b-1,1),(1,d.b-1)) = y := hS.trans ey
    -- 縦帯1を下から上へたどる
    let Sx := fun t => ∃ p, p < 2 ∧ g ((t,p),(1,t)) = x ∧ h ((t,p),(1,t)) = y ∧
      g ((t,1-p),(1,t)) = h ((t,1-p),(1,t))
    let Ac := fun t => ∀ u, t ≤ u → u + 2 ≤ d.b →
      (∃ p, p < 2 ∧ g ((u,p),(1,u)) = x) ∧ (∃ p, p < 2 ∧ g ((u,p),(1,u+1)) = y)
    have base : Sx (d.b-1) ∧ Ac (d.b-1) :=
      ⟨⟨1,by omega,gS,hSy,kn _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by simp only [UT]; omega)⟩,fun u h1 h2 => by omega⟩
    have chain : ∀ n, n + 2 ≤ d.b → Sx (d.b-1-n) ∧ Ac (d.b-1-n) := by
      intro n
      induction n with
      | zero => intro _; exact base
      | succ n ih =>
        intro hn
        obtain ⟨⟨p,hp,gZ,hZ,oth⟩,A⟩ := ih (by omega)
        have e1 : d.b-1-n = (d.b-1-(n+1)) + 1 := by omega
        rw [e1] at gZ hZ oth A
        have t1 : 1 ≤ d.b-1-(n+1) := by omega
        have t2 : d.b-1-(n+1) + 2 ≤ d.b := by omega
        generalize d.b-1-(n+1) = t at gZ hZ oth A t1 t2 ⊢
        obtain ⟨q,hq,gq,hq',oq⟩ := colStep v w ha2 (t := t) (c := (1,t+1)) (by omega)
          ⟨by omega,by omega⟩ (Z := (t+1,p)) ⟨by omega,by omega⟩ (by simp) gZ hZ xy
          (fun ⟨i,j⟩ hr n1 n2 => by
            simp only [RowOk] at hr n1
            by_cases it : i = t+1
            · subst it
              have : j ≠ p := fun e => n2 (by rw [e])
              have : j = 1-p := by omega
              subst this; exact oth
            · exact kn _ _ _ _ hr.1 (by omega) (by omega) (by omega) (by simp only [UT]; omega))
          (fun j k' l hj hk hl n => outT t j k' l t1 t2 hj hk hl n)
        -- 行 (t,q) で入れ替え
        obtain ⟨h2,h1⟩ := sw2 v w (rowH t q (by omega) hq)
          (rowM _ _ 1 (t+1) (by omega) hq (by omega) (by omega))
          (rowM _ _ 1 t (by omega) hq (by omega) (by omega)) (by simp)
          (fun z hz n1 n2 => by
            obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) hq z hz
            have : ¬ (k = 1 ∧ l = t+1) := fun ⟨a,b⟩ => n1 (by subst a; subst b; rfl)
            have : ¬ (k = 1 ∧ l = t) := fun ⟨a,b⟩ => n2 (by subst a; subst b; rfl)
            by_cases e' : t = 1 ∧ k = 1 ∧ l = 0
            · obtain ⟨rfl,rfl,rfl⟩ := e'; exact c10 q hq
            · exact kn _ _ _ _ (by omega) hq hk hl (by simp only [UT]; omega))
          (fun e => xy (hq'.symm.trans (e.symm.trans gq)))
        have gx2 : g ((t,q),(1,t)) = x := h1.symm.trans hq'
        have o2 : g ((t,1-q),(1,t)) = h ((t,1-q),(1,t)) := by
          apply lastG v w (rowH t (1-q) (by omega) (by omega))
            (rowM _ _ 1 t (by omega) (by omega) (by omega) (by omega))
          intro z hz ne
          obtain ⟨k,l,hk,hl,rfl⟩ := rowOf _ _ (by omega) (by omega) z hz
          by_cases e : k = 1 ∧ l = t+1
          · obtain ⟨rfl,rfl⟩ := e; exact oq
          · by_cases e' : t = 1 ∧ k = 1 ∧ l = 0
            · obtain ⟨rfl,rfl,rfl⟩ := e'; exact c10 (1-q) (by omega)
            · have : ¬ (k = 1 ∧ l = t) := fun ⟨a,b⟩ => ne (by subst a; subst b; rfl)
              exact kn _ _ _ _ (by omega) (by omega) hk hl (by simp only [UT]; omega)
        refine ⟨⟨q,hq,gx2,h2.trans gq,o2⟩,fun u u1 u2 => ?_⟩
        by_cases ut : u = t
        · subst ut; exact ⟨⟨q,hq,gx2⟩,⟨q,hq,gq⟩⟩
        · exact A u (by omega) u2
    have A1 : Ac 1 := by
      have := (chain (d.b-2) (by omega)).2
      rwa [show d.b-1-(d.b-2) = 1 by omega] at this
    -- 列 (0,0)：P の入れ替わりが箱 (0,0) に伝わる
    have out00 : ∀ j k' l, j < d.a → k' < d.a → l < d.b → k' ≠ 0 →
        g ((0,j),(k',l)) = h ((0,j),(k',l)) := fun j k' l hj hk hl n =>
      kn _ _ _ _ (by omega) (by omega) (by omega) hl (by simp only [UT]; omega)
    obtain ⟨q,hq,gq,hq',_⟩ := colStep v w ha2 (t := 0) (c := (0,0)) (by omega)
      ⟨by omega,by omega⟩ (Z := (d.b-1,0)) ⟨by omega,by omega⟩ (by simp; omega) ex
      (hP.trans ey) xy
      (fun ⟨i,j⟩ hr n1 n2 => by
        simp only [RowOk] at hr n1
        have : ¬ (i = d.b-1 ∧ j = 0) := fun ⟨a,b⟩ => n2 (by subst a; subst b; rfl)
        exact kn _ _ _ _ hr.1 (by omega) (by omega) (by omega) (by simp only [UT]; omega))
      (fun j k' l hj hk hl n => out00 j k' l hj hk hl n)
    have xN : x < N d := ex ▸ og.lt _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    have yN : y < N d := ey ▸ og.lt _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    have B00 := (ibox d (r := (0,0)) (c := (0,0)) (memR.mpr ⟨by omega,by omega⟩)
      (memC.mpr ⟨by omega,by omega⟩)).1
    have B01 := (ibox d (r := (0,0)) (c := (1,0)) (memR.mpr ⟨by omega,by omega⟩)
      (memC.mpr ⟨by omega,by omega⟩)).1
    -- g の x は箱 (0,0) の行 q にある
    obtain ⟨cx,hcx,gcx⟩ := surj v B00 xN
    obtain ⟨⟨j',l'⟩,hc',rfl⟩ := List.mem_map.mp hcx
    have hc' := memC.mp hc'
    have jq : j' = q := rowFix v w (i := 0) (k := 0) out00 (by omega) hc'.1 (by omega)
      (by omega) hc'.2 (by omega) (gcx.trans hq'.symm)
    subst j'
    -- 箱 (0,1) の x と y
    obtain ⟨c1,hc1,gc1⟩ := surj v B01 xN
    obtain ⟨⟨jx,lx⟩,h1',rfl⟩ := List.mem_map.mp hc1
    have h1' := memC.mp h1'
    obtain ⟨c2,hc2,gc2⟩ := surj v B01 yN
    obtain ⟨⟨jy,ly⟩,h2',rfl⟩ := List.mem_map.mp hc2
    have h2' := memC.mp h2'
    have gc1' : g ((0,jx),(1,lx)) = x := gc1
    have gc2' : g ((0,jy),(1,ly)) = y := gc2
    have gcx' : g ((0,q),(0,l')) = x := gcx
    have := h1'.1
    have := h2'.1
    have := hc'.1
    have lx0 : lx = 0 := by
      apply Classical.byContradiction; intro n
      by_cases lb : lx + 2 ≤ d.b
      · obtain ⟨p,hp,gp⟩ := (A1 lx (by omega) lb).1
        have := og.col (0,jx) (lx,p) (1,lx) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
          ⟨by omega,h1'.2⟩ (gc1'.trans gp.symm)
        simp only [Prod.mk.injEq] at this; omega
      · have e : lx = d.b-1 := by have := h1'.2; omega
        subst e
        have := og.col (0,jx) (d.b-1,1) (1,d.b-1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
          ⟨by omega,by omega⟩ (gc1'.trans gS.symm)
        simp only [Prod.mk.injEq] at this; omega
    have ly0 : ly = 0 := by
      apply Classical.byContradiction; intro n
      by_cases l1 : ly = 1
      · subst l1
        have := og.col (0,jy) (d.b-1,0) (1,1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
          ⟨by omega,by omega⟩ (gc2'.trans gR.symm)
        simp only [Prod.mk.injEq] at this; omega
      · have := h2'.2
        obtain ⟨p,hp,gp⟩ := (A1 (ly-1) (by omega) (by omega)).2
        rw [show ly-1+1 = ly by omega] at gp
        have := og.col (0,jy) (ly-1,p) (1,ly) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
          ⟨by omega,by omega⟩ (gc2'.trans gp.symm)
        simp only [Prod.mk.injEq] at this; omega
    subst lx0 ly0
    have nx : jx ≠ q := fun e => by
      subst e
      have := og.row (0,jx) (0,l') (1,0) ⟨by omega,by omega⟩ ⟨by omega,hc'.2⟩ ⟨by omega,by omega⟩
        (gcx'.trans gc1'.symm)
      simp only [Prod.mk.injEq] at this; omega
    have ny : jy ≠ q := fun e => by
      subst e
      have := og.row (0,jy) (0,0) (1,0) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
        (gq.trans gc2'.symm)
      simp only [Prod.mk.injEq] at this; omega
    have e : jx = jy := by omega
    subst e
    exact absurd (gc1'.symm.trans gc2') xy

end Gen
