import Rinne
import C1
-- 姉妹予想 C1 の一般の上界（ノート第2節）：a≤b のとき、
-- N²−3N+a+b − a(a−1)(b−1) マスの普遍配置がある。b<a は転置で得る。
namespace Gen
set_option maxHeartbeats 4000000

variable {d : Size}

/-- 隠すマス：対角の箱 (k,k)、各箱の左上、帯 i≥a の箱 (i,0) の第0列。 -/
def HidD (d : Size) (p : Cell) : Prop :=
  p.1.1 = p.2.1 ∨ (p.1.2 = 0 ∧ p.2.2 = 0) ∨ (d.a ≤ p.1.1 ∧ p.2.1 = 0 ∧ p.2.2 = 0)
instance : DecidablePred (HidD d) := fun p => by unfold HidD; infer_instance

def visD (d : Size) : List Cell := (cells d).filter fun p => !decide (HidD d p)
theorem memVisD {p : Cell} : p ∈ visD d ↔ p ∈ cells d ∧ ¬ HidD d p := by simp [visD]

/-- ハウスの中で1マス以外が一致すれば、そのマスも一致する。 -/
theorem lastG {g h : Grid} (v : Valid d g) (w : Valid d h) {u} (hu : House d u) {x} (hx : x ∈ u)
    (rest : ∀ y ∈ u, y ≠ x → g y = h y) : g x = h x := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,hy,e,ny⟩ := locate v w hu hx ne
  by_cases yx : y = x
  · subst yx; exact ne e.symm
  · exact ny (rest y hy yx)

theorem universalD (hab : d.a ≤ d.b) : Universal d (visD d) := by
  intro g h v w ag
  have ha := d.ha
  have vz : ∀ p : Cell, RowOk d p.1 → ColOk d p.2 → ¬ HidD d p → g p = h p := fun p hr hc hn =>
    ag p (memVisD.mpr ⟨memCells.mpr ⟨hr,hc⟩,hn⟩)
  -- 1. 1マスだけ隠れた箱の左上
  have S : ∀ i k, i < d.b → k < d.a → i ≠ k → ¬ (d.a ≤ i ∧ k = 0) →
      g ((i,0),(k,0)) = h ((i,0),(k,0)) := by
    intro i k hi hk n1 n2
    obtain ⟨hu,hx⟩ := ibox d (r := (i,0)) (c := (k,0)) (memR.mpr ⟨hi,by omega⟩)
      (memC.mpr ⟨hk,by have := d.hb; omega⟩)
    apply lastG v w hu hx
    intro y hy ne
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    apply vz _ ⟨hi,ht.1⟩ ⟨hk,ht.2⟩
    simp only [HidD]
    intro hh
    rcases hh with a|⟨a,b⟩|⟨a,b,c⟩
    · exact n1 a
    · subst a; subst b; exact ne rfl
    · exact n2 ⟨a,b⟩
  -- 2. 帯 i≥a の箱 (i,0) の第0列
  have Cs : ∀ i j, i < d.b → j < d.a → d.a ≤ i → g ((i,j),(0,0)) = h ((i,j),(0,0)) := by
    intro i j hi hj ai
    apply lastG v w (.inl ⟨(i,j),memR.mpr ⟨hi,hj⟩,rfl⟩)
      ((rm d).mpr (memC.mpr ⟨by omega,by have := d.hb; omega⟩))
    intro y hy ne
    obtain ⟨⟨k,l⟩,hc,rfl⟩ := List.mem_map.mp hy
    have hc := memC.mp hc
    by_cases hh : HidD d ((i,j),(k,l))
    · simp only [HidD] at hh
      rcases hh with a|⟨a,b⟩|⟨_,a,b⟩
      · have := hc.1; omega
      · subst a; subst b
        by_cases k0 : k = 0
        · subst k0; exact absurd rfl ne
        · exact S i k hi hc.1 (by have := hc.1; omega) (fun x => k0 x.2)
      · subst a; subst b; exact absurd rfl ne
    · exact vz _ ⟨hi,hj⟩ hc hh
  -- 対角の箱の外はすべて一致
  have off : ∀ r c, RowOk d r → ColOk d c → r.1 ≠ c.1 → g (r,c) = h (r,c) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hr hc n
    simp only at n
    by_cases hh : HidD d ((i,j),(k,l))
    · simp only [HidD] at hh
      rcases hh with a|⟨a,b⟩|⟨a,b,c⟩
      · exact absurd a n
      · subst a; subst b
        by_cases x : d.a ≤ i ∧ k = 0
        · obtain ⟨x1,rfl⟩ := x; exact Cs i 0 hr.1 hr.2 x1
        · exact S i k hr.1 hc.1 n x
      · subst b; subst c; exact Cs i j hr.1 hr.2 a
    · exact vz _ hr hc hh
  -- 3. 対角の箱：各数字の行と列が箱の外から決まる
  rintro ⟨r,c⟩ m
  obtain ⟨hr,hc⟩ := memCells.mp m
  apply Classical.byContradiction
  intro ne
  have z : r.1 = c.1 := Classical.byContradiction fun n => ne (off r c hr hc n)
  obtain ⟨y,hy,e,ny⟩ := locate v w (.inl ⟨r,memR.mpr hr,rfl⟩) ((rm d).mpr (memC.mpr hc)) ne
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  obtain ⟨x,hx,f,nx⟩ := locate v w (.inr (.inl ⟨c,memC.mpr hc,rfl⟩)) ((km d).mpr (memR.mpr hr)) ne
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have a : r.1 = j.1 := Classical.byContradiction fun n => ny (off r j hr (memC.mp hj) n)
  have b : i.1 = c.1 := Classical.byContradiction fun n => nx (off i c (memR.mp hi) hc n)
  obtain ⟨u,p⟩ := ibox d (memR.mpr hr) hj
  have q := (ibox d hi (memC.mpr hc)).2
  rw [show i.1 = r.1 from b.trans z.symm,show c.1 = j.1 from z.symm.trans a] at q
  have eq := injMap h _ ((w _ u).symm.nodup List.nodup_range) p q (e.trans f.symm)
  have : j = c := congrArg Prod.snd eq
  subst j
  exact ne e.symm

/-! ## 個数 -/

theorem sIfm (n m u w : Nat) (h : m < n) :
    ((List.range n).map fun k => if k = m then u else w).sum = u + (n-1)*w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases e : m = n
    · subst e
      rw [sumEq (g := fun _ => w) (fun k hk => by simp; omega),sConst]; simp; omega
    · rw [ih (by omega)]; simp [Ne.symm e]
      cases n with
      | zero => omega
      | succ n => simp [Nat.succ_mul]; omega
theorem sLt (n a X Y : Nat) (h : a ≤ n) :
    ((List.range n).map fun i => if i < a then X else Y).sum = a*X + (n-a)*Y := by
  induction n with
  | zero => have : a = 0 := by omega
            subst this; simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases e : a = n + 1
    · subst e
      rw [sumEq (g := fun _ => X) (fun k hk => by simp; omega),sConst]; simp [Nat.succ_mul]
    · rw [ih (by omega)]; simp [show ¬ n < a by omega]
      have : n + 1 - a = (n-a) + 1 := by omega
      rw [this,Nat.succ_mul]; omega

theorem innerD (i j k : Nat) :
    ((List.range d.b).filter fun l => decide (HidD d ((i,j),(k,l)))).length =
      if i = k then d.b else (if j = 0 ∨ (d.a ≤ i ∧ k = 0) then 1 else 0) := by
  have hb := d.hb
  by_cases e : i = k
  · rw [List.filter_congr (q := fun _ => true) (fun l _ => by simp [HidD,e])]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]; simp [e]
  · by_cases c : j = 0 ∨ (d.a ≤ i ∧ k = 0)
    · rw [List.filter_congr (q := fun l => decide (l = 0)) (fun l _ => by
        simp only [HidD,decide_eq_decide]; constructor <;> intro x <;> omega)]
      simp only [e,c,ite_true,ite_false]; exact cnt0 _ (by omega)
    · rw [List.filter_congr (q := fun _ => false) (fun l _ => by
        simp only [HidD,decide_eq_false_iff_not]; omega)]
      simp [e,c]

theorem rowD (i j : Nat) (hi : i < d.b) :
    ((cols d).filter fun c => decide (HidD d ((i,j),c))).length =
      if i < d.a then (if j = 0 then d.b + (d.a-1) else d.b) else (if j = 0 then d.a else 1) := by
  have ha := d.ha
  rw [cols,lenFilterCross]
  simp only [innerD]
  by_cases ia : i < d.a
  · have nai : ¬ d.a ≤ i := by omega
    by_cases j0 : j = 0
    · rw [sumEq (g := fun k => if k = i then d.b else 1) (fun k _ => by
        by_cases e : k = i <;> simp [e,j0,nai] <;> omega)]
      rw [sIfm _ _ _ _ ia]; simp [ia,j0]
    · rw [sumEq (g := fun k => if k = i then d.b else 0) (fun k _ => by
        by_cases e : k = i <;> simp [e,j0,nai] <;> omega)]
      rw [sIfm _ _ _ _ ia]; simp [ia,j0]
  · have ai : d.a ≤ i := by omega
    by_cases j0 : j = 0
    · rw [sumEq (g := fun _ => 1) (fun k hk => by
        have : i ≠ k := by omega
        simp [j0,this]),sConst]; simp [ia,j0]
    · rw [sumEq (g := fun k => if k = 0 then 1 else 0) (fun k hk => by
        have : i ≠ k := by omega
        by_cases e : k = 0 <;> simp [e,j0,ai,this] <;> omega)]
      rw [sInd _ _ (by omega)]; simp [ia,j0]

theorem countD (hab : d.a ≤ d.b) :
    (visD d).length + 3*N d + d.a*(d.a-1)*(d.b-1) = N d*N d + d.a + d.b := by
  have ha := d.ha
  have hb := d.hb
  have hc : ((cells d).filter fun p => decide (HidD d p)).length + d.a + d.b =
      3*N d + d.a*(d.a-1)*(d.b-1) := by
    rw [cells,lenFilterCross,rows,sumCross]
    rw [sumEq (g := fun i => if i < d.a then d.b + (d.a-1) + (d.a-1)*d.b else d.a + (d.a-1)*1) ?_]
    · rw [sLt _ _ _ _ hab]
      obtain ⟨A,hA⟩ : ∃ A, d.a = A + 1 := ⟨d.a-1,by omega⟩
      obtain ⟨B,hB⟩ : ∃ B, d.b = A + 1 + B := ⟨d.b-d.a,by omega⟩
      simp only [N,hA,hB,Nat.add_sub_cancel,show A + 1 + B - (A + 1) = B by omega,
        show A + 1 + B - 1 = A + B by omega]
      grind
    · intro i hi
      rw [sumEq (g := fun j => if i < d.a then (if j = 0 then d.b + (d.a-1) else d.b)
          else (if j = 0 then d.a else 1)) (fun j hj => rowD i j hi)]
      by_cases ia : i < d.a
      · simp only [ia,ite_true]; rw [sIf0 _ _ _ (by omega)]
      · simp only [ia,ite_false]; rw [sIf0 _ _ _ (by omega)]
  have s : ((cells d).filter fun p => decide (HidD d p)).length +
      ((cells d).filter fun x => !decide (HidD d x)).length = (cells d).length := lenSplit _ _
  have l : (cells d).length = N d*N d := by simp [cells,rl,cl]
  have e : (visD d).length = ((cells d).filter fun x => !decide (HidD d x)).length := rfl
  omega

/-! ## 転置で b<a の場合へ -/

theorem okOfValid {g : Grid} (v : Valid d g) : Ok d g where
  lt r c hr hc := by
    have := (v _ (.inl ⟨r,memR.mpr hr,rfl⟩)).mem_iff.mp
      (List.mem_map.mpr ⟨(r,c),(rm d).mpr (memC.mpr hc),rfl⟩)
    exact List.mem_range.mp this
  row r c c' hr hc hc' e := by
    have nd := (v _ (.inl ⟨r,memR.mpr hr,rfl⟩)).symm.nodup List.nodup_range
    have := injMap g _ nd ((rm d).mpr (memC.mpr hc)) ((rm d).mpr (memC.mpr hc')) e
    exact congrArg Prod.snd this
  col r r' c hr hr' hc e := by
    have nd := (v _ (.inr (.inl ⟨c,memC.mpr hc,rfl⟩))).symm.nodup List.nodup_range
    have := injMap g _ nd ((km d).mpr (memR.mpr hr)) ((km d).mpr (memR.mpr hr')) e
    exact congrArg Prod.fst this
  box r r' c c' hr hr' hc hc' b1 b2 e := by
    obtain ⟨hu,hx⟩ := ibox d (memR.mpr hr) (memC.mpr hc)
    have hy := (ibox d (memR.mpr hr') (memC.mpr hc')).2
    rw [← b1,← b2] at hy
    have nd := (v _ hu).symm.nodup List.nodup_range
    have := injMap g _ nd hx hy e
    exact ⟨congrArg Prod.fst this,congrArg Prod.snd this⟩

def flip (p : Cell) : Cell := (p.2,p.1)

theorem universalTr {s : List Cell} (u : Universal d.tr s) : Universal d (s.map flip) := by
  intro g h v w ag p hp
  have vg : Valid d.tr (trGrid g) := okValid (Ok.tr (d := d.tr) (okOfValid v))
  have vh : Valid d.tr (trGrid h) := okValid (Ok.tr (d := d.tr) (okOfValid w))
  have := u _ _ vg vh (fun q hq => ag _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) (flip p) ?_
  · exact this
  · obtain ⟨r,c⟩ := p
    obtain ⟨hr,hc⟩ := memCells.mp hp
    exact memCells.mpr ⟨hc,hr⟩

theorem patternTr {s : List Cell} (p : Pattern d.tr s) : Pattern d (s.map flip) := by
  refine ⟨ndmap p.1 (fun i j e => by
    obtain ⟨a,b⟩ := i; obtain ⟨c,e'⟩ := j; simp [flip] at e; simp [e]),?_⟩
  intro q hq
  obtain ⟨⟨r,c⟩,m,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr,hc⟩ := memCells.mp (p.2 m)
  exact memCells.mpr ⟨hc,hr⟩

/-- C1 の一般の上界：m=min(a,b) として、N²−3N+a+b − m(a−1)(b−1) マスの普遍配置がある。 -/
theorem c1gen (d : Size) : ∃ s, Pattern d s ∧ Universal d s ∧
    s.length + 3*N d + min d.a d.b*(d.a-1)*(d.b-1) = N d*N d + d.a + d.b := by
  have pat : ∀ d : Size, Pattern d (visD d) := fun d =>
    ⟨(cnd (rnd d) (knd d)).filter _,fun p hp => (memVisD.mp hp).1⟩
  by_cases hab : d.a ≤ d.b
  · refine ⟨visD d,pat d,universalD hab,?_⟩
    rw [Nat.min_eq_left hab]; exact countD hab
  · have h' : d.tr.a ≤ d.tr.b := by simp [Size.tr]; omega
    refine ⟨(visD d.tr).map flip,patternTr (pat d.tr),universalTr (universalD h'),?_⟩
    have c := countD h'
    rw [List.length_map,Nat.min_eq_right (by omega)]
    simp only [Size.tr] at c ⊢
    rw [show N ⟨d.b,d.a,d.hb,d.ha⟩ = N d from ntr (d := d)] at c
    have : d.b*(d.b-1)*(d.a-1) = d.b*(d.a-1)*(d.b-1) := by
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (d.b-1)]
    omega

#print axioms c1gen
end Gen
