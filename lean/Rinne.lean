import Grids
import C2
-- りんね予想 C2(a,b) = N²−3N+a+b（a,b≥2）の構成側。証明案の第1〜6節に対応する。
namespace Gen
set_option maxHeartbeats 4000000

variable {d : Size}

/-! ## 1. 隠す側 H と可視側 s
β(k) = (k=0 なら 0、他は 1)、σ(i) = (i=0 なら 1、他は 0)。
行線分は箱 (β(k),k) の行 (β(k),0)、列線分は箱 (i,σ(i)) の列 (σ(i),0)、
単点は残りの箱の左上 ((i,0),(k,0))。 -/

def bet0 (k : Nat) : Nat := if k = 0 then 0 else 1
def sig0 (i : Nat) : Nat := if i = 0 then 1 else 0

def Hid (p : Cell) : Prop :=
  (p.1.2 = 0 ∧ p.2.2 = 0) ∨ (p.1.1 = bet0 p.2.1 ∧ p.1.2 = 0) ∨ (p.2.1 = sig0 p.1.1 ∧ p.2.2 = 0)
instance : DecidablePred Hid := fun p => by unfold Hid; infer_instance

def vis (d : Size) : List Cell := (cells d).filter fun p => !decide (Hid p)

theorem memVis {p : Cell} : p ∈ vis d ↔ p ∈ cells d ∧ ¬ Hid p := by simp [vis]

theorem betl (k : Nat) : bet0 k < d.b := by have := d.hb; unfold bet0; split <;> omega
theorem sigl (i : Nat) : sig0 i < d.a := by have := d.ha; unfold sig0; split <;> omega
theorem sigbet (k : Nat) : sig0 (bet0 k) ≠ k := by unfold sig0 bet0; split <;> split <;> omega

/-! ## 2. 剥がし順（s は普遍） -/

theorem peelVis : Determines d (vis d) := by
  intro v lv z
  have vz : ∀ p : Cell, RowOk d p.1 → ColOk d p.2 → ¬ Hid p → v p = 0 := fun p hr hc hn =>
    z p (memVis.mpr ⟨memCells.mpr ⟨hr,hc⟩,hn⟩)
  have ha := d.ha
  have hb := d.hb
  -- 単点
  have S : ∀ i k, i < d.b → k < d.a → i ≠ bet0 k → k ≠ sig0 i → v ((i,0),(k,0)) = 0 := by
    intro i k hi hk n1 n2
    obtain ⟨hu,hx⟩ := ibox d (r := (i,0)) (c := (k,0)) (memR.mpr ⟨hi,by omega⟩) (memC.mpr ⟨hk,by omega⟩)
    apply last lv hu hx
    intro y hy ne
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    apply vz _ ⟨hi,ht.1⟩ ⟨hk,ht.2⟩
    simp only [Hid]
    intro h
    rcases h with ⟨a,b⟩|⟨a,_⟩|⟨a,_⟩
    · subst a; subst b; exact ne rfl
    · exact n1 a
    · exact n2 a
  -- 行線分の l≠0 の部分（列で決まる）
  have R1 : ∀ k l, k < d.a → l < d.b → l ≠ 0 → v ((bet0 k,0),(k,l)) = 0 := by
    intro k l hk hl nl
    apply last lv (.inr (.inl ⟨(k,l),memC.mpr ⟨hk,hl⟩,rfl⟩)) ((km d).mpr (memR.mpr ⟨betl k,by omega⟩))
    intro y hy ne
    obtain ⟨⟨r1,r2⟩,hr,rfl⟩ := List.mem_map.mp hy
    have hr := memR.mp hr
    apply vz _ hr ⟨hk,hl⟩
    simp only [Hid]
    intro h
    rcases h with ⟨_,a⟩|⟨a,b⟩|⟨_,a⟩
    · exact nl a
    · subst a; subst b; exact ne rfl
    · exact nl a
  -- 行線分の残り1マス（箱で決まる）
  have R0 : ∀ k, k < d.a → v ((bet0 k,0),(k,0)) = 0 := by
    intro k hk
    obtain ⟨hu,hx⟩ := ibox d (r := (bet0 k,0)) (c := (k,0)) (memR.mpr ⟨betl k,by omega⟩)
      (memC.mpr ⟨hk,by omega⟩)
    apply last lv hu hx
    intro y hy ne
    obtain ⟨⟨t1,t2⟩,ht,rfl⟩ := List.mem_map.mp hy
    have ht := memC.mp ht
    by_cases h : Hid ((bet0 k,t1),(k,t2))
    · simp only [Hid] at h
      rcases h with ⟨a,b⟩|⟨_,a⟩|⟨a,_⟩
      · subst a; subst b; exact absurd rfl ne
      · subst a
        exact R1 k t2 hk ht.2 (fun b => ne (by rw [b]))
      · exact absurd a.symm (sigbet k)
    · exact vz _ ⟨betl k,ht.1⟩ ⟨hk,ht.2⟩ h
  -- 列線分（行で決まる）
  have Cs : ∀ i j, i < d.b → j < d.a → v ((i,j),(sig0 i,0)) = 0 := by
    intro i j hi hj
    apply last lv (.inl ⟨(i,j),memR.mpr ⟨hi,hj⟩,rfl⟩) ((rm d).mpr (memC.mpr ⟨sigl i,by omega⟩))
    intro y hy ne
    obtain ⟨⟨k,l⟩,hc,rfl⟩ := List.mem_map.mp hy
    have hc := memC.mp hc
    by_cases h : Hid ((i,j),(k,l))
    · simp only [Hid] at h
      rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
      · subst a; subst b
        by_cases e : i = bet0 k
        · subst e; exact R0 k hc.1
        · by_cases f : k = sig0 i
          · subst f; exact absurd rfl ne
          · exact S i k hi hc.1 e f
      · subst a; subst b
        by_cases f : l = 0
        · subst f; exact R0 k hc.1
        · exact R1 k l hc.1 hc.2 f
      · subst a; subst b; exact absurd rfl ne
    · exact vz _ ⟨hi,hj⟩ hc h
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ m
  obtain ⟨⟨hi,hj⟩,⟨hk,hl⟩⟩ := memCells.mp m
  by_cases h : Hid ((i,j),(k,l))
  · simp only [Hid] at h
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · subst a; subst b
      by_cases e : i = bet0 k
      · subst e; exact R0 k hk
      · by_cases f : k = sig0 i
        · subst f; exact Cs i 0 hi hj
        · exact S i k hi hk e f
    · subst a; subst b
      by_cases f : l = 0
      · subst f; exact R0 k hk
      · exact R1 k l hk hl f
    · subst a; subst b; exact Cs i j hi hj
  · exact vz _ ⟨hi,hj⟩ ⟨hk,hl⟩ h

/-! ## 3. 個数：|H| = 3N−a−b -/

theorem lenSplit {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : p a <;> simp [List.filter_cons,h] <;> omega

theorem lenFilterCross {α β : Type} (l : List α) (r : List β) (f : α × β → Bool) :
    ((cross l r).filter f).length = (l.map fun x => (r.filter fun y => f (x,y)).length).sum := by
  induction l with
  | nil => simp [cross]
  | cons a t ih =>
    change ((r.map (Prod.mk a) ++ cross t r).filter f).length = _
    rw [List.filter_append,List.length_append,ih,List.filter_map,List.length_map]
    simp [Function.comp_def]

theorem sumCross {α β : Type} (l : List α) (r : List β) (f : α × β → Nat) :
    ((cross l r).map f).sum = (l.map fun x => (r.map fun y => f (x,y)).sum).sum := by
  induction l with
  | nil => simp [cross]
  | cons a t ih =>
    change ((r.map (Prod.mk a) ++ cross t r).map f).sum = _
    rw [List.map_append,List.sum_append,ih,List.map_map]
    simp [Function.comp_def]

theorem sumEq {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  rw [List.map_congr_left (fun k hk => h k (List.mem_range.mp hk))]

theorem sConst (n c : Nat) : ((List.range n).map fun _ => c).sum = n*c := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih]; simp [Nat.succ_mul]
theorem sIf0 (n u w : Nat) (h : 1 ≤ n) :
    ((List.range n).map fun k => if k = 0 then u else w).sum = u + (n-1)*w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega)]; simp [Nat.succ_mul]; omega
theorem sInd (n m : Nat) (h : m < n) :
    ((List.range n).map fun k => if k = m then 1 else 0).sum = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases e : m = n
    · subst e
      rw [sumEq (g := fun _ => 0) (fun k hk => by simp; omega),sConst]; simp
    · rw [ih (by omega)]; simp; omega
theorem sIf01 (n X Y Z : Nat) (h : 2 ≤ n) :
    ((List.range n).map fun i => if i = 0 then X else if i = 1 then Y else Z).sum =
      X + Y + (n-2)*Z := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    by_cases e : n = 1
    · subst e; simp
    · rw [ih (by omega)]; simp [show n ≠ 0 by omega,e]
      have : n - 1 = (n-2) + 1 := by omega
      rw [this,Nat.succ_mul]; omega

theorem cnt0 (n : Nat) (h : 1 ≤ n) : ((List.range n).filter fun l => decide (l = 0)).length = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega)]; simp

theorem innerHid (i j k : Nat) :
    ((List.range d.b).filter fun l => decide (Hid ((i,j),(k,l)))).length =
      if j = 0 then (if i = bet0 k then d.b else 1) else (if k = sig0 i then 1 else 0) := by
  have hb := d.hb
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = bet0 k
    · rw [List.filter_congr (q := fun _ => true) (fun l _ => by simp [Hid,hi])]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)]; simp [hi]
    · rw [List.filter_congr (q := fun l => decide (l = 0)) (fun l _ => by simp [Hid,hi] <;> omega)]
      simp only [hi,ite_true,ite_false]; exact cnt0 _ (by omega)
  · by_cases hk : k = sig0 i
    · rw [List.filter_congr (q := fun l => decide (l = 0)) (fun l _ => by simp [Hid,hj,hk])]
      simp only [hj,hk,ite_true,ite_false]; exact cnt0 _ (by omega)
    · rw [List.filter_congr (q := fun _ => false) (fun l _ => by simp [Hid,hj,hk])]
      simp [hj,hk]

theorem rowHid (i j : Nat) (hi : i < d.b) (hj : j < d.a) :
    ((cols d).filter fun c => decide (Hid ((i,j),c))).length =
      if j = 0 then (if i = 0 then d.b + (d.a-1) else if i = 1 then 1 + (d.a-1)*d.b else d.a)
      else 1 := by
  have ha := d.ha
  rw [cols,lenFilterCross]
  simp only [innerHid]
  by_cases e : j = 0
  · simp only [e,ite_true]
    by_cases i0 : i = 0
    · rw [sumEq (g := fun k => if k = 0 then d.b else 1)
        (fun k _ => by subst i0; unfold bet0; split <;> simp_all)]
      rw [sIf0 _ _ _ (by omega)]; simp [i0]
    · by_cases i1 : i = 1
      · rw [sumEq (g := fun k => if k = 0 then 1 else d.b)
          (fun k _ => by subst i1; unfold bet0; split <;> simp_all)]
        rw [sIf0 _ _ _ (by omega)]; simp [i1]
      · rw [sumEq (g := fun _ => 1) (fun k _ => by unfold bet0; split <;> simp <;> omega),sConst]
        simp [i0,i1]
  · simp only [e,ite_false]
    exact sInd _ _ (sigl i)

theorem hidCount : ((cells d).filter fun p => decide (Hid p)).length + d.a + d.b = 3*N d := by
  have ha := d.ha
  have hb := d.hb
  rw [cells,lenFilterCross,rows,sumCross]
  rw [sumEq (g := fun i => if i = 0 then d.b + (d.a-1) + (d.a-1)
      else if i = 1 then 1 + (d.a-1)*d.b + (d.a-1) else d.a + (d.a-1)) ?_]
  · rw [sIf01 _ _ _ _ hb]
    obtain ⟨A,hA⟩ : ∃ A, d.a = A + 1 := ⟨d.a-1,by omega⟩
    obtain ⟨B,hB⟩ : ∃ B, d.b = B + 2 := ⟨d.b-2,by omega⟩
    simp only [N,hA,hB,Nat.add_sub_cancel]
    grind
  · intro i hi
    rw [sumEq (g := fun j => if j = 0 then
        (if i = 0 then d.b + (d.a-1) else if i = 1 then 1 + (d.a-1)*d.b else d.a) else 1)
      (fun j hj => rowHid i j hi hj)]
    rw [sIf0 _ _ _ (by omega)]
    by_cases i0 : i = 0
    · simp [i0]
    · by_cases i1 : i = 1 <;> simp [i0,i1]

theorem visCount : (vis d).length + 3*N d = N d*N d + d.a + d.b := by
  have s : ((cells d).filter fun p => decide (Hid p)).length +
      ((cells d).filter fun x => !decide (Hid x)).length = (cells d).length := lenSplit _ _
  have c := hidCount (d := d)
  have l : (cells d).length = N d*N d := by simp [cells,rl,cl]
  have e : (vis d).length = ((cells d).filter fun x => !decide (Hid x)).length := rfl
  omega

/-! ## 4〜6. 各可視マスの削除証人 -/

def Pm (n : Nat) (F : Nat → Nat) : Prop :=
  (∀ x, x < n → F x < n) ∧ ∀ x y, x < n → y < n → F x = F y → x = y

theorem swP {n p q : Nat} (hp : p < n) (hq : q < n) : Pm n (sw p q) :=
  ⟨fun _ hx => swLt hp hq hx,fun _ _ _ _ e => swInj e⟩
theorem compP {n : Nat} {F G : Nat → Nat} (hF : Pm n F) (hG : Pm n G) : Pm n (fun x => F (G x)) :=
  ⟨fun x hx => hF.1 _ (hG.1 x hx),
   fun x y hx hy e => hG.2 x y hx hy (hF.2 _ _ (hG.1 x hx) (hG.1 y hy) e)⟩

/-- p を u に、q を v に送る置換。 -/
def tp (p q u v x : Nat) : Nat := sw (sw p u q) v (sw p u x)
theorem tpP {n p q u v : Nat} (hp : p < n) (hq : q < n) (hu : u < n) (hv : v < n) :
    Pm n (tp p q u v) := by
  unfold tp; exact compP (F := sw (sw p u q) v) (G := sw p u) (swP (swLt hp hu hq) hv) (swP hp hu)
theorem tpL {p q u v : Nat} (h : p ≠ q) (h' : u ≠ v) : tp p q u v p = u := by
  unfold tp sw; grind
theorem tpR {p q u v : Nat} (h : p ≠ q) (h' : u ≠ v) : tp p q u v q = v := by
  unfold tp sw; grind

theorem reMk {n m i0 : Nat} {F φ : Nat → Nat} (hF : Pm n F) (hφ : Pm m φ) :
    Re n m F (fun i j => if i = i0 then φ j else j) where
  Fl := hF.1
  Fi := hF.2
  fl i j _ hj := by split; exact hφ.1 j hj; exact hj
  fi i j j' _ hj hj' e := by split at e; exact hφ.2 _ _ hj hj' e; exact e

theorem witness {D : List Cell} (B : Base d D) {F f G e} (R : Re d.b d.a F f) (C : Re d.a d.b G e)
    {s : List Cell} (hs : ∀ t ∈ s, RowOk d t.1 ∧ ColOk d t.2) {v : Cell}
    (hv : (ap F f v.1,ap G e v.2) = ((0,0),(0,0)))
    (hD : ∀ q ∈ D, ∃ t : Cell, RowOk d t.1 ∧ ColOk d t.2 ∧ (ap F f t.1,ap G e t.2) = q ∧
      (t = v ∨ t ∉ s)) :
    ∃ g h, Valid d g ∧ Valid d h ∧ (∀ t ∈ s, t ≠ v → g t = h t) ∧ g v ≠ h v := by
  obtain ⟨g,h,og,oh,out,ne⟩ := B
  refine ⟨reGrid g F f G e,reGrid h F f G e,okValid (og.re R C),okValid (oh.re R C),?_,?_⟩
  · intro t ht tv
    by_cases m : (ap F f t.1,ap G e t.2) ∈ D
    · obtain ⟨t0,r0,c0,e0,o⟩ := hD _ m
      have b := hs t ht
      have x := R.inj r0 b.1 (congrArg Prod.fst e0)
      have y := C.inj c0 b.2 (congrArg Prod.snd e0)
      have : t0 = t := Prod.ext x y
      subst this
      rcases o with o|o
      · exact absurd o tv
      · exact absurd ht o
    · exact out _ m
  · simp only [reGrid]; rw [hv]; exact ne

theorem notVis {t : Cell} (h : Hid t) : t ∉ vis d := fun m => (memVis.mp m).2 h
theorem visOk : ∀ t ∈ vis d, RowOk d t.1 ∧ ColOk d t.2 := fun _ ht => memCells.mp (memVis.mp ht).1

section
variable {i j k l : Nat} (hi : i < d.b) (hj : j < d.a) (hk : k < d.a) (hl : l < d.b)
include hi hj hk hl

/-- I型：{(i,j),(i,0)}×{(k,l),(σ(i),0)}。 -/
theorem witI (n1 : k ≠ sig0 i) (n2 : j ≠ 0) (n3 : i = bet0 k ∨ l = 0) :
    ∃ g h, Valid d g ∧ Valid d h ∧ (∀ t ∈ vis d, t ≠ ((i,j),(k,l)) → g t = h t) ∧
      g ((i,j),(k,l)) ≠ h ((i,j),(k,l)) := by
  have ha := d.ha
  have hb := d.hb
  have n1' := Ne.symm n1
  refine witness (baseI d) (reMk (i0 := i) (F := sw i 0) (φ := tp j 0 0 1) (swP hi (by omega)) (tpP hj (by omega) (by omega) (by omega)))
    (reMk (i0 := k) (F := tp k (sig0 i) 0 1) (φ := sw l 0) (tpP hk (sigl i) (by omega) (by omega)) (swP hl (by omega))) visOk
    (by simp [ap,tpL n2,tpL n1]) ?_
  intro q hq
  simp only [DI,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨((i,j),(k,l)),⟨hi,hj⟩,⟨hk,hl⟩,by simp [ap,tpL n2,tpL n1],.inl rfl⟩
  · exact ⟨((i,0),(sig0 i,0)),⟨hi,by dsimp only; omega⟩,⟨sigl i,by dsimp only; omega⟩,by simp [ap,tpR n2,tpR n1,n1'],
      .inr (notVis (.inl ⟨rfl,rfl⟩))⟩
  · refine ⟨((i,0),(k,l)),⟨hi,by dsimp only; omega⟩,⟨hk,hl⟩,by simp [ap,tpR n2,tpL n1],.inr (notVis ?_)⟩
    rcases n3 with n3|n3
    · exact .inr (.inl ⟨n3,rfl⟩)
    · exact .inl ⟨rfl,n3⟩
  · exact ⟨((i,j),(sig0 i,0)),⟨hi,hj⟩,⟨sigl i,by dsimp only; omega⟩,by simp [ap,tpL n2,tpR n1,n1'],
      .inr (notVis (.inr (.inr ⟨rfl,rfl⟩)))⟩

/-- II型：{(i,j),(β(k),0)}×{(k,l),(k,0)}。 -/
theorem witII (n1 : i ≠ bet0 k) (n2 : l ≠ 0) (n3 : k = sig0 i ∨ j = 0) :
    ∃ g h, Valid d g ∧ Valid d h ∧ (∀ t ∈ vis d, t ≠ ((i,j),(k,l)) → g t = h t) ∧
      g ((i,j),(k,l)) ≠ h ((i,j),(k,l)) := by
  have ha := d.ha
  have hb := d.hb
  have n1' := Ne.symm n1
  refine witness (baseII d) (reMk (i0 := i) (F := tp i (bet0 k) 0 1) (φ := sw j 0) (tpP hi (betl k) (by omega) (by omega)) (swP hj (by omega)))
    (reMk (i0 := k) (F := sw k 0) (φ := tp l 0 0 1) (swP hk (by omega)) (tpP hl (by omega) (by omega) (by omega))) visOk
    (by simp [ap,tpL n2,tpL n1]) ?_
  intro q hq
  simp only [DII,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact ⟨((i,j),(k,l)),⟨hi,hj⟩,⟨hk,hl⟩,by simp [ap,tpL n2,tpL n1],.inl rfl⟩
  · exact ⟨((bet0 k,0),(k,0)),⟨betl k,by dsimp only; omega⟩,⟨hk,by dsimp only; omega⟩,by simp [ap,tpR n2,tpR n1,n1'],
      .inr (notVis (.inl ⟨rfl,rfl⟩))⟩
  · refine ⟨((i,j),(k,0)),⟨hi,hj⟩,⟨hk,by dsimp only; omega⟩,by simp [ap,tpR n2,tpL n1],.inr (notVis ?_)⟩
    rcases n3 with n3|n3
    · exact .inr (.inr ⟨n3,rfl⟩)
    · exact .inl ⟨n3,rfl⟩
  · exact ⟨((bet0 k,0),(k,l)),⟨betl k,by dsimp only; omega⟩,⟨hk,hl⟩,by simp [ap,tpL n2,tpR n1,n1'],
      .inr (notVis (.inr (.inl ⟨rfl,rfl⟩)))⟩

/-- III型の6マス。 -/
theorem witIII (n1 : i ≠ bet0 k) (n2 : k ≠ sig0 i) (n3 : j ≠ 0) (n4 : l ≠ 0) :
    ∃ g h, Valid d g ∧ Valid d h ∧ (∀ t ∈ vis d, t ≠ ((i,j),(k,l)) → g t = h t) ∧
      g ((i,j),(k,l)) ≠ h ((i,j),(k,l)) := by
  have ha := d.ha
  have hb := d.hb
  have n1' := Ne.symm n1
  have n2' := Ne.symm n2
  have big : 3 ≤ d.a ∨ 3 ≤ d.b := by
    unfold bet0 at n1; unfold sig0 at n2
    split at n1 <;> split at n2 <;> omega
  refine witness (baseIII d big) (reMk (i0 := i) (F := tp i (bet0 k) 0 1) (φ := tp j 0 0 1)
      (tpP hi (betl k) (by omega) (by omega)) (tpP hj (by omega) (by omega) (by omega)))
    (reMk (i0 := k) (F := tp k (sig0 i) 0 1) (φ := tp l 0 0 1) (tpP hk (sigl i) (by omega) (by omega))
      (tpP hl (by omega) (by omega) (by omega)))
    visOk (by simp [ap,tpL n1,tpL n2,tpL n3,tpL n4]) ?_
  intro q hq
  simp only [D3,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨((i,j),(k,l)),⟨hi,hj⟩,⟨hk,hl⟩,by simp [ap,tpL n1,tpL n2,tpL n3,tpL n4],.inl rfl⟩
  · exact ⟨((i,0),(sig0 i,0)),⟨hi,by dsimp only; omega⟩,⟨sigl i,by dsimp only; omega⟩,
      by simp [ap,tpL n1,tpR n2,tpR n3,n2'],.inr (notVis (.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨((bet0 k,0),(k,0)),⟨betl k,by dsimp only; omega⟩,⟨hk,by dsimp only; omega⟩,
      by simp [ap,tpR n1,tpL n2,tpR n4,n1'],.inr (notVis (.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨((i,0),(k,0)),⟨hi,by dsimp only; omega⟩,⟨hk,by dsimp only; omega⟩,
      by simp [ap,tpL n1,tpL n2,tpR n3,tpR n4],.inr (notVis (.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨((i,j),(sig0 i,0)),⟨hi,hj⟩,⟨sigl i,by dsimp only; omega⟩,
      by simp [ap,tpL n1,tpR n2,tpL n3,n2'],.inr (notVis (.inr (.inr ⟨rfl,rfl⟩)))⟩
  · exact ⟨((bet0 k,0),(k,l)),⟨betl k,by dsimp only; omega⟩,⟨hk,hl⟩,
      by simp [ap,tpR n1,tpL n2,tpL n4,n1'],.inr (notVis (.inr (.inl ⟨rfl,rfl⟩)))⟩
end

theorem witAll {v : Cell} (hv : v ∈ vis d) :
    ∃ g h, Valid d g ∧ Valid d h ∧ (∀ t ∈ vis d, t ≠ v → g t = h t) ∧ g v ≠ h v := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := v
  obtain ⟨m,hn⟩ := memVis.mp hv
  obtain ⟨⟨hi,hj⟩,⟨hk,hl⟩⟩ := memCells.mp m
  simp only [Hid,not_or] at hn
  obtain ⟨h1,h2,h3⟩ := hn
  by_cases ek : k = sig0 i
  · have n1 : i ≠ bet0 k := fun e => sigbet k (by rw [← e]; exact ek.symm)
    exact witII hi hj hk hl n1 (fun e => h3 ⟨ek,e⟩) (.inl ek)
  · by_cases ei : i = bet0 k
    · exact witI hi hj hk hl ek (fun e => h2 ⟨ei,e⟩) (.inl ei)
    · by_cases ej : j = 0
      · exact witII hi hj hk hl ei (fun e => h1 ⟨ej,e⟩) (.inr ej)
      · by_cases el : l = 0
        · exact witI hi hj hk hl ek ej (.inr el)
        · exact witIII hi hj hk hl ei ek ej el

/-! ## まとめ -/

theorem visMinimal : Minimal d (vis d) := by
  have nd : (vis d).Nodup := (cnd (rnd d) (knd d)).filter _
  refine ⟨⟨nd,fun p hp => (memVis.mp hp).1⟩,universalOf peelVis,fun v hv U => ?_⟩
  obtain ⟨g,h,vg,vh,ag,ne⟩ := witAll hv
  apply ne
  refine U g h vg vh (fun t ht => ?_) v (memVis.mp hv).1
  obtain ⟨tv,tm⟩ := nd.mem_erase_iff.mp ht
  exact ag t tm tv

/-- りんね予想：a,b≥2 のとき、包含極小な普遍配置の最大サイズは N²−3N+a+b。
前半が構成（この期の証明案）、後半が上界（Ⅴ期の Gen.c2）。 -/
theorem rinne (d : Size) :
    (∃ s, Minimal d s ∧ s.length + 3*N d = N d*N d + d.a + d.b) ∧
    (∀ s, Minimal d s → s.length + 3*N d ≤ N d*N d + d.a + d.b) :=
  ⟨⟨vis d,visMinimal,visCount⟩,c2 d⟩

#print axioms rinne
end Gen
