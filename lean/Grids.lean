import Ok
-- 削除証人の土台になる完成盤の対（I型・II型・III型）を明示式で作る。
namespace Gen
set_option maxHeartbeats 4000000

/-! ## 剰余の足し算（条件分岐で書き、omega で扱えるようにする） -/

def ad (n x y : Nat) : Nat := if x + y < n then x + y else x + y - n
def ng (n x : Nat) : Nat := if x = 0 then 0 else n - x

theorem adLt {n x y : Nat} (hx : x < n) (hy : y < n) : ad n x y < n := by
  unfold ad; split <;> omega
theorem adInjR {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (e : ad n x y = ad n x z) : y = z := by
  unfold ad at e; split at e <;> split at e <;> omega
theorem adInjL {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (e : ad n y x = ad n z x) : y = z := by
  unfold ad at e; split at e <;> split at e <;> omega
theorem ngLt {n x : Nat} (hx : x < n) : ng n x < n := by
  unfold ng; split <;> omega
theorem ngInj {n x y : Nat} (hx : x < n) (hy : y < n) (e : ng n x = ng n y) : x = y := by
  unfold ng at e; split at e <;> split at e <;> omega

/-! ## 数字の符号化：b*α+β（α<a, β<b） -/

theorem encInj {b α α' β β' : Nat} (h : β < b) (h' : β' < b)
    (e : b*α + β = b*α' + β') : α = α' ∧ β = β' := by
  have p : 0 < b := by omega
  have m := congrArg (· % b) e
  have q := congrArg (· / b) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h'] at m
  simp only [Nat.mul_add_div p,Nat.div_eq_of_lt h,Nat.div_eq_of_lt h'] at q
  omega
theorem encLt {d : Size} {α β : Nat} (ha : α < d.a) (hb : β < d.b) : d.b*α + β < N d := by
  have : d.b*(α+1) ≤ d.b*d.a := Nat.mul_le_mul_left _ ha
  rw [Nat.mul_add,Nat.mul_one] at this
  simp only [N]; rw [Nat.mul_comm d.a]; omega

/-! ## 盤の族
β = l + T(i,j,k)（mod b）、α = S(i,β, j + K(β,k))（mod a）。値は b*α+β。 -/

variable (d : Size)
def bet (T : Nat → Nat → Nat → Nat) (p : Cell) : Nat := ad d.b p.2.2 (T p.1.1 p.1.2 p.2.1)
def fam (T : Nat → Nat → Nat → Nat) (K : Nat → Nat → Nat) (S : Nat → Nat → Nat → Nat) : Grid :=
  fun p => d.b * S p.1.1 (bet d T p) (ad d.a p.1.2 (K (bet d T p) p.2.1)) + bet d T p

structure FamH (T : Nat → Nat → Nat → Nat) (K : Nat → Nat → Nat) (S : Nat → Nat → Nat → Nat) : Prop where
  Tl : ∀ i j k, i < d.b → j < d.a → k < d.a → T i j k < d.b
  Ti : ∀ i i' j k, i < d.b → i' < d.b → j < d.a → k < d.a → T i j k = T i' j k → i = i'
  Kl : ∀ β k, β < d.b → k < d.a → K β k < d.a
  Ki : ∀ β k k', β < d.b → k < d.a → k' < d.a → K β k = K β k' → k = k'
  Sl : ∀ i β x, i < d.b → β < d.b → x < d.a → S i β x < d.a
  Si : ∀ i β x y, i < d.b → β < d.b → x < d.a → y < d.a → S i β x = S i β y → x = y
  col : ∀ i i' j j' k l, i < d.b → i' < d.b → j < d.a → j' < d.a → k < d.a → l < d.b →
    T i j k = T i' j' k →
    S i (ad d.b l (T i j k)) (ad d.a j (K (ad d.b l (T i j k)) k)) =
      S i' (ad d.b l (T i j k)) (ad d.a j' (K (ad d.b l (T i j k)) k)) → i = i'

variable {d}
theorem famOk {T K S} (H : FamH d T K S) : Ok d (fam d T K S) := by
  have bl : ∀ (p : Cell), RowOk d p.1 → ColOk d p.2 → bet d T p < d.b := fun p hr hc =>
    adLt hc.2 (H.Tl _ _ _ hr.1 hr.2 hc.1)
  have al : ∀ (p : Cell), RowOk d p.1 → ColOk d p.2 →
      ad d.a p.1.2 (K (bet d T p) p.2.1) < d.a := fun p hr hc =>
    adLt hr.2 (H.Kl _ _ (bl p hr hc) hc.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro r c hr hc
    exact encLt (H.Sl _ _ _ hr.1 (bl (r,c) hr hc) (al (r,c) hr hc)) (bl (r,c) hr hc)
  · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨k',l'⟩ hr hc hc' e
    obtain ⟨e1,e2⟩ := encInj (bl _ hr hc) (bl _ hr hc') e
    simp only [bet] at e1 e2
    rw [← e2] at e1
    have x := adInjR hr.2 (H.Kl _ _ (bl ((i,j),(k,l)) hr hc) hc.1)
      (H.Kl _ _ (bl ((i,j),(k,l)) hr hc) hc'.1)
      (H.Si _ _ _ _ hr.1 (bl ((i,j),(k,l)) hr hc) (al ((i,j),(k,l)) hr hc)
        (by have := al ((i,j),(k',l')) hr hc'; simp only [bet] at this ⊢; rw [← e2] at this; exact this) e1)
    have kk := H.Ki _ _ _ (bl ((i,j),(k,l)) hr hc) hc.1 hc'.1 x
    subst kk
    have ll := adInjL (H.Tl _ _ _ hr.1 hr.2 hc.1) hc.2 hc'.2 e2
    subst ll; rfl
  · rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨k,l⟩ hr hr' hc e
    obtain ⟨e1,e2⟩ := encInj (bl _ hr hc) (bl _ hr' hc) e
    simp only [bet] at e1 e2
    rw [← e2] at e1
    have tt := adInjR hc.2 (H.Tl _ _ _ hr.1 hr.2 hc.1) (H.Tl _ _ _ hr'.1 hr'.2 hc.1) e2
    have ii := H.col _ _ _ _ _ _ hr.1 hr'.1 hr.2 hr'.2 hc.1 hc.2 tt e1
    subst ii
    have := adInjL (H.Kl _ _ (bl ((i,j),(k,l)) hr hc) hc.1) hr.2 hr'.2
      (H.Si _ _ _ _ hr.1 (bl ((i,j),(k,l)) hr hc) (al ((i,j),(k,l)) hr hc)
        (by have := al ((i,j'),(k,l)) hr' hc; simp only [bet] at this ⊢; rw [← e2] at this; exact this) e1)
    subst this; rfl
  · rintro ⟨i,j⟩ ⟨i',j'⟩ ⟨k,l⟩ ⟨k',l'⟩ hr hr' hc hc' b1 b2 e
    simp only at b1 b2
    subst b1; subst b2
    obtain ⟨e1,e2⟩ := encInj (bl _ hr hc) (bl _ hr' hc') e
    simp only [bet] at e1 e2
    rw [← e2] at e1
    have jj := adInjL (H.Kl _ _ (bl ((i,j),(k,l)) hr hc) hc.1) hr.2 hr'.2
      (H.Si _ _ _ _ hr.1 (bl ((i,j),(k,l)) hr hc) (al ((i,j),(k,l)) hr hc)
        (by have := al ((i,j'),(k,l')) hr' hc'; simp only [bet] at this ⊢; rw [← e2] at this; exact this) e1)
    subst jj
    have ll := adInjL (H.Tl _ _ _ hr.1 hr.2 hc.1) hc.2 hc'.2 e2
    subst ll
    exact ⟨rfl,rfl⟩

theorem ad0l {n x : Nat} (h : x < n) : ad n 0 x = x := by unfold ad; split <;> omega
theorem ad0r {n x : Nat} (h : x < n) : ad n x 0 = x := by unfold ad; split <;> omega
theorem adNg {n x : Nat} (h0 : 0 < x) (h : x < n) : ad n x (n - x) = 0 := by unfold ad; split <;> omega
theorem adNg' {n x : Nat} (h0 : 0 < x) (h : x < n) : ad n (n - x) x = 0 := by unfold ad; split <;> omega
theorem ad1 {n : Nat} (h : 1 < n) : ad n 1 (n - 1) = 0 := by unfold ad; split <;> omega
theorem ad1' {n : Nat} (h : 1 < n) : ad n (n - 1) 1 = 0 := by unfold ad; split <;> omega
@[simp] theorem ngZ (n : Nat) : ng n 0 = 0 := by simp [ng]
theorem ngPos {n x : Nat} (h : x ≠ 0) : ng n x = n - x := by simp [ng,h]

theorem adEq {n x y z : Nat} : ad n x y = z ↔ (x + y < n ∧ x + y = z) ∨ (n ≤ x + y ∧ x + y - n = z) := by
  unfold ad; split <;> omega

/-! ## 土台の対 -/

/-- 完成盤の対で、D の外では一致し、((0,0),(0,0)) で異なるもの。 -/
def Base (d : Size) (D : List Cell) : Prop :=
  ∃ g h, Ok d g ∧ Ok d h ∧ (∀ p, p ∉ D → g p = h p) ∧ g ((0,0),(0,0)) ≠ h ((0,0),(0,0))

theorem baseOfSwap {g : Grid} (h : Ok d g) (D : List Cell) (x y : Nat) (hx : x < N d) (hy : y < N d)
    (hxy : x ≠ y) (hD : ∀ p ∈ D, RowOk d p.1 ∧ ColOk d p.2)
    (pr : ∀ p ∈ D, ∃ q ∈ D, q.1 = p.1 ∧ g q = sw x y (g p))
    (pc : ∀ p ∈ D, ∃ q ∈ D, q.2 = p.2 ∧ g q = sw x y (g p))
    (pb : ∀ p ∈ D, ∃ q ∈ D, q.1.1 = p.1.1 ∧ q.2.1 = p.2.1 ∧ g q = sw x y (g p))
    (h0 : ((0,0),(0,0)) ∈ D) (gx : g ((0,0),(0,0)) = x) : Base d D := by
  refine ⟨g,swapGrid g D x y,h,h.swap D x y hx hy hD pr pc pb,fun p hp => by simp [swapGrid,hp],?_⟩
  simp only [swapGrid,h0,ite_true,gx,swL]
  exact hxy

theorem baseTr {D D' : List Cell} (b : Base d.tr D) (m : ∀ p : Cell, (p.2,p.1) ∈ D → p ∈ D') :
    Base d D' := by
  obtain ⟨g,h,og,oh,out,ne⟩ := b
  exact ⟨trGrid g,trGrid h,og.tr,oh.tr,fun p hp => out _ (fun q => hp (m p q)),ne⟩

/-! ## I型：行 (0,0),(0,1) と列 (0,0),(1,0) の長方形 -/

def tI (j k : Nat) : Nat := if (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 1) then 1 else 0
def TI (d : Size) (i j k : Nat) : Nat := ad d.b i (tI j k)
def KI (d : Size) (β k : Nat) : Nat := if β = 0 then ng d.a k else k
def S0 (_ _ x : Nat) : Nat := x
def gI (d : Size) : Grid := fam d (TI d) (KI d) S0

theorem tIl (j k : Nat) : tI j k < d.b := by have := d.hb; unfold tI; split <;> omega

theorem famI : FamH d (TI d) (KI d) S0 where
  Tl i j k hi _ _ := adLt hi (tIl j k)
  Ti i i' j k hi hi' _ _ e := adInjL (tIl j k) hi hi' e
  Kl β k _ hk := by unfold KI; split; exact ngLt hk; exact hk
  Ki β k k' _ hk hk' e := by unfold KI at e; split at e; exact ngInj hk hk' e; exact e
  Sl _ _ _ _ _ h := h
  Si _ _ _ _ _ _ _ _ e := e
  col i i' j j' k l hi hi' hj hj' hk hl t e := by
    simp only [S0] at e
    have jj := adInjL (by unfold KI; split; exact ngLt hk; exact hk) hj hj' e
    subst jj
    exact adInjL (tIl j k) hi hi' t

def DI : List Cell := [((0,0),(0,0)),((0,1),(1,0)),((0,1),(0,0)),((0,0),(1,0))]

theorem baseI (d : Size) : Base d DI := by
  have ha := d.ha
  have hb := d.hb
  have v1 : gI d ((0,0),(0,0)) = 0 := by
    simp (disch := omega) [gI,fam,bet,TI,tI,KI,S0,ad0l,ad0r]
  have v2 : gI d ((0,1),(1,0)) = 0 := by
    simp (disch := omega) [gI,fam,bet,TI,tI,KI,S0,ad0l,ad0r,ngPos,ad1]
  have v3 : gI d ((0,1),(0,0)) = d.b + 1 := by
    simp (disch := omega) [gI,fam,bet,TI,tI,KI,S0,ad0l,ad0r]
  have v4 : gI d ((0,0),(1,0)) = d.b + 1 := by
    simp (disch := omega) [gI,fam,bet,TI,tI,KI,S0,ad0l,ad0r]
  have nb : d.b + 1 < N d := by
    have := Nat.mul_le_mul_right d.b ha
    simp only [N]; omega
  refine baseOfSwap (g := gI d) (famOk famI) DI 0 (d.b+1) (by omega) nb (by omega) ?_ ?_ ?_ ?_ (by simp [DI]) v1
  · intro p hp
    simp only [DI,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> simp [RowOk,ColOk] <;> omega
  · intro p hp
    simp only [DI,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨((0,0),(1,0)),by simp [DI],rfl,by rw [v1,v4]; simp⟩
    · exact ⟨((0,1),(0,0)),by simp [DI],rfl,by rw [v2,v3]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [DI],rfl,by rw [v2,v3]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [DI],rfl,by rw [v1,v4]; simp⟩
  · intro p hp
    simp only [DI,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨((0,1),(0,0)),by simp [DI],rfl,by rw [v1,v3]; simp⟩
    · exact ⟨((0,0),(1,0)),by simp [DI],rfl,by rw [v2,v4]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [DI],rfl,by rw [v1,v3]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [DI],rfl,by rw [v2,v4]; simp⟩
  · intro p hp
    simp only [DI,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact ⟨((0,1),(0,0)),by simp [DI],rfl,rfl,by rw [v1,v3]; simp⟩
    · exact ⟨((0,0),(1,0)),by simp [DI],rfl,rfl,by rw [v2,v4]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [DI],rfl,rfl,by rw [v1,v3]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [DI],rfl,rfl,by rw [v2,v4]; simp⟩

/-! ## II型：I型の転置。行 (0,0),(1,0) と列 (0,0),(0,1) -/

def DII : List Cell := [((0,0),(0,0)),((1,0),(0,1)),((0,0),(0,1)),((1,0),(0,0))]

theorem baseII (d : Size) : Base d DII := by
  refine baseTr (baseI d.tr) ?_
  rintro ⟨⟨r1,r2⟩,⟨c1,c2⟩⟩ m
  simp [DI,DII] at m ⊢
  omega

/-! ## III型（a≥3）
帯1の β=0 の数字だけ α の 0 と 1 を入れ替える。そのため列の単射性は別に示す。 -/

def t3 (j k : Nat) : Nat := if (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) then 1 else 0
def T3 (d : Size) (i j k : Nat) : Nat :=
  if j = 1 ∧ k = 0 then ad d.b i (d.b - 1) else ad d.b (ng d.b i) (t3 j k)
def K3 (d : Size) (β k : Nat) : Nat := if β = 1 then ng d.a k else k
def S3 (i β x : Nat) : Nat := if i = 1 ∧ β = 0 then sw 0 1 x else x
def g3 (d : Size) : Grid := fam d (T3 d) (K3 d) S3

theorem t3l (j k : Nat) : t3 j k < d.b := by have := d.hb; unfold t3; split <;> omega

theorem T3one (j k : Nat) : T3 d 1 j k =
    if (j = 1 ∧ k = 0) ∨ (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1) then 0 else d.b - 1 := by
  have := d.hb
  unfold T3 t3 ad ng
  by_cases c1 : j = 1 ∧ k = 0
  · simp only [c1,true_or,ite_true,and_self]; split <;> omega
  · by_cases c2 : (j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)
    · simp only [c1,c2,ite_true,ite_false,or_true,Nat.one_ne_zero]; split <;> omega
    · simp only [c1,c2,ite_false,or_self,Nat.one_ne_zero]; split <;> omega

-- 帯1で α が 0 と 1 の β=0 の数字は、どの縦帯でも同じ列にある。
theorem sc3 (h3 : 3 ≤ d.a) {j j' k : Nat} (hj : j < d.a) (hj' : j' < d.a) (hk : k < d.a)
    (e0 : ad d.a j k = 0) (e1 : ad d.a j' k = 1) : T3 d 1 j k = T3 d 1 j' k := by
  rw [adEq] at e0 e1
  rw [T3one,T3one]
  split <;> split <;> first | rfl | omega

theorem T3l : ∀ i j k, i < d.b → j < d.a → k < d.a → T3 d i j k < d.b := by
  intro i j k hi _ _
  have := d.hb
  unfold T3; split
  · exact adLt hi (by omega)
  · exact adLt (ngLt hi) (t3l j k)
theorem T3i : ∀ i i' j k, i < d.b → i' < d.b → j < d.a → k < d.a → T3 d i j k = T3 d i' j k →
    i = i' := by
  intro i i' j k hi hi' _ _ e
  have := d.hb
  unfold T3 at e
  split at e
  · exact adInjL (by omega) hi hi' e
  · exact ngInj hi hi' (adInjL (t3l j k) (ngLt hi) (ngLt hi') e)
theorem K3l : ∀ β k, β < d.b → k < d.a → K3 d β k < d.a := by
  intro β k _ hk; unfold K3; split; exact ngLt hk; exact hk

theorem fam3 (h3 : 3 ≤ d.a) : FamH d (T3 d) (K3 d) S3 where
  Tl := T3l
  Ti := T3i
  Kl := K3l
  Ki β k k' _ hk hk' e := by unfold K3 at e; split at e; exact ngInj hk hk' e; exact e
  Sl i β x _ _ hx := by unfold S3; split; exact swLt (by omega) (by omega) hx; exact hx
  Si i β x y _ _ _ _ e := by unfold S3 at e; split at e; exact swInj e; exact e
  col i i' j j' k l hi hi' hj hj' hk hl t e := by
    have ha := d.ha
    generalize hB : ad d.b l (T3 d i j k) = B at e
    have rl := adLt hj (K3l B k (hB ▸ adLt hl (T3l i j k hi hj hk)) hk)
    have rl' := adLt hj' (K3l B k (hB ▸ adLt hl (T3l i j k hi hj hk)) hk)
    -- 帯1と別の帯の比較：同じ列の補題で帯の番号が一致してしまう
    have cross : ∀ {j j' i'}, j < d.a → j' < d.a → i' < d.b → i' ≠ 1 →
        T3 d 1 j k = T3 d i' j' k → sw 0 1 (ad d.a j k) = ad d.a j' k → False := by
      intro j j' i' hj hj' hi' n t e
      have hb := d.hb
      by_cases r0 : ad d.a j k = 0
      · rw [r0,swL] at e
        exact n (T3i _ _ _ _ (by omega) hi' hj' hk ((sc3 h3 hj hj' hk r0 e.symm).symm.trans t)).symm
      · by_cases r1 : ad d.a j k = 1
        · rw [r1,swR] at e
          exact n (T3i _ _ _ _ (by omega) hi' hj' hk ((sc3 h3 hj' hj hk e.symm r1).trans t)).symm
        · have : sw 0 1 (ad d.a j k) = ad d.a j k := by unfold sw; simp [r0,r1]
          rw [this] at e
          have jj := adInjL hk hj hj' e
          subst jj
          exact n (T3i _ _ _ _ (by omega) hi' hj hk t).symm
    have hb := d.hb
    by_cases c1 : i = 1 ∧ B = 0 <;> by_cases c2 : i' = 1 ∧ B = 0
    · omega
    · obtain ⟨rfl,rfl⟩ := c1
      have n : i' ≠ 1 := fun x => c2 ⟨x,rfl⟩
      simp only [S3,n,and_self,false_and,ite_true,ite_false,K3,Nat.zero_ne_one] at e
      exact (cross hj hj' hi' n t e).elim
    · obtain ⟨rfl,rfl⟩ := c2
      have n : i ≠ 1 := fun x => c1 ⟨x,rfl⟩
      simp only [S3,n,and_self,false_and,ite_true,ite_false,K3,Nat.zero_ne_one] at e
      exact (cross hj' hj hi n t.symm e.symm).elim
    · simp only [S3,c1,c2,ite_false] at e
      have jj := adInjL (K3l B k (hB ▸ adLt hl (T3l i j k hi hj hk)) hk) hj hj' e
      subst jj
      exact T3i _ _ _ _ hi hi' hj hk t

def D3 : List Cell :=
  [((0,0),(0,0)),((0,1),(1,0)),((1,0),(0,1)),((0,1),(0,1)),((0,0),(1,0)),((1,0),(0,0))]

theorem baseIIIa (d : Size) (h3 : 3 ≤ d.a) : Base d D3 := by
  have hb := d.hb
  have v1 : g3 d ((0,0),(0,0)) = 1 := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r]
  have v2 : g3 d ((0,1),(1,0)) = 1 := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r,ngPos,ad1]
  have v3 : g3 d ((1,0),(0,1)) = 1 := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r,ngPos,ad1']
  have w1 : g3 d ((0,1),(0,1)) = d.b := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r,ngPos,ad1]
  have w2 : g3 d ((0,0),(1,0)) = d.b := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r]
  have w3 : g3 d ((1,0),(0,0)) = d.b := by
    simp (disch := omega) [g3,fam,bet,T3,t3,K3,S3,ad0l,ad0r,ngPos,ad1']
  have nb : d.b < N d := by
    have := Nat.mul_le_mul_right d.b d.ha
    simp only [N]; omega
  refine baseOfSwap (g := g3 d) (famOk (fam3 h3)) D3 1 d.b (by omega) nb (by omega) ?_ ?_ ?_ ?_
    (by simp [D3]) v1
  · intro p hp
    simp only [D3,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RowOk,ColOk] <;> omega
  · intro p hp
    simp only [D3,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨((0,0),(1,0)),by simp [D3],rfl,by rw [v1,w2]; simp⟩
    · exact ⟨((0,1),(0,1)),by simp [D3],rfl,by rw [v2,w1]; simp⟩
    · exact ⟨((1,0),(0,0)),by simp [D3],rfl,by rw [v3,w3]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [D3],rfl,by rw [v2,w1]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [D3],rfl,by rw [v1,w2]; simp⟩
    · exact ⟨((1,0),(0,1)),by simp [D3],rfl,by rw [v3,w3]; simp⟩
  · intro p hp
    simp only [D3,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨((1,0),(0,0)),by simp [D3],rfl,by rw [v1,w3]; simp⟩
    · exact ⟨((0,0),(1,0)),by simp [D3],rfl,by rw [v2,w2]; simp⟩
    · exact ⟨((0,1),(0,1)),by simp [D3],rfl,by rw [v3,w1]; simp⟩
    · exact ⟨((1,0),(0,1)),by simp [D3],rfl,by rw [v3,w1]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [D3],rfl,by rw [v2,w2]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [D3],rfl,by rw [v1,w3]; simp⟩
  · intro p hp
    simp only [D3,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨((0,1),(0,1)),by simp [D3],rfl,rfl,by rw [v1,w1]; simp⟩
    · exact ⟨((0,0),(1,0)),by simp [D3],rfl,rfl,by rw [v2,w2]; simp⟩
    · exact ⟨((1,0),(0,0)),by simp [D3],rfl,rfl,by rw [v3,w3]; simp⟩
    · exact ⟨((0,0),(0,0)),by simp [D3],rfl,rfl,by rw [v1,w1]; simp⟩
    · exact ⟨((0,1),(1,0)),by simp [D3],rfl,rfl,by rw [v2,w2]; simp⟩
    · exact ⟨((1,0),(0,1)),by simp [D3],rfl,rfl,by rw [v3,w3]; simp⟩

/-- III型の土台。a=2 のときは (b,a) 版を転置する。 -/
theorem baseIII (d : Size) (h : 3 ≤ d.a ∨ 3 ≤ d.b) : Base d D3 := by
  rcases h with h|h
  · exact baseIIIa d h
  · refine baseTr (baseIIIa d.tr h) ?_
    rintro ⟨⟨r1,r2⟩,⟨c1,c2⟩⟩ m
    simp [D3] at m ⊢
    omega

end Gen
