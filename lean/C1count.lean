import C1two
-- ノート第3節の個数：隠すマス T は 7b−3 個、残りは (b−1)(4b−3) 個。
namespace Gen
set_option maxHeartbeats 8000000

variable {d : Size}

/-! ## 個数：|T| = 7b−3 -/

theorem cntIns (n m : Nat) (p : Nat → Bool) (hm : m < n) (hp : p m = false) :
    ((List.range n).filter fun l => decide (l = m) || p l).length =
      1 + ((List.range n).filter p).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.filter_append,List.length_append,
      List.length_append]
    by_cases e : m = n
    · subst e
      rw [List.filter_congr (p := fun l => decide (l = m) || p l) (q := p) (fun l hl => by
        have : l ≠ m := by have := List.mem_range.mp hl; omega
        simp [this])]
      simp [hp]; omega
    · rw [ih (by omega)]
      simp only [List.filter_cons,List.filter_nil]
      by_cases pn : p n <;> simp [pn,Ne.symm e] <;> omega

theorem cntF (n : Nat) : ((List.range n).filter fun _ => false).length = 0 := by simp

theorem cnt1 (n m : Nat) (hm : m < n) : ((List.range n).filter fun l => decide (l = m)).length = 1 := by
  have := cntIns n m (fun _ => false) hm rfl
  simp only [Bool.or_false] at this
  rw [this,cntF]

/-- 帯 i・行 j・縦帯 k の中で隠すマスの数。 -/
def vT (B i j k : Nat) : Nat :=
  if i = 0 then (if k = 0 then B else if j = 0 then 1 else 0)
  else if i + 1 = B then 1
  else if k = 0 then (if j = 0 then 1 else 0)
  else if i = 1 then 3 else 2

theorem innerT (hb3 : 3 ≤ d.b) (i j k : Nat) (hi : i < d.b) (hj : j < 2) (hk : k < 2) :
    ((List.range d.b).filter fun l => decide (HidT d ((i,j),(k,l)))).length = vT d.b i j k := by
  simp only [HidT]
  -- 1つの値だけの場合
  have one : ∀ m, m < d.b → (∀ l, l < d.b → (HT d.b i j k l ↔ l = m)) →
      ((List.range d.b).filter fun l => decide (HT d.b i j k l)).length = 1 := by
    intro m hm H
    rw [List.filter_congr (q := fun l => decide (l = m)) (fun l hl => by
      simp only [decide_eq_decide]; exact H l (List.mem_range.mp hl))]
    exact cnt1 _ _ hm
  have zero : (∀ l, l < d.b → ¬ HT d.b i j k l) →
      ((List.range d.b).filter fun l => decide (HT d.b i j k l)).length = 0 := by
    intro H
    rw [List.filter_congr (q := fun _ => false) (fun l hl => by
      simp only [decide_eq_false_iff_not]; exact H l (List.mem_range.mp hl))]
    exact cntF _
  unfold vT
  by_cases i0 : i = 0
  · subst i0
    by_cases k0 : k = 0
    · subst k0
      rw [List.filter_congr (q := fun _ => true) (fun l _ => by simp [HT])]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl)]; simp
    · by_cases j0 : j = 0
      · subst j0
        simp only [k0,ite_true,ite_false]
        exact one 0 (by omega) (fun l _ => by unfold HT; constructor <;> intro x <;> omega)
      · simp only [k0,j0,ite_true,ite_false]
        exact zero (fun l _ => by unfold HT; omega)
  · by_cases ib : i + 1 = d.b
    · simp only [i0,ib,ite_true,ite_false]
      by_cases k0 : k = 0
      · exact one j (by omega) (fun l _ => by unfold HT; constructor <;> intro x <;> omega)
      · by_cases j0 : j = 0
        · exact one 1 (by omega) (fun l _ => by unfold HT; constructor <;> intro x <;> omega)
        · exact one (d.b-1) (by omega) (fun l _ => by unfold HT; constructor <;> intro x <;> omega)
    · simp only [i0,ib,ite_false]
      by_cases k0 : k = 0
      · by_cases j0 : j = 0
        · subst k0; subst j0; simp only [ite_true]
          exact one 0 (by omega) (fun l _ => by unfold HT; constructor <;> intro x <;> omega)
        · subst k0; simp only [j0,ite_true,ite_false]
          exact zero (fun l _ => by unfold HT; omega)
      · simp only [k0,ite_false]
        by_cases i1 : i = 1
        · subst i1
          simp only [ite_true]
          rw [List.filter_congr (q := fun l => decide (l = 0) || (decide (l = 1) ||
              (decide (l = 2) || false))) (fun l hl => by
            rw [Bool.eq_iff_iff]; unfold HT
            simp only [Bool.or_eq_true,Bool.or_false,decide_eq_true_eq,true_and]; constructor <;> intro x <;> omega)]
          rw [cntIns _ _ _ (by omega) (by simp),cntIns _ _ _ (by omega) (by simp),
            cntIns _ _ _ (by omega) (by simp),cntF]
        · simp only [i1,ite_false]
          rw [List.filter_congr (q := fun l => decide (l = i) || (decide (l = i+1) || false))
            (fun l hl => by
            rw [Bool.eq_iff_iff]; unfold HT
            simp only [Bool.or_eq_true,Bool.or_false,decide_eq_true_eq,true_and]; constructor <;> intro x <;> omega)]
          rw [cntIns _ _ _ (by omega) (by simp),cntIns _ _ _ (by omega) (by simp),cntF]

theorem rowT (ha2 : d.a = 2) (hb3 : 3 ≤ d.b) (i j : Nat) (hi : i < d.b) (hj : j < 2) :
    ((cols d).filter fun c => decide (HidT d ((i,j),c))).length = vT d.b i j 0 + vT d.b i j 1 := by
  rw [cols,lenFilterCross]
  rw [sumEq (n := d.a) (g := fun k => vT d.b i j k) (fun k hk => innerT hb3 i j k hi hj (by omega))]
  rw [ha2]; rfl

/-- 帯 i で隠すマスの数。 -/
def FT (B i : Nat) : Nat := if i = 0 then 2*B+1 else if i = 1 then 7 else if i + 1 = B then 4 else 5

theorem sumFT (B : Nat) (hB : 3 ≤ B) : ((List.range B).map fun i => FT B i).sum + 3 = 7*B := by
  obtain ⟨m,rfl⟩ : ∃ m, B = m + 1 := ⟨B-1,by omega⟩
  rw [List.range_succ,List.map_append,List.sum_append]
  rw [sumEq (n := m) (g := fun i => if i = 0 then 2*(m+1)+1 else if i = 1 then 7 else 5)
    (fun i hi => by unfold FT; by_cases a : i = 0 <;> by_cases b : i = 1 <;> simp [a,b] <;> omega)]
  rw [sIf01 _ _ _ _ (by omega)]
  simp only [FT,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    show m ≠ 0 by omega,show m ≠ 1 by omega,ite_true,ite_false]
  omega

theorem hidT (ha2 : d.a = 2) (hb3 : 3 ≤ d.b) :
    ((cells d).filter fun p => decide (HidT d p)).length + 3 = 7*d.b := by
  rw [cells,lenFilterCross,rows,sumCross]
  rw [sumEq (n := d.b) (g := fun i => FT d.b i) (fun i hi => by
    rw [sumEq (n := d.a) (g := fun j => vT d.b i j 0 + vT d.b i j 1)
      (fun j hj => rowT ha2 hb3 i j hi (by omega))]
    rw [ha2]
    show vT d.b i 0 0 + vT d.b i 0 1 + (vT d.b i 1 0 + vT d.b i 1 1 + 0) = FT d.b i
    unfold vT FT
    repeat' split
    all_goals omega)]
  exact sumFT _ hb3

theorem patT : Pattern d (visT d) := ⟨(cnd (rnd d) (knd d)).filter _,fun p hp => (memVisT.mp hp).1⟩

theorem countT (ha2 : d.a = 2) (hb3 : 3 ≤ d.b) : (visT d).length = (d.b-1)*(4*d.b-3) := by
  have s : ((cells d).filter fun p => decide (HidT d p)).length +
      ((cells d).filter fun x => !decide (HidT d x)).length = (cells d).length := lenSplit _ _
  have l : (cells d).length = N d*N d := by simp [cells,rl,cl]
  have e : (visT d).length = ((cells d).filter fun x => !decide (HidT d x)).length := rfl
  have hc := hidT ha2 hb3
  obtain ⟨c,hc3⟩ : ∃ c, d.b = c + 3 := ⟨d.b-3,by omega⟩
  have nn : N d * N d = 4*(c*c) + 24*c + 36 := by
    simp only [N,ha2,hc3]; grind
  have rr : (d.b-1)*(4*d.b-3) = 4*(c*c) + 17*c + 18 := by
    rw [hc3,show c+3-1 = c+2 by omega,show 4*(c+3)-3 = 4*c+9 by omega]
    grind
  rw [rr]; omega

/-- ノート第3節：2×b ブロック（a=2, b≥3）で、(b−1)(4b−3) マスの普遍配置がある。 -/
theorem c1two (ha2 : d.a = 2) (hb3 : 3 ≤ d.b) :
    ∃ s, Pattern d s ∧ Universal d s ∧ s.length = (d.b-1)*(4*d.b-3) :=
  ⟨visT d,patT,universalT ha2 hb3,countT ha2 hb3⟩

#print axioms c1two
end Gen
