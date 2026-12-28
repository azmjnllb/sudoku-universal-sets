import Std
namespace Gen
set_option maxHeartbeats 1500000
def cross {α β : Type} (l : List α) (r : List β) := l.flatMap fun i => r.map (Prod.mk i)
@[simp] theorem cmem {α β : Type} {l : List α} {r : List β} {p : α × β} :
    p ∈ cross l r ↔ p.1 ∈ l ∧ p.2 ∈ r := by
  cases p; simp [cross]
@[simp] theorem clen {α β : Type} (l : List α) (r : List β) :
    (cross l r).length = l.length * r.length := by
  simp [cross,List.length_flatMap,List.map_const',List.sum_replicate_nat]
theorem ndmap {α β : Type} {l : List α} (n : l.Nodup) {f : α → β}
    (e : ∀ i j, f i = f j → i = j) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} h a => h (e i j a)) n)
theorem cnd {α β : Type} {l : List α} {r : List β} (n : l.Nodup) (m : r.Nodup) :
    (cross l r).Nodup := by
  induction l with
  | nil => simp [cross]
  | cons i l ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp n
    change (r.map (Prod.mk i) ++ cross l r).Nodup
    refine List.nodup_append.mpr ⟨ndmap m (by simp),ih t,?_⟩
    intro p hp q hq eq
    subst q
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact h (cmem.mp hq).1

abbrev Pair := Nat × Nat
abbrev Cell := Pair × Pair
abbrev Grid := Cell → Nat
structure Size where
  a : Nat
  b : Nat
  ha : 2 ≤ a
  hb : 2 ≤ b
variable (d : Size)
def N := d.a*d.b
def rows := cross (List.range d.b) (List.range d.a)
def cols := cross (List.range d.a) (List.range d.b)
def cells := cross (rows d) (cols d)
def row (r : Pair) := (cols d).map (Prod.mk r)
def col (c : Pair) := (rows d).map fun r => (r,c)
def box (p : Pair) := (cols d).map fun t => ((p.1,t.1),(p.2,t.2))
def House (u : List Cell) :=
  (∃ r ∈ rows d, u = row d r) ∨ (∃ c ∈ cols d, u = col d c) ∨
  (∃ p ∈ rows d, u = box d p)
def Valid (g : Grid) := ∀ u, House d u → (u.map g).Perm (List.range (N d))
def Agree (g h : Grid) (s : List Cell) := ∀ i ∈ s, g i = h i
def Universal (s : List Cell) := ∀ g h, Valid d g → Valid d h → Agree g h s → Agree g h (cells d)
def Pattern (s : List Cell) := s.Nodup ∧ s ⊆ cells d
def Minimal (s : List Cell) := Pattern d s ∧ Universal d s ∧ ∀ i ∈ s, ¬ Universal d (s.erase i)
theorem rnd : (rows d).Nodup := cnd List.nodup_range List.nodup_range
theorem knd : (cols d).Nodup := cnd List.nodup_range List.nodup_range
theorem hnd {u} (h : House d u) : u.Nodup := by
  rcases h with ⟨r,_,rfl⟩|⟨c,_,rfl⟩|⟨p,_,rfl⟩
  · exact ndmap (knd d) (by simp)
  · exact ndmap (rnd d) (by simp)
  · exact ndmap (knd d) (by intro i j; cases i; cases j; simp)
@[simp] theorem rm {r c} : (r,c) ∈ row d r ↔ c ∈ cols d := by simp [row]
@[simp] theorem km {r c} : (r,c) ∈ col d c ↔ r ∈ rows d := by simp [col]
@[simp] theorem bm {p : Pair} {i j} : ((p.1,i),(p.2,j)) ∈ box d p ↔ (i,j) ∈ cols d := by
  simp [box]
end Gen
