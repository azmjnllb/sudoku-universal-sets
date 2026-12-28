import Base
namespace Gen
theorem remove {α : Type} [DecidableEq α] {l r : List α} (n : l.Nodup) (m : r.Nodup)
    (sub : r ⊆ l) : ∃ t : List α, t.Nodup ∧ t.length = l.length - r.length ∧
    ∀ x, x ∈ t ↔ x ∈ l ∧ x ∉ r := by
  induction r generalizing l with
  | nil => exact ⟨l,n,by simp,by simp⟩
  | cons a r ih =>
    obtain ⟨h,e⟩ := List.nodup_cons.mp m
    have y := sub (by simp : a ∈ a::r)
    have q : r ⊆ l.erase a := by
      intro x hx
      exact n.mem_erase_iff.mpr ⟨by intro eq; exact h (eq ▸ hx),sub (by simp [hx])⟩
    obtain ⟨t,nt,lt,mt⟩ := ih (n.erase a) e q
    refine ⟨t,nt,?_,?_⟩
    · rw [lt,List.length_erase_of_mem y,List.length_cons]; omega
    · intro x; rw [mt,n.mem_erase_iff,List.mem_cons]; grind

variable (d : Size)
theorem r0 : (0,0) ∈ rows d := by
  have := d.ha
  have := d.hb
  simp [rows]; omega
theorem c0 : (0,0) ∈ cols d := by
  have := d.ha
  have := d.hb
  simp [cols]; omega
theorem rl : (rows d).length = N d := by simp [rows,N,Nat.mul_comm]
theorem cl : (cols d).length = N d := by simp [cols,N]
theorem ibox {r c : Pair} (hr : r ∈ rows d) (hc : c ∈ cols d) :
    House d (box d (r.1,c.1)) ∧ (r,c) ∈ box d (r.1,c.1) := by
  simp [rows,cols] at hr hc
  refine ⟨.inr (.inr ⟨_,?_,rfl⟩),List.mem_map.mpr ⟨(r.2,c.2),?_,rfl⟩⟩
  · simp [rows,hr,hc]
  · simp [cols,hr,hc]
end Gen
