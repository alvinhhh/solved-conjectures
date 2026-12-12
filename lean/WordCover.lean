import WordStream
import Mathlib.Tactic.Ring

namespace WordsLower

/-- Every interval of length at least C*r contains r consecutive points in a block. -/
def Cover (P : ℕ → ℕ → Prop) (s t C : ℕ) : Prop :=
  ∀ a b r, 0 < r → s ≤ a → b ≤ t → a+C*r ≤ b →
    ∃ x, a ≤ x ∧ x+r ≤ b ∧ P x r

variable {P : ℕ → ℕ → Prop} {s t u C D : ℕ}

theorem Cover.trivial (h : ∀ x r, s ≤ x → x+r ≤ t → P x r) : Cover P s t 1 := by
  intro a b r _ ha hb hl
  rw [Nat.one_mul] at hl
  exact ⟨a,le_rfl,hl,h a r ha (by omega)⟩

theorem Cover.empty : Cover P s s 1 := by
  intro a b r hr ha hb hl
  rw [Nat.one_mul] at hl
  omega

theorem Cover.join (left : Cover P s t C) (right : Cover P t u D) :
    Cover P s u (C+D) := by
  intro a b r hr ha hb hl
  rw [Nat.add_mul] at hl
  by_cases e : a+C*r ≤ t
  · obtain ⟨x,i,j,k⟩ := left a (min b t) r hr ha (by omega) (by omega)
    exact ⟨x,i,by omega,k⟩
  · obtain ⟨x,i,j,k⟩ := right (max a t) b r hr (by omega) hb (by omega)
    exact ⟨x,by omega,j,k⟩

theorem Cover.weaken (c : Cover P s t C) (h : C ≤ D) : Cover P s t D := by
  intro a b r hr ha hb hl
  have := Nat.mul_le_mul_right r h
  exact c a b r hr ha hb (by omega)

theorem Cover.pad (left : Cover P s t C) : Cover P s (t+1) (C+2) := by
  apply left.join
  intro a b r hr ha hb hl
  omega

/-- Earlier stages together are no longer than their successor. -/
theorem growing_cover (F : ℕ → ℕ) (zero : F 0 = 0) (pos : ∀ j, j ≤ F j)
    (grow : ∀ j, 2*F j ≤ F (j+1))
    (blocks : ∀ j, Cover P (F j) (F (j+1)) C) (hc : 0 < C) :
    ∀ a r, 0 < r → ∃ x, a ≤ x ∧ x+r ≤ a+(3*C)*r ∧ P x r := by
  intro a r hr
  let b := a+3*C*r
  have hb : 0 < b := by unfold b; have := Nat.mul_pos hc hr; rw [Nat.mul_assoc]; omega
  have h : ∀ n, b ≤ F n → ∃ j, F j < b ∧ b ≤ F (j+1) := by
    intro n
    induction n with
    | zero => omega
    | succ j ih =>
      intro hj
      by_cases e : b ≤ F j
      · exact ih e
      · exact ⟨j,by omega,hj⟩
  obtain ⟨j,hj,hb'⟩ := h b (pos b)
  have eq : b = a+3*(C*r) := by unfold b; rw [Nat.mul_assoc]
  by_cases e : max a (F j) + C*r ≤ b
  · obtain ⟨x,i,l,k⟩ := blocks j _ b r hr (by omega) hb' e
    exact ⟨x,by omega,l,k⟩
  cases j with
  | zero => omega
  | succ j =>
    have := grow j
    obtain ⟨x,i,l,k⟩ := blocks j (max a (F j)) (F (j+1)) r hr (by omega) le_rfl (by omega)
    exact ⟨x,by omega,show x+r ≤ b by omega,k⟩

def GlobalCover (P : ℕ → ℕ → Prop) (C : ℕ) : Prop :=
  ∀ a r, 0 < r → ∃ x, a ≤ x ∧ x+r ≤ a+C*r ∧ P x r

theorem two_sided {α : Type} {w : ℕ → α} (cover : GlobalCover P C)
    (sub : ∀ a r x l, P a r → a ≤ x → x+l ≤ a+r → P x l)
    (hc : 0 < C) {s p m r : ℕ} (hr : 0 < r) (hm : C*(C*r) ≤ m)
    (h : Match w s p m) : ∃ x, P x r ∧ P (x+p) r ∧ Match w x p r := by
  obtain ⟨a,l,u,g⟩ := cover s _ (Nat.mul_pos hc hr)
  obtain ⟨b,t,v,k⟩ := cover (a+p) r hr
  refine ⟨b-p, sub _ _ _ _ g (by omega) (by omega), by rwa [Nat.sub_add_cancel (by omega)], ?_⟩
  intro i hi
  have e := h (b-p-s+i) (by omega)
  rwa [show s+(b-p-s+i)=b-p+i by omega, show s+p+(b-p-s+i)=b-p+p+i by omega] at e

end WordsLower
