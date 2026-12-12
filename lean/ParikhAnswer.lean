import ParikhUnique
import ParikhDictionary
import ParikhDistance
import ParikhWitness

/-! Unbounded minimum Hamming distance on a fixed ordered alphabet of size four. -/
namespace ParikhDistance

private theorem ham_self (w : Word) : ham w w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ham, ih]

theorem two_words (u : ℕ) (hu : 1 ≤ u) :
    ∃ w z : Word, w.length = 4*u+14 ∧ z.length = 4*u+14 ∧
      Same w z ∧ w ≠ z ∧ ham w z = 4*u+8 ∧
      (∀ v : Word, Same w v ↔ v = w ∨ v = z) ∧
      (∀ v t : Word, Same w v → Same w t → v ≠ t → ham v t = 4*u+8) := by
  let w := form u (2*u+5) 1 2
  let z := form u (2*u+5) 2 1
  have h₁ : Target u (2*u+5) w := first_target u
  have h₂ : Target u (2*u+5) z := second_target u
  have hf : ham w z = 4*u+8 := far u hu
  have hc (v : Word) : Same w v ↔ v = w ∨ v = z := by
    rw [classify_target h₁]
    constructor
    · exact unique_forms hu
    · rintro (rfl | rfl)
      · exact h₁
      · exact h₂
  refine ⟨w,z,(form_length u).1,(form_length u).2,(hc z).2 (.inr rfl),?_,hf,hc,?_⟩
  · intro he
    rw [he,ham_self] at hf
    omega
  · intro v t hv ht hne
    rcases (hc v).1 hv with rfl | rfl <;> rcases (hc t).1 ht with rfl | rfl
    · exact (hne rfl).elim
    · exact hf
    · rw [ham_comm]
      exact hf
    · exact (hne rfl).elim

/-- Every proposed bound fails on an ambiguous class, even over four letters. -/
theorem unbounded (k : ℕ) :
    ∃ w z : Word, Same w z ∧ w ≠ z ∧ w.length = z.length ∧ k < ham w z ∧
      (∀ v : Word, Same w v ↔ v = w ∨ v = z) ∧
      (∀ v t : Word, Same w v → Same w t → v ≠ t → k < ham v t) := by
  obtain ⟨w,z,hw,hz,hs,hn,hf,hc,ha⟩ := two_words (k+1) (by omega)
  refine ⟨w,z,hs,hn,hw.trans hz.symm,by omega,hc,?_⟩
  intro v t hv ht hne
  rw [ha v t hv ht hne]
  omega

end ParikhDistance
