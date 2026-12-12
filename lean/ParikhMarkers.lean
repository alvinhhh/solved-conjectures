import ParikhAppend

/-! The two possible orders of the four outer letters. -/
namespace ParikhDistance
open Letter

def Plain (w : Word) : Prop := occ [a] w = 0 ∧ occ [d] w = 0

private def markers (w : Word) := occ [a] w + occ [d] w

private theorem cut (w : Word) (h : 0 < markers w) :
    ∃ (l : Word) (x : Letter) (r : Word), Plain l ∧ (x=a ∨ x=d) ∧
      w = l ++ [x] ++ r ∧ markers w = markers r + 1 := by
  induction w with
  | nil => simp [markers] at h
  | cons t w ih =>
    by_cases ht : t = a ∨ t = d
    · refine ⟨[], t, w, ⟨rfl, rfl⟩, ht, rfl, ?_⟩
      rcases ht with rfl | rfl <;> simp [markers, occ_cons] <;> omega
    · have ha : t ≠ a := fun he => ht (Or.inl he)
      have hd : t ≠ d := fun he => ht (Or.inr he)
      have hm : markers (t::w) = markers w := by simp [markers, occ_cons, ha, hd]
      obtain ⟨l, x, r, hp, hx, he, hc⟩ := ih (hm ▸ h)
      refine ⟨t::l, x, r, ?_, hx, ?_, hm.trans hc⟩
      · simpa [Plain, occ_cons, ha, hd] using hp
      · exact congrArg (List.cons t) he

theorem decompose (w : Word) (ha : occ [a] w = 2) (hd : occ [d] w = 2)
    (hf : ∀ l r : Word, w = l ++ [d] ++ r → 0 < occ [a] l)
    (hl : ∀ l r : Word, w = l ++ [a] ++ r → 0 < occ [d] r) :
    ∃ L R M T U : Word, Plain L ∧ Plain R ∧ Plain M ∧ Plain T ∧ Plain U ∧
      (w = L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U ∨
       w = L ++ [a] ++ R ++ [a] ++ M ++ [d] ++ T ++ [d] ++ U) := by
  have hc : markers w = 4 := by rw [markers, ha, hd]
  obtain ⟨L, i, v, hL, hi, e₁, c₁⟩ := cut w (by omega)
  obtain ⟨R, j, v', hR, hj, e₂, c₂⟩ := cut v (by omega)
  obtain ⟨M, k, v'', hM, hk, e₃, c₃⟩ := cut v' (by omega)
  obtain ⟨T, l, U, hT, hl', e₄, c₄⟩ := cut v'' (by omega)
  have hU : Plain U := by
    have h0 : markers U = 0 := by omega
    unfold markers at h0
    exact ⟨by omega, by omega⟩
  have hfirst : i = a := by
    rcases hi with hi | hi
    · exact hi
    · rw [hi] at e₁
      exact False.elim ((Nat.ne_of_lt (hf L v e₁)) hL.1.symm)
  subst i
  have he : w = L ++ [a] ++ R ++ [j] ++ M ++ [k] ++ T ++ [l] ++ U := by
    rw [e₁, e₂, e₃, e₄]
    simp only [List.append_assoc]
  have hlast : l = d := by
    rcases hl' with h | h
    · rw [h] at he
      exact False.elim ((Nat.ne_of_lt (hl _ U he)) hU.2.symm)
    · exact h
  subst l
  refine ⟨L, R, M, T, U, hL, hR, hM, hT, hU, ?_⟩
  rw [he] at ha
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · simp [app1, hL.1, hR.1, hM.1, hT.1, hU.1, occ_cons] at ha
  · exact Or.inr he
  · exact Or.inl he
  · simp [app1, hL.1, hR.1, hM.1, hT.1, hU.1, occ_cons] at ha

end ParikhDistance
