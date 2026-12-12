import RowsBasic

/-! A word with two copies of C has exactly three intervening binary zones. -/
namespace TernaryRows

private theorem at_first {w : Word} (hc : 0 < w.count C) :
    ∃ x y : Word, w = x ++ [C] ++ y ∧ x.count C = 0 := by
  induction w with
  | nil => simp at hc
  | cons c w ih =>
    by_cases h : c = C
    · subst c
      exact ⟨[],w,rfl,rfl⟩
    · rw [List.count_cons_of_ne h] at hc
      obtain ⟨x,y,he,hx⟩ := ih hc
      exact ⟨c::x,y,by rw [he]; rfl, by rw [List.count_cons_of_ne h,hx]⟩

theorem split_sample {a b q h D e : ℕ} {v : Word}
    (hs : Same v (sample a b q h D e)) :
    ∃ x y z : Word, v = zones x y z ∧ x.count C = 0 ∧ y.count C = 0 ∧ z.count C = 0 := by
  have hc : v.count C = 2 := by
    rw [hs.2.2.1]
    simp [sample,front,test,run,List.count_replicate,A,B,C]
  obtain ⟨x,w,rfl,hx⟩ := at_first (w:=v) (by omega)
  have hw : w.count C = 1 := by simpa [hx] using hc
  obtain ⟨y,z,rfl,hy⟩ := at_first (w:=w) (by omega)
  have hz : z.count C = 0 := by simpa [hy] using hw
  exact ⟨x,y,z,by simp [zones],hx,hy,hz⟩

end TernaryRows
