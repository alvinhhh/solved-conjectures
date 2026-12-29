import WalkAllocation

/-! Splitting a path's weight between its incidences. On a path with
two noncentral ends we split the strictly positive slack equally. -/
noncomputable section
namespace WalkExtrema.Graph

def endWeight (L a b : ℝ) : ℝ := by
  classical
  exact if central (level L a b) then
    if central (level L b a) then 21-5*L else 42-10*L-42*b/(L+a+b)
  else
    if central (level L b a) then 42*a/(L+a+b) else 21-5*L+21*(a-b)/(L+a+b)

lemma endWeight_sum (L a b : ℝ) :
    endWeight L a b + endWeight L b a = 42 - 10*L := by
  unfold endWeight
  rw [show L+b+a = L+a+b by ring]
  split_ifs <;> ring

variable {L a b : ℝ}

lemma PathData.positive (h : PathData L a b) : 0 < L := by
  rcases h.len with rfl|rfl|rfl|rfl <;> norm_num

private lemma PathData.as_fraction (h : PathData L a b) :
    42*(1/(L+b))/level L a b = 42*a/(L+a+b) := by
  have ha := h.ap
  have hd := add_pos h.positive h.bp
  have he := add_pos (add_pos h.positive ha) h.bp
  have hf : 0 < 1/a + 1/(L+b) := by positivity
  unfold level
  field_simp
  ring

private lemma PathData.as_surplus (h : PathData L a b) :
    42-10*L-42*b/(L+a+b) = surplus L a (1/(L+b)) := by
  have ha := h.ap
  have hd := add_pos h.positive h.bp
  have he := add_pos (add_pos h.positive ha) h.bp
  have hf : 0 < 1+a*(1/(L+b)) := by positivity
  unfold surplus
  field_simp
  ring

lemma PathData.noncentral (h : PathData L a b) (ha : ¬central (level L a b)) :
    42*(1/(L+b))/level L a b ≤ endWeight L a b ∧
    (42*(1/(L+b))/level L a b = endWeight L a b → central (level L b a)) := by
  rw [h.as_fraction,endWeight,ite_eq_right ha]
  by_cases hb : central (level L b a)
  · rw [ite_eq_left hb]
    exact ⟨le_rfl,fun _ => hb⟩
  rw [ite_eq_right hb]
  have hl : L+a+b < 4.2 := lt_of_not_ge fun e => ha (h.long e).2.1
  have hp := add_pos (add_pos h.positive h.ap) h.bp
  have he : 42*a/(L+a+b) < 21-5*L + 21*(a-b)/(L+a+b) := by
    rw [← sub_lt_iff_lt_add,← sub_div,div_lt_iff₀ hp]
    linarith only [mul_pos h.positive (sub_pos.mpr hl)]
  exact ⟨he.le,fun h' => (he.ne h').elim⟩

lemma PathData.middle (h : PathData L a b) (ha : central (level L a b)) :
    6 ≤ endWeight L a b ∧
    6+30*(1/(L+b)-0.282) ≤ endWeight L a b ∧
    (endWeight L a b ≤ 12 → 6+44*(1/(L+b)-0.282) ≤ endWeight L a b) ∧
    (endWeight L a b = 6 → L = 3 ∧ central (level L b a)) := by
  rw [endWeight,ite_eq_left ha]
  by_cases hb : central (level L b a)
  · rw [ite_eq_left hb]
    refine ⟨?_,?_,?_,fun e => ⟨by linarith only [e],hb⟩⟩
    · rcases h.both ha hb with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> linarith only [e]
    · rcases h.both ha hb with ⟨e,p⟩|⟨e,p⟩|⟨e,p⟩ <;> linarith only [e,p]
    · intro hw
      rcases h.both ha hb with ⟨e,p⟩|⟨e,p⟩|⟨e,p⟩ <;> linarith only [hw,e,p]
  rw [ite_eq_right hb,h.as_surplus]
  obtain ⟨p,r,s⟩ := mixed_share (h.mixed ha hb)
  exact ⟨p.le,r.le,fun hw => (s hw).le,fun hw => (p.ne hw.symm).elim⟩

end WalkExtrema.Graph
