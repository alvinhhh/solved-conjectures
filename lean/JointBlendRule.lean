import JointNecessity

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

/-! One initial random choice between two complete policies. -/
variable {V : Block} {t : ℝ}

def blend (P Q : RandomPolicy V) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    RandomPolicy V where
  state h X := (1-t)*P.state h X + t*Q.state h X
  move h U X Y := (1-t)*P.move h U X Y + t*Q.move h U X Y
  initial := by
    intro X hx
    rw [P.initial X hx,Q.initial X hx]
    ring
  nonneg := by
    intro h X hx
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (P.nonneg h X hx))
      (mul_nonneg ht (Q.nonneg h X hx))
  total := by
    intro h
    rw [sum_add_distrib,← mul_sum,← mul_sum,P.total,Q.total]
    ring
  joint := by
    intro h U X Y hx hy
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (P.joint h U X Y hx hy))
      (mul_nonneg ht (Q.joint h U X Y hx hy))
  row := by
    intro h U X hx
    rw [sum_add_distrib,← mul_sum,← mul_sum,P.row h U X hx,Q.row h U X hx]
  col := by
    intro h U Y hy
    rw [sum_add_distrib,← mul_sum,← mul_sum,P.col h U Y hy,Q.col h U Y hy]
  valid := by
    intro h U X Y hx hy hp
    by_cases ha : 0 < P.move h U X Y
    · exact P.valid h U X Y hx hy ha
    by_cases hb : 0 < Q.move h U X Y
    · exact Q.valid h U X Y hx hy hb
    exact (not_le.mpr hp (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (le_of_not_gt ha))
      (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hb)))).elim

theorem blend_avg (P Q : RandomPolicy V) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : History) (f : Block → ℝ) :
    (blend P Q t ht hu).avg h f = (1-t)*P.avg h f + t*Q.avg h f := by
  unfold RandomPolicy.avg
  simp only [blend,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  ring

theorem blend_mass (P Q : RandomPolicy V) (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : History) (S : Block) :
    mass (blend P Q t ht hu).load h S =
      (1-t)*mass P.load h S + t*mass Q.load h S := by
  rw [(blend P Q t ht hu).mass_eq,blend_avg,P.mass_eq,Q.mass_eq]

def frontier (t : ℝ) (n : ℕ) : ℝ :=
  if n%4 = 3 then t/28 else if n%4 = 1 ∧ n ≠ 1 then 3*(1-t)/112 else 0

theorem frontier_mix (t : ℝ) (n : ℕ) :
    frontier t n = (1-t)*frontier 0 n + t*frontier 1 n := by
  unfold frontier
  split_ifs <;> ring

def Fits (P : RandomPolicy V) (m n : ℕ) (x : ℝ) : Prop :=
  ∀ h : History, h.length = m → Both 3 2 V h → Size n h →
    (n:ℝ) ≤ mass P.load h V + lossThree n + x

def InRange (V : Block) (m n : ℕ) : Prop := 0 < n ∧ n ≤ V.card ∧ n ≤ m

def Achieves (V : Block) (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ P : RandomPolicy V, ∀ n, InRange V m n → Fits P m n (f n)

theorem Fits.blend {P Q : RandomPolicy V} {m n : ℕ} {x y : ℝ}
    (hp : Fits P m n x) (hq : Fits Q m n y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Fits (Joint.blend P Q t ht hu) m n ((1-t)*x + t*y) := by
  intro h hl hb hs
  rw [blend_mass]
  linarith only [mul_le_mul_of_nonneg_left (hp h hl hb hs) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hq h hl hb hs) ht]

end
end DegreeGap.Joint

namespace DegreeGap.Joint
open Finset Caps Duel
noncomputable section

variable {V W : Block} {P : RandomPolicy V} {h : History} {m n : ℕ} {t : ℝ}

theorem take_one (p : Mode) (hl : Legal 2 V h) (hm : Matching h W) (hw : W.card = 1) :
    1 ≤ mass (policy p V).load h V := by
  induction hm with
  | nil => simp at hw
  | @skip h W U _ ih =>
    refine (ih (fun A ha => hl A (List.mem_cons_of_mem U ha)) hw).trans ?_
    exact sum_le_sum fun i _ => (policy p V).feasible.mono h U i
  | @edge h W U i _ hi _ _ =>
    have hh := funds_one p hl hi
    have hv : i ∈ V := (hl U (List.mem_cons_self ..)).1 hi
    have hg : value p V h i ≤ mass (value p V) h V :=
      single_le_sum (f:=value p V h) (fun j _ => (policy p V).feasible.lo h j) hv
    change 1 ≤ mass (value p V) _ _
    linarith only [hh,hg]

theorem ordinary_cost (n : ℕ) :
    startBank .evenCase n = 126 * (n/4) + remainder n + (if n%4 = 1 then 3 else 0) := by
  simp only [startBank,bank,remainder]
  split_ifs <;> omega

theorem special_cost (n : ℕ) :
    startBank .special n = 126 * (n/4) + remainder n + (if n%4 = 3 then 4 else 0) := by
  simp only [startBank,bank,remainder]
  split_ifs <;> omega

theorem ordinary_fits (V : Block) (m n : ℕ) :
    Fits (policy .evenCase V) m n (frontier 0 n) := by
  intro h _ hb hs
  obtain ⟨W,hw,he⟩ := hs.2
  by_cases h1 : n = 1
  · subst h1
    simpa [lossThree,frontier] using take_one .evenCase hb.1 hw he
  have hp := pay_all (p:=.evenCase) hb hw
  rw [he,ordinary_cost,Nat.cast_add] at hp
  rw [lossThree,ite_eq_right h1,frontier]
  by_cases h3 : n%4 = 3
  · simp only [h3,show (3:ℕ) ≠ 1 from by decide,ite_false,ite_true,Nat.cast_zero] at hp ⊢
    linarith only [hp]
  by_cases h5 : n%4 = 1
  · rw [ite_eq_left h5,Nat.cast_ofNat] at hp
    rw [ite_eq_right h3,ite_eq_left (And.intro h5 h1)]
    linarith only [hp]
  rw [ite_eq_right h5,Nat.cast_zero] at hp
  rw [ite_eq_right h3,ite_eq_right (fun z => h5 z.1)]
  linarith only [hp]

theorem special_fits (V : Block) (m n : ℕ) :
    Fits (policy .special V) m n (frontier 1 n) := by
  intro h _ hb hs
  obtain ⟨W,hw,he⟩ := hs.2
  by_cases h1 : n = 1
  · subst h1
    simpa [lossThree,frontier] using take_one .special hb.1 hw he
  have hp := pay_all (p:=.special) hb hw
  rw [he,special_cost,Nat.cast_add] at hp
  rw [lossThree,ite_eq_right h1,frontier]
  by_cases h3 : n%4 = 3
  · rw [ite_eq_left h3,Nat.cast_ofNat] at hp
    rw [ite_eq_left h3]
    linarith only [hp]
  rw [ite_eq_right h3,Nat.cast_zero] at hp
  rw [ite_eq_right h3]
  split <;> linarith only [hp]

theorem on_frontier (V : Block) (m : ℕ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Achieves V m (frontier t) := by
  refine ⟨blend (policy .evenCase V) (policy .special V) t ht hu,?_⟩
  intro n _
  rw [frontier_mix t n]
  exact (ordinary_fits V m n).blend (special_fits V m n) ht hu

theorem Achieves.weaken {f g : ℕ → ℝ} (r : Achieves V m f)
    (hg : ∀ n, InRange V m n → f n ≤ g n) : Achieves V m g := by
  obtain ⟨P,hP⟩ := r
  exact ⟨P,fun n hr h hl hb hs =>
    (hP n hr h hl hb hs).trans (add_le_add le_rfl (hg n hr))⟩

theorem Fits.nonnegative {x : ℝ} (r : Fits P m n x) (hr : InRange V m n) : 0 ≤ x := by
  obtain ⟨h,hl,hb,hs,hu⟩ := (hard_three n).pad P hr.2.1 hr.2.2
  linarith only [hu,r h hl hb hs]

end
end DegreeGap.Joint
