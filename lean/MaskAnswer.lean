import MaskWindow

noncomputable section
namespace IntegerMask

variable {P : Prior} {n m : ℕ} {c B g L D : ℝ} {q v : ℤ → ℝ}

/-- Move all exterior mass to zero, then mix with a comparison law. -/
theorem improve (hq : Feasible q c) (outside : ¬ inside n q)
    (hv : Feasible v D) (win : inside n v) (hg : 0 < g)
    (better : value P v + g < value P q) (size : D ≤ ((n:ℝ)+1)*g) :
    ∃ w, Feasible w c ∧ inside n w ∧ value P w < value P q := by
  let t := lost n q
  have ht : 0 < t := lost_pos hq outside
  let a := g/(g+t)
  let b := t/(g+t)
  have ht' : 0 < g+t := by positivity
  have ha : 0 < a := div_pos hg ht'
  have hb : 0 < b := div_pos ht ht'
  have hab : a+b = 1 := by rw [show a+b = (g+t)/(g+t) from (add_div _ _ _).symm, div_self ht'.ne']
  have balance : a*t = b*g := by unfold a b; ring
  let e := fun i : ℤ => if i = 0 then b*g else 0
  have ep : ∀ i, 0 ≤ e i := by
    intro i
    unfold e
    split <;> positivity
  have es : Summable e :=
    summable_of_ne_finset_zero (s := {0}) fun i hi => ite_eq_right (by simpa using hi)
  have en : ∑' i, e i = b*g := by
    exact tsum_ite_eq (0:ℤ) (fun _ => b*g)
  obtain ⟨sc,sm,hm,hcost⟩ := cut_sum hq n
  let w := fun i => a*cut n q i + b*v i + e i
  have hw : ∀ i, 0 ≤ w i := fun i => add_nonneg
    (add_nonneg (mul_nonneg ha.le (cut_bounds hq n i).1) (mul_nonneg hb.le (hv.pos i))) (ep i)
  have sumw := ((sc.hasSum.mul_left a).add (hv.sm.hasSum.mul_left b)).add es.hasSum
  have hsw : Summable w := sumw.summable
  have mass : ∑' i, w i = 1 := by
    refine sumw.tsum_eq.trans ?_
    rw [hv.norm,en,← balance,mul_one,add_right_comm,← mul_add]
    exact (show a*((∑' i, cut n q i) + lost n q)+b = 1 by rw [hm,mul_one,hab])
  have wc : charge w = fun i => a*charge (cut n q) i + b*charge v i := by
    funext i
    by_cases hi : i = 0
    · simp [hi,charge]
    simp only [charge,w,e,ite_eq_right hi]
    ring
  have costw : HasSum (charge w) (a*cost (cut n q) + b*cost v) := by
    rw [wc]
    exact (sm.hasSum.mul_left a).add (hv.finite.hasSum.mul_left b)
  have bound : cost w ≤ c := by
    have saved : b*cost v ≤ a*(((n:ℝ)+1)*t) := by
      refine (mul_le_mul_of_nonneg_left (hv.bound.trans size) hb.le).trans ?_
      rw [mul_left_comm,← balance,mul_left_comm a]
    have hc : 0 ≤ cost q := tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (hq.pos i)
    apply le_trans _ hq.bound
    unfold cost at *
    rw [costw.tsum_eq]
    exact (add_le_add_right saved _).trans (by
      rw [← mul_add]
      exact (mul_le_mul_of_nonneg_left hcost ha.le).trans
        (mul_le_of_le_one_left hc (by linarith only [hb,hab])))
  refine ⟨w,⟨hw,hsw,mass,costw.summable,bound⟩,?_,?_⟩
  · intro i hi
    have hn : i ≠ 0 := by intro h; simp [h] at hi; omega
    simp [w,cut,hi.not_ge,e,hn,win i hi]
  · have est := value_estimate P ha.le hb.le hq.pos hv.pos hw hq.sm hv.sm hsw ep es
      (fun i => add_le_add_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (cut_bounds hq n i).2 ha.le) _) _)
    rw [en,add_assoc,← mul_add] at est
    exact est.trans_lt ((add_lt_add_right (mul_lt_mul_of_pos_left better hb) _).trans_eq
      (by rw [← add_mul,hab,one_mul]))

/-- A finite lower certificate and one cheaper-in-value comparison law
certify exact localization simultaneously for all budgets through B. -/
theorem localization (low : lower P m B L) (hv : Feasible v D) (win : inside n v)
    (hg : 0 < g) (gap : value P v + g < L) (size : D ≤ ((n:ℝ)+1)*g)
    (hc : c ≤ B) (hq : Feasible q c) :
    inside n q ∨ ∃ w, Feasible w c ∧ inside n w ∧ value P w < value P q := by
  by_cases out : inside n q
  · exact .inl out
  exact .inr (improve hq out hv win hg (gap.trans_le (lower_global hq hc low)) size)

/-- Exact decision equivalence at every objective level, using the same
window for the whole interval of budgets. -/
theorem finite_frontier (low : lower P m B L) (hv : Feasible v D) (win : inside n v)
    (hg : 0 < g) (gap : value P v + g < L) (size : D ≤ ((n:ℝ)+1)*g) :
    ∀ c ≤ B, ∀ r : ℝ,
    (∃ q, Feasible q c ∧ value P q ≤ r) ↔
      ∃ q, Feasible q c ∧ inside n q ∧ value P q ≤ r := by
  intro c hc r
  constructor
  · rintro ⟨q,hq,hval⟩
    rcases localization low hv win hg gap size hc hq with h|⟨w,hw,hin,hl⟩
    · exact ⟨q,hq,h,hval⟩
    exact ⟨w,hw,hin,hl.le.trans hval⟩
  rintro ⟨q,hq,_,hval⟩
  exact ⟨q,hq,hval⟩

end IntegerMask

#print axioms IntegerMask.improve
#print axioms IntegerMask.localization
#print axioms IntegerMask.finite_frontier
