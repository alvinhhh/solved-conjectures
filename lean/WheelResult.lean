import WheelAlphabet
import WheelCertificate
import PowerAnswer

/-! The count is over strings, without multiplicity from starting
positions, possible periods or choices of alphabets. The error bound
is uniform even for alphabets depending on the length. -/
noncomputable section
namespace RationalPower.Wheels
open Filter

def leading : ℝ := ((1 + Real.sqrt 5) / 2) / 14

theorem upper {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    (rp w n : ℝ) ≤ leading * ((n : ℝ)+1)^2 + ((n : ℝ) - (Fac w n 1).card) / 2 := by
  obtain ⟨v,hv,hf⟩ := recode w n
  have a : (rp w n : ℝ) ≤ rp v n := Nat.cast_le.mpr hv
  have b : ((Fac w n 1).card : ℝ) ≤ (Fac v n 1).card := Nat.cast_le.mpr hf
  unfold leading
  linarith only [ordered_upper v n,a,b]

theorem unrestricted {α : Type*} [DecidableEq α] (w : ℕ → α) (n : ℕ) :
    rp w n ≤ extremum ℕ n := by
  obtain ⟨v,hv,_⟩ := recode w n
  exact hv.trans ((maximum ℕ n).2 v)

/-- Both finite estimates and the comparison of the three maxima. -/
theorem sharp_bounds (α : Type*) [DecidableEq α] [Nontrivial α] (n : ℕ) :
    leading * (n : ℝ)^2 - n ≤ (extremum Bool n : ℝ) ∧
    extremum Bool n ≤ extremum α n ∧ extremum α n ≤ extremum ℕ n ∧
    (extremum ℕ n : ℝ) ≤ leading * ((n : ℝ)+1)^2 + n/2 := by
  obtain ⟨w,hw⟩ := binary_lower n
  obtain ⟨v,hv⟩ := (maximum ℕ n).1
  have b : (rp w n : ℝ) ≤ extremum Bool n := Nat.cast_le.mpr ((maximum Bool n).2 w)
  obtain ⟨e,f⟩ := maximum_chain α n
  refine ⟨(sub_le_iff_le_add.mpr hw).trans b,e,f,?_⟩
  rw [← hv]
  linarith only [upper v n,Nat.cast_nonneg (α:=ℝ) (Fac v n 1).card]

theorem uniform_error (α : Type*) [DecidableEq α] [Nontrivial α] {n : ℕ} (hn : 1 ≤ n) :
    |(extremum α n : ℝ) - leading * (n : ℝ)^2| ≤ (n : ℝ) := by
  obtain ⟨lb,a,b,ub⟩ := sharp_bounds α n
  have ca : (extremum Bool n : ℝ) ≤ extremum α n := Nat.cast_le.mpr a
  have cb : (extremum α n : ℝ) ≤ extremum ℕ n := Nat.cast_le.mpr b
  have cn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l : leading ≤ 1/7 := by
    unfold leading
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have e := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*(n : ℝ)+1 by linarith only [cn])
  exact abs_le.mpr ⟨by linarith only [lb,ca],by linarith only [e,cn,ub,cb]⟩

theorem sharp_limit (A : ℕ → Type*) [∀ n, DecidableEq (A n)] [∀ n, Nontrivial (A n)] :
    Tendsto (fun n : ℕ => (extremum (A n) n : ℝ) / (n : ℝ)^2) atTop
      (nhds (((1 + Real.sqrt 5) / 2) / 14)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N+1,fun n hn => ?_⟩
  have posn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have big := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr (show N ≤ n by omega)))
  have err := uniform_error (A n) (n:=n) (by omega)
  rw [Real.dist_eq]
  change |(extremum (A n) n : ℝ) / (n : ℝ)^2 - leading| < ε
  have sq := pow_pos posn 2
  rw [div_sub' sq.ne',mul_comm ((n : ℝ)^2) leading,abs_div,abs_of_pos sq,div_lt_iff₀ sq]
  have strict := mul_lt_mul_of_pos_left big posn
  linarith only [err,strict]

end RationalPower.Wheels

#print axioms RationalPower.Wheels.leading
#print axioms RationalPower.Wheels.upper
#print axioms RationalPower.Wheels.unrestricted
#print axioms RationalPower.Wheels.sharp_bounds
#print axioms RationalPower.Wheels.uniform_error
#print axioms RationalPower.Wheels.sharp_limit
