import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-!
The algebraic and differential steps for the two low-degree examples.
The moment bounds and orthogonality equations are explicit hypotheses.
The additive constant in each solution is unrestricted.
-/

noncomputable section
namespace SharpZeros

/-- Laguerre moments at t = 1/4096. Here y = x - 1, I,J,h integrate
1,y,y² against exp(-x)/(y²+t²). The last two equations impose orthogonality. -/
def LaguerreData (I J h B C : ℝ) : Prop :=
  4096/9 < I ∧ -3 ≤ J ∧ J ≤ 3 ∧ 1 - 1/1024 ≤ h ∧ h ≤ 1 ∧
  (I-h)*C = 2*h - (B-1/16777216)*J ∧
  h*(B-1/16777216) = -1 - (2/16777216)*J - (1+1/16777216)*C*J

/-- Hermite moments at t = 1/256, with the Gaussian mass normalized to one.
The second-moment lower bound uses 1/(12t)>21. -/
def HermiteData (M2 M4 M6 M8 A B : ℝ) : Prop :=
  21 ≤ M2 ∧ 0 ≤ M4 ∧ M4 ≤ 1 ∧ 49/100 ≤ M6 ∧ M6 ≤ 1/2 ∧ M8 ≤ 3/4 ∧
  M6 - A*M4 + B*M2 = 0 ∧ M8 - A*M6 + B*M4 = 0

def cubic (B C d x : ℝ) : ℝ :=
  x^3 - (3*(2+C)/2)*x^2 + (3*(3+B))*x + d

def quintic (A B d x : ℝ) : ℝ :=
  x^5 + ((10-5*A)/3)*x^3 + (10-5*A+5*B)*x + d

def laguerreP (B C x : ℝ) : ℝ :=
  (x-1)^3 - (2+C)*(x-1)^2 + B*(x-1) + C

def hermiteP (A B x : ℝ) : ℝ :=
  x^5 - A*x^3 + B*x

private theorem lower_cubic {I J h B C : ℝ} (data : LaguerreData I J h B C) :
    -1/50 < C ∧ C < 1/50 ∧ -5/4 < B := by
  obtain ⟨hi, hjl, hju, hl, hu, e, e'⟩ := data
  let D := (I-h)*h - (1+1/16777216)*J^2
  have jj : J^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hju) (sub_nonneg.mpr hjl)]
  have hh : h^2 ≤ 1 := by nlinarith
  have hd : 420 < D := by
    unfold D
    nlinarith only [mul_nonneg (show 0 ≤ I-h-454 by linarith) (show 0 ≤ h by linarith), hl, jj]
  have id : C*D = 2*h^2 + J + (2/16777216)*J^2 := by
    unfold D
    linarith only [congrArg (fun t : ℝ => h*t) e, congrArg (fun t : ℝ => J*t) e']
  have hc : -1/50 < C := by
    by_contra! eq
    have aux := mul_le_mul_of_nonneg_right eq (show 0 ≤ D by linarith)
    nlinarith only [aux, hd, id, hjl, sq_nonneg h, sq_nonneg J]
  have hc' : C < 1/50 := by
    by_contra! eq
    have aux := mul_le_mul_of_nonneg_right eq (show 0 ≤ D by linarith)
    linarith only [aux, hd, id, hju, hh, jj]
  have hj : C*J ≤ 3/50 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hju),
      mul_nonneg (sub_nonneg.mpr hc'.le) (sub_nonneg.mpr hjl)]
  refine ⟨hc, hc', ?_⟩
  by_contra! eq
  linarith only [mul_le_mul_of_nonneg_left eq (show 0 ≤ h by linarith), e', hj, hju, hl]

private theorem lower_quintic {M2 M4 M6 M8 A B : ℝ}
    (data : HermiteData M2 M4 M6 M8 A B) : A < 7/4 ∧ 1 < 10-5*A+5*B := by
  obtain ⟨h2,h4,l4,h6,l6,h8,e,e'⟩ := data
  let D := M6*M2 - M4^2
  have p2 : 0 ≤ M2 := by linarith
  have dd : (3/4)*M2 < (7/4)*D := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_right h6 p2, mul_self_le_mul_self h4 l4, h2]
  have id : A*D = M8*M2-M6*M4 := by
    unfold D
    linarith only [congrArg (fun t : ℝ => M4*t) e, congrArg (fun t : ℝ => M2*t) e']
  have ha : A < 7/4 := by
    by_contra! eq
    have hd : 0 ≤ D := by linarith
    linarith only [mul_le_mul_of_nonneg_right eq hd, id, dd,
      mul_le_mul_of_nonneg_right h8 p2, mul_nonneg (show 0 ≤ M6 by linarith) h4]
  refine ⟨ha, ?_⟩
  by_contra! eq
  linarith only [mul_le_mul_of_nonneg_right eq p2, e, h2, h4, l6,
    mul_le_mul_of_nonneg_right ha.le (show 0 ≤ M2 - M4 by linarith)]

private theorem cubic_d (B C d x : ℝ) :
    HasDerivAt (cubic B C d) (3*(x^2-(2+C)*x+3+B)) x := by
  have hx := hasDerivAt_id' x
  unfold cubic
  convert ((((hx.pow 3).sub ((hx.pow 2).const_mul (3*(2+C)/2))).add
    (hx.const_mul (3*(3+B)))).add (hasDerivAt_const x d)) using 1
  ring

private theorem quintic_d (A B d x : ℝ) :
    HasDerivAt (quintic A B d) (5*x^4+(10-5*A)*x^2+(10-5*A+5*B)) x := by
  have hx := hasDerivAt_id' x
  unfold quintic
  convert ((((hx.pow 5).add ((hx.pow 3).const_mul ((10-5*A)/3))).add
    (hx.const_mul (10-5*A+5*B))).add (hasDerivAt_const x d)) using 1
  ring

theorem cubic_equation (B C d x : ℝ) :
    x * deriv (deriv (cubic B C d)) x + (1-x) * deriv (cubic B C d) x =
      -3 * laguerreP B C x := by
  have hx := hasDerivAt_id' x
  have hd : deriv (cubic B C d) = fun y => 3*(y^2-(2+C)*y+3+B) :=
    funext fun y => (cubic_d B C d y).deriv
  have hdd := ((((hx.pow 2).sub (hx.const_mul (2+C))).add
    (hasDerivAt_const x (3 : ℝ))).add (hasDerivAt_const x B)).const_mul 3
  change HasDerivAt (fun y : ℝ => 3*(y^2-(2+C)*y+3+B)) _ x at hdd
  rw [hd, hdd.deriv]
  unfold laguerreP
  ring

theorem quintic_equation (A B d x : ℝ) :
    deriv (deriv (quintic A B d)) x / 2 - x * deriv (quintic A B d) x =
      -5 * hermiteP A B x := by
  have hx := hasDerivAt_id' x
  have hd : deriv (quintic A B d) = fun y => 5*y^4+(10-5*A)*y^2+(10-5*A+5*B) :=
    funext fun y => (quintic_d A B d y).deriv
  have hdd := (((hx.pow 4).const_mul 5).add ((hx.pow 2).const_mul (10-5*A))).add
    (hasDerivAt_const x (10-5*A+5*B))
  change HasDerivAt (fun y : ℝ => 5*y^4+(10-5*A)*y^2+(10-5*A+5*B)) _ x at hdd
  rw [hd, hdd.deriv]
  unfold hermiteP
  ring

private theorem single {f : ℝ → ℝ} (h : ∀ x, 1 < deriv f x) : ∃! x, f x = 0 := by
  have hf : Differentiable ℝ f := fun x =>
    differentiableAt_of_deriv_ne_zero (ne_of_gt (lt_trans zero_lt_one (h x)))
  have hm : StrictMono f := strictMono_of_deriv_pos fun x => lt_trans zero_lt_one (h x)
  have hs : StrictMono (fun x => f x - x) := by
    apply strictMono_of_deriv_pos
    intro x
    have h' : HasDerivAt (fun t => f t - t) (deriv f x - 1) x :=
      (hf x).hasDerivAt.sub (hasDerivAt_id' x)
    rw [h'.deriv]
    exact sub_pos.mpr (h x)
  let r := |f 0| + 1
  have hr : 0 < r := by unfold r; linarith [abs_nonneg (f 0)]
  have hl : f (-r) ≤ 0 := by
    have a : f (-r) - -r < f 0 - 0 := hs (neg_lt_zero.mpr hr)
    unfold r at *
    linarith [le_abs_self (f 0)]
  have hu : 0 ≤ f r := by
    have a : f 0 - 0 < f r - r := hs hr
    unfold r at *
    linarith [neg_le_abs (f 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith) hf.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (-r)) (f r) from ⟨hl, hu⟩)
  exact ⟨x, hx, fun y hy => hm.injective (hy.trans hx.symm)⟩

/-- The Laguerre cubic and Hermite quintic both have precisely one real zero,
and neither has a real critical point. -/
theorem sharp_examples {I J h B C M2 M4 M6 M8 A E : ℝ}
    (hl : LaguerreData I J h B C) (hh : HermiteData M2 M4 M6 M8 A E) :
    (∀ d : ℝ, (∀ x, x * deriv (deriv (cubic B C d)) x +
      (1-x)*deriv (cubic B C d) x = -3*laguerreP B C x) ∧
      (∀ x, 1 < deriv (cubic B C d) x) ∧ (∃! x, cubic B C d x = 0)) ∧
    (∀ d : ℝ, (∀ x, deriv (deriv (quintic A E d)) x / 2 -
      x*deriv (quintic A E d) x = -5*hermiteP A E x) ∧
      (∀ x, 1 < deriv (quintic A E d) x) ∧ (∃! x, quintic A E d x = 0)) := by
  constructor
  · intro d
    obtain ⟨hc, hc', hb⟩ := lower_cubic hl
    have hd (x : ℝ) : 1 < deriv (cubic B C d) x := by
      rw [(cubic_d B C d x).deriv]
      nlinarith only [sq_nonneg (2*x-(2+C)), hb,
        mul_self_le_mul_self (show 0 ≤ 2+C by linarith) (show 2+C ≤ 101/50 by linarith)]
    exact ⟨cubic_equation B C d, hd, single hd⟩
  · intro d
    obtain ⟨ha, hb⟩ := lower_quintic hh
    have hd (x : ℝ) : 1 < deriv (quintic A E d) x := by
      rw [(quintic_d A E d x).deriv]
      nlinarith only [sq_nonneg (x^2), hb,
        mul_nonneg (show 0 ≤ 10-5*A by linarith) (sq_nonneg x)]
    exact ⟨quintic_equation A E d, hd, single hd⟩

#print axioms LaguerreData
#print axioms HermiteData
#print axioms cubic
#print axioms quintic
#print axioms laguerreP
#print axioms hermiteP
#print axioms cubic_equation
#print axioms quintic_equation
#print axioms sharp_examples
end SharpZeros
