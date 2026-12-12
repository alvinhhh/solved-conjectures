import TransportCost
import TransportCoupling
import TransportUpper
import Mathlib.Order.Bounds.Defs

/-! The exact maximum source degree, using uniform probability measures. -/
noncomputable section
namespace Transport
section
variable {A B : Type} [Fintype A] [Fintype B]

def Uniform (p : A → B → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧
  (∀ i, ∑ j, p i j = 1 / (Fintype.card A : ℝ)) ∧
  (∀ j, ∑ i, p i j = 1 / (Fintype.card B : ℝ))

def Minimizes (c p : A → B → ℝ) : Prop :=
  Uniform p ∧ ∀ q, Uniform q → value c p ≤ value c q

private def units (p : A → B → ℝ) : A → B → ℝ := fun i j => (Fintype.card B : ℝ) * p i j
private def normal (p : A → B → ℝ) : A → B → ℝ := fun i j => p i j / (Fintype.card B : ℝ)

omit [Fintype A] in
private lemma un (p : A → B → ℝ) (hb : (0 : ℝ) < Fintype.card B) :
    units (normal p) = p := by
  funext i j
  exact mul_div_cancel₀ _ hb.ne'

private lemma units_value (c p : A → B → ℝ) :
    value c (units p) = (Fintype.card B : ℝ) * value c p := by
  unfold value units
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype A] in
private lemma units_degree (p : A → B → ℝ) (hb : (0 : ℝ) < Fintype.card B) (i : A) :
    degree (units p) i = degree p i := by
  simp only [degree, units, mul_pos_iff_of_pos_left hb]

private lemma scale_up {p : A → B → ℝ} (hp : Uniform p) (hb : (0 : ℝ) < Fintype.card B) :
    Margins (units p) := by
  refine ⟨fun i j => mul_nonneg hb.le (hp.1 i j), ?_, ?_⟩
  · intro i
    unfold units
    rw [← Finset.mul_sum, hp.2.1, ← mul_div_assoc, mul_one]
  · intro j
    unfold units
    rw [← Finset.mul_sum, hp.2.2, mul_div_cancel₀ _ hb.ne']

private lemma divsum {ι : Type} [Fintype ι] (f : ι → ℝ) (v : ℝ) :
    (∑ i, f i / v) = (∑ i, f i) / v := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma scale_down {p : A → B → ℝ} (hp : Margins p) (hb : (0 : ℝ) < Fintype.card B) :
    Uniform (normal p) := by
  refine ⟨fun i j => div_nonneg (hp.1 i j) hb.le, ?_, ?_⟩
  · intro i
    unfold normal
    rw [divsum, hp.2.1, div_right_comm, div_self hb.ne']
  · intro j
    unfold normal
    rw [divsum, hp.2.2]

theorem rescale {p c : A → B → ℝ} (hb : (0 : ℝ) < Fintype.card B) :
    Minimizes c p ↔ Optimal c (units p) := by
  constructor
  · rintro ⟨hp,hm⟩
    refine ⟨scale_up hp hb, fun q hq => ?_⟩
    have h := mul_le_mul_of_nonneg_left (hm (normal q) (scale_down hq hb)) hb.le
    rw [← units_value, ← units_value, un _ hb] at h
    exact h
  · rintro ⟨hp,hm⟩
    have hup := scale_down hp hb
    have hpu : normal (units p) = p := by
      funext i j
      exact mul_div_cancel_left₀ _ hb.ne'
    rw [hpu] at hup
    refine ⟨hup, fun q hq => ?_⟩
    have h := hm (units q) (scale_up hq hb)
    rw [units_value, units_value] at h
    exact (mul_le_mul_iff_right₀ hb).mp h

end

def maximumDegree (m n : ℕ) : ℕ := if m = 1 then n else (n-1) / m + m - 1

/-- All choices of a real cross-cost matrix, an optimal coupling and a source. -/
def degrees (m n : ℕ) : Set ℕ :=
  {d | ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
      (c p : A → B → ℝ) (i : A), Fintype.card A = m ∧ Fintype.card B = n ∧
      Rectangles c ∧ Minimizes c p ∧ degree p i = d}

private theorem attain_of_free {A B : Type} [Fintype A] [Fintype B]
    {p : A → B → ℝ} (i : A) (hb : 0 < Fintype.card B) (hp : Margins p) (hf : Free p) :
    degree p i ∈ degrees (Fintype.card A) (Fintype.card B) := by
  have hbr : (0 : ℝ) < Fintype.card B := by exact_mod_cast hb
  refine ⟨A,B,inferInstance,inferInstance,exposingCost p,normal p,i,rfl,rfl,
    exposingCost_rectangles hf,?_,?_⟩
  · rw [rescale hbr, un _ hbr]
    exact exposingCost_optimal hp
  · rw [← units_degree _ hbr, un _ hbr]

theorem attained (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    maximumDegree m n ∈ degrees m n := by
  by_cases h : m = 1
  · subst m
    let p : Fin 1 → Fin n → ℝ := fun _ _ => 1
    have hp : Margins p := by simp [Margins,p]
    have hf : Free p := fun i u _ _ hne => False.elim (hne (Subsingleton.elim i u))
    have hx := attain_of_free 0 (by rw [Fintype.card_fin]; omega : 0 < Fintype.card (Fin n)) hp hf
    simpa [maximumDegree,degree,p] using hx
  · obtain ⟨A,B,tA,tB,p,i,hA,hB,hp,hf,hd⟩ := coupling m n (by omega) hmn
    have hx := attain_of_free i (by omega) hp hf
    rw [hd,hA,hB] at hx
    simpa [maximumDegree,h] using hx

theorem upper (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (d : ℕ) (hd : d ∈ degrees m n) :
    d ≤ maximumDegree m n := by
  obtain ⟨A,B,tA,tB,c,p,i,hA,hB,hr,ho,rfl⟩ := hd
  by_cases h : m = 1
  · have hc : degree p i ≤ Fintype.card B :=
      (Finset.card_filter_le _ _).trans (Finset.card_univ.le)
    simpa [maximumDegree,h,hB] using hc
  · have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast (show 0 < Fintype.card B by omega)
    have ho' := (rescale hb).mp ho
    have he := degree_bound (by omega) (by omega) ho'.1 (optimal_free hr ho') i
    rw [units_degree _ hb, hA, hB] at he
    simpa [maximumDegree,h] using he

/-- The maximum is over cost/optimizer pairs. The optimizer can be nonunique. -/
theorem exact_maximum (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    IsGreatest (degrees m n) (if m = 1 then n else (n-1)/m + m - 1) :=
  ⟨attained m n hm hmn, fun d hd => upper m n hm hmn d hd⟩

#print axioms rescale
#print axioms attained
#print axioms upper
#print axioms exact_maximum
end Transport
