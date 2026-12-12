import WalkBase
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
-- WalkGrowth

noncomputable section
open Filter Finset
open scoped Topology
namespace ElephantWalk

abbrev SeqR := ℕ → ℝ

def H (s : ℝ) (n : ℕ) : ℝ := (∏ k ∈ range n, (s + ↑(k+1))) / n.factorial
@[simp] theorem H_zero (s : ℝ) : H s 0 = 1 := by simp [H]
theorem H_pos {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 < H s n := by
  unfold H
  exact div_pos (prod_pos fun i _ => by positivity) (by positivity)
theorem H_succ (s : ℝ) (n : ℕ) :
    (n+1:ℝ)*H s (n+1) = (n+1+s)*H s n := by
  unfold H
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem H_unique {f : SeqR} {s : ℝ}
    (h : ∀ n : ℕ, (n+1:ℝ)*f (n+1) = (n+1+s)*f n) :
    f = fun n => f 0 * H s n := by
  funext n
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    rw [h, ih, mul_left_comm _ (f 0) (H s (n+1)), H_succ]
    ring

theorem H_const : H 0 = fun _ => 1 := by
  simpa using (H_unique (f := fun _ => 1) (s := 0) (by simp)).symm

theorem H_raise (s : ℝ) (n : ℕ) :
    (n+1+s)*H s n = (1+s)*H (s+1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    rw [mul_left_comm _ _ (H s _), H_succ, ih, mul_left_comm (n+1:ℝ) (1+s), H_succ, Nat.cast_succ]
    ring

theorem H_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => H s n / (n:ℝ)^s) atTop (𝓝 (1/Real.Gamma (1+s))) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [H_const]
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := s)).mul (Real.GammaSeq_tendsto_Gamma s))
    (mul_pos hs (Real.Gamma_pos_of_pos hs)).ne'
  rw [add_comm, Real.Gamma_add_one hs.ne']
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, H, Real.GammaSeq, prod_range_succ', Nat.cast_zero, add_zero]
  field_simp

def diag (f : ℕ → ℕ → ℝ) (n : ℕ) := ∑ ij ∈ antidiagonal n, f ij.1 ij.2

theorem diag_next (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (n+1:ℝ) * diag f (n+1) =
      diag (fun i j => (i+1:ℝ)*f (i+1) j + (j+1:ℝ)*f i (j+1)) n := by
  unfold diag
  rw [mul_sum, sum_congr (s₂ := antidiagonal (n+1)) (g := fun ij =>
    (ij.1:ℝ)*f ij.1 ij.2 + (ij.2:ℝ)*f ij.1 ij.2) rfl (by
      intro ij hij
      rw [← add_mul, ← Nat.cast_add, mem_antidiagonal.mp hij, Nat.cast_succ])]
  rw [sum_add_distrib, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ' (f := fun ij =>
    (ij.2:ℝ)*f ij.1 ij.2), sum_add_distrib]
  simp

def conv (f g : SeqR) : SeqR := diag fun i j => f i * g j

theorem conv_H (s t : ℝ) : conv (H s) (H t) = H (s+t+1) := by
  have h : ∀ n : ℕ, (n+1:ℝ) * conv (H s) (H t) (n+1) =
      (n+1+(s+t+1))*conv (H s) (H t) n := by
    intro n
    unfold conv
    rw [diag_next]
    unfold diag
    rw [mul_sum]
    refine sum_congr rfl fun ij hij => ?_
    have e : (ij.1:ℝ) + ij.2 = n := by exact_mod_cast mem_antidiagonal.mp hij
    dsimp only
    rw [← mul_assoc, H_succ, mul_left_comm _ (H s ij.1), H_succ, ← e]
    ring
  simpa [conv, diag] using H_unique h

/-- A finite linear combination of rising factorials with smaller exponents. -/
inductive Below (t : ℝ) : SeqR → Prop
  | zero : Below t (fun _ => 0)
  | basis {s : ℝ} (hs : 0 ≤ s) (hlt : s < t) : Below t (H s)
  | add {f g : SeqR} : Below t f → Below t g → Below t (fun n => f n + g n)
  | mul (c : ℝ) {f : SeqR} : Below t f → Below t (fun n => c * f n)

variable {s t : ℝ} {f g : SeqR}
theorem Below.mono (hf : Below s f) (hst : s ≤ t) : Below t f := by
  induction hf with
  | zero => exact .zero
  | basis hs h => exact .basis hs (h.trans_le hst)
  | add _ _ ih ik => exact ih.add ik
  | mul c _ ih => exact ih.mul c

theorem Below.raise (hf : Below s f) : Below (s+1) (fun n => (n+1:ℝ)*f n) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | @basis u hu h =>
    have e : (fun n : ℕ => (n+1:ℝ)*H u n) = fun n =>
        (1+u)*H (u+1) n + (-u)*H u n := by
      funext n; rw [← H_raise]; ring
    rw [e]
    exact .add (.mul _ (.basis (by linarith) (by linarith))) (.mul _ (.basis hu (by linarith)))
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | mul c _ ih => simpa only [mul_left_comm c] using ih.mul c

theorem Below.sum {ι : Type*} (S : Finset ι) {F : ι → SeqR} (h : ∀ i ∈ S, Below t (F i)) :
    Below t (fun n => ∑ i ∈ S, F i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

def diff (t : ℝ) (f : SeqR) (n : ℕ) := (n+1:ℝ)*f (n+1) - (n+1+t)*f n
theorem Below.solve (hf : Below t f) : ∃ g, Below t g ∧ diff t g = f := by
  induction hf with
  | zero => exact ⟨_, .zero, by simp [diff, funext_iff]⟩
  | @basis u hu h =>
    refine ⟨_, .mul (u-t)⁻¹ (.basis hu h), ?_⟩
    funext n
    unfold diff
    rw [mul_left_comm _ _ (H u (n+1)), H_succ]
    field_simp [sub_ne_zero.mpr h.ne]
    ring
  | add _ _ ih ik =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨y,hy,rfl⟩ := ik
    exact ⟨_, hx.add hy, by funext n; unfold diff; ring⟩
  | mul c _ ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    exact ⟨_, hx.mul c, by funext n; unfold diff; ring⟩

def Leading (t c : ℝ) (f : SeqR) := ∃ g, Below t g ∧ ∀ n, f n = c * H t n + g n

theorem leading_of_diff (hf : Below t (diff t f)) : ∃ c, Leading t c f := by
  obtain ⟨x,hx,he⟩ := hf.solve
  have h := H_unique (f := fun n => f n - x n) (s := t) (by
    intro n; have e := congrFun he n; unfold diff at e; linarith)
  exact ⟨_, x,hx, fun n => sub_eq_iff_eq_add.mp (congrFun h n)⟩

theorem Below.limit (hf : Below t f) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)^t) atTop (𝓝 0) := by
  induction hf with
  | zero => simp
  | @basis u hu h =>
    have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
    have ht := (H_limit hu).mul h0
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, neg_sub, Real.rpow_sub hn']
    field_simp
  | add _ _ ih ik => simpa only [add_div, add_zero] using ih.add ik
  | mul c _ ih => simpa only [mul_div_assoc, mul_zero] using ih.const_mul c

theorem Leading.limit {c : ℝ} (hf : Leading t c f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => f n / (n:ℝ)^t) atTop (𝓝 (c/Real.Gamma (1+t))) := by
  obtain ⟨g,hg,h⟩ := hf
  simpa only [h, add_div, mul_div_assoc, mul_one_div, add_zero] using
    ((H_limit ht).const_mul c).add hg.limit
end ElephantWalk
end
-- WalkTransition
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal
namespace ElephantWalk

abbrev Test := ℝ → ℝ
def K (q : Param) (b : ℝ) (f : Test) (x : ℝ) :=
  ((b+q.a*x)*f (x+1) + (b-q.a*x)*f (x-1))/2

theorem draw_avg (q : Param) (n : ℕ) (ω : Path) (f : Test) :
    (n+1:ℝ)*(∫ z, f (pos n ω + sign z.2 * step ω z.1.val) ∂drawLaw q n) =
      K q (n+1) f (pos n ω) := by
  rw [drawLaw, integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite, mul_sum]
  have aux (i : Fin (n+1)) : (parentLaw n).real {i} = (n+1:ℝ)⁻¹ := by
    simp [measureReal_def, parentLaw, Measure.uniformOfFinset_apply_singleton, ENNReal.toReal_add]
  simp only [aux, smul_eq_mul, integral_bernoulliMeasure]
  have e (i : Fin (n+1)) :
      (n+1:ℝ)*((n+1:ℝ)⁻¹*((q.p : ℝ)*f (pos n ω + sign true * step ω i.val) +
        (1-(q.p:ℝ))*f (pos n ω + sign false * step ω i.val))) =
      K q 1 (fun y => f (pos n ω + (y - step ω i.val))) (step ω i.val) := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rcases step_pm ω i.val with h | h <;> simp [h,sign,Param.p,K,sub_eq_add_neg] <;>
      ring_nf
  simp_rw [e]
  have e' (u : ℝ) : K q 1 (fun y => f (pos n ω + (y-u))) u =
      ((1+q.a*u)*f (pos n ω+1)+(1-q.a*u)*f (pos n ω-1))/2 := by
    rw [K, show u+1-u=1 by ring, show u-1-u= -1 by ring, sub_eq_add_neg (pos n ω) 1]
  simp_rw [e']
  rw [← sum_div, sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, Fin.sum_univ_eq_sum_range]
  simp [K, pos]

def filt : Filtration ℕ (inferInstance : MeasurableSpace Path) where
  seq n := MeasurableSpace.comap (hist n) inferInstance
  le' n := measurable_iff_comap_le.mp (hist_meas n)
  mono' := by
    intro i j hij
    let trunc : Hist j → Hist i := fun x k =>
      x ⟨k.val,mem_range.mpr ((mem_range.mp k.property).trans_le hij)⟩
    exact measurable_iff_comap_le.mp ((measurable_of_countable trunc).comp
      (measurable_iff_comap_le.mpr (le_refl (MeasurableSpace.comap (hist j) inferInstance))))

theorem conditional_step (q : Param) (n : ℕ) (s : Set Path) (hs : MeasurableSet[filt n] s)
    (f : Test) :
    (n+1:ℝ)*(∫ ω in s, f (pos (n+1) ω) ∂law q) =
      ∫ ω in s, K q (n+1) f (pos n ω) ∂law q := by
  have ms := filt.le n s hs
  rw [← integral_indicator ms, ← integral_indicator ms, ← integral_const_mul]
  obtain ⟨t,_,rfl⟩ := hs
  classical
  let F : Hist n → Draw n → ℝ := fun h z =>
    if h ∈ t then (n+1:ℝ)*f (pos n (past n h) + sign z.2 * step (past n h) z.1.val) else 0
  refine Eq.trans ?_ ((fresh_integral q n F).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [F, Set.indicator, Set.mem_preimage, pos_succ, pos_past,
      step_past ω n _ (Nat.le_of_lt_succ (ω n).1.isLt)]
    split <;> simp
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : hist n ω ∈ t
    · simpa only [F, h, ite_true, Set.indicator, Set.mem_preimage, integral_const_mul,
        pos_past] using draw_avg q n (past n (hist n ω)) f
    · simp [F,h,Set.indicator]

def E (q : Param) (n : ℕ) (f : Test) := ∫ ω, f (pos n ω) ∂law q

theorem E_zero (q : Param) (f : Test) : E q 0 f = f 1 := by simp [E,pos,step]

theorem E_step (q : Param) (n : ℕ) (f : Test) :
    (n+1:ℝ)*E q (n+1) f = E q n (K q (n+1) f) := by
  simpa [E] using conditional_step q n Set.univ MeasurableSet.univ f

theorem E_add (q : Param) (n : ℕ) (f g : Test) :
    E q n (fun x => f x+g x) = E q n f + E q n g := integral_add (int_pos q n f) (int_pos q n g)
theorem E_mul (q : Param) (n : ℕ) (c : ℝ) (f : Test) :
    E q n (fun x => c*f x) = c*E q n f := integral_const_mul _ _
theorem E_sum {ι : Type*} (q : Param) (n : ℕ) (S : Finset ι) (f : ι → Test) :
    E q n (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, E q n (f i) :=
  integral_finsetSum _ (fun i _ => int_pos q n (f i))

def M (q : Param) (n : ℕ) (ω : Path) := pos n ω / H q.a n

theorem mart (q : Param) : Martingale (M q) filt (law q) := by
  have ha : 0 ≤ q.a := by linarith [q.lower]
  apply martingale_of_setIntegral_eq_succ
  · intro n
    have h : Measurable[filt n] (hist n) := measurable_iff_comap_le.mpr le_rfl
    have e : M q n = (fun x => pos n (past n x) / H q.a n) ∘ hist n := by
      ext ω; simp [M,pos_past]
    rw [e]
    exact ((measurable_of_countable _).comp h).stronglyMeasurable
  · intro n
    exact int_pos q n (fun x => x / H q.a n)
  · intro n s hs
    have e := conditional_step q n s hs id
    have hK : K q (n+1) id = fun x => (n+1+q.a)*x := by ext x; simp [K]; ring
    rw [hK, integral_const_mul] at e
    simp only [id_eq] at e
    unfold M
    rw [integral_div, integral_div, div_eq_div_iff (H_pos ha _).ne' (H_pos ha _).ne']
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    rw [mul_left_comm, H_succ, ← mul_assoc (n+1:ℝ) _ (H q.a n), e]
    ring
end ElephantWalk
end
-- WalkCoeff
noncomputable section
open Filter Finset
open scoped Topology
namespace ElephantWalk
variable {s t c d : ℝ} {f g : SeqR}

theorem conv_comm (f g : SeqR) : conv f g = conv g f := by
  funext n
  unfold conv diag
  rw [← Nat.sum_antidiagonal_swap (f := fun ij => f ij.1 * g ij.2)]
  simp [mul_comm]

theorem conv_mul (c : ℝ) (f g : SeqR) :
    conv (fun n => c*f n) g = fun n => c*conv f g n := by
  funext n
  simp only [conv,diag,mul_sum,mul_assoc]

theorem conv_add (f g k : SeqR) :
    conv (fun n => f n+g n) k = fun n => conv f k n + conv g k n := by
  funext n
  simp only [conv,diag,add_mul,sum_add_distrib]

theorem Below.conv_H_right (hf : Below s f) (ht : 0 ≤ t) :
    Below (s+t+1) (conv f (H t)) := by
  induction hf with
  | zero => convert Below.zero (t := s+t+1) using 1; funext n; simp [conv,diag]
  | basis hu h => rw [conv_H]; exact .basis (by linarith) (by linarith)
  | add _ _ ih ik => rw [conv_add]; exact ih.add ik
  | mul c _ ih => rw [conv_mul]; exact ih.mul c

theorem Below.conv_below (hf : Below s f) (hg : Below t g) :
    Below (s+t+1) (conv f g) := by
  induction hf with
  | zero => convert Below.zero (t := s+t+1) using 1; funext n; simp [conv,diag]
  | basis hu h =>
    rw [conv_comm]
    exact (hg.conv_H_right hu).mono (by linarith)
  | add _ _ ih ik => rw [conv_add]; exact ih.add ik
  | mul c _ ih => rw [conv_mul]; exact ih.mul c

theorem Leading.conv_lead (hf : Leading s c f) (hg : Leading t d g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Leading (s+t+1) (c*d) (conv f g) := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  rw [funext hf, funext hg, conv_add, conv_mul,
    conv_comm (H s), conv_add, conv_mul, conv_comm (H t), conv_H,
    conv_comm u, conv_add, conv_mul, conv_comm (H t) u]
  have hv' : Below (s+t+1) (conv v (H s)) := by rw [add_comm s t]; exact hv.conv_H_right hs
  have huv : Below (s+t+1) (conv v u) := by rw [add_comm s t]; exact hv.conv_below hu
  refine ⟨_, (hv'.mul c).add (((hu.conv_H_right ht).mul d).add huv), fun n => ?_⟩
  ring

theorem Leading.next (hf : Leading t c f) (hd : Below t (diff t f)) :
    Leading (t+1) ((1+t)*c) (fun n => (n+1:ℝ)*f (n+1)) := by
  obtain ⟨u,hu,hf⟩ := hf
  refine ⟨_, (hu.raise.add ((hu.mono (show t ≤ t+1 by linarith)).mul t)).add
    (hd.mono (by linarith)), fun n => ?_⟩
  rw [diff, hf n, mul_right_comm (1+t), ← H_raise]
  ring

theorem Leading.mul (k : ℝ) (hf : Leading t c f) : Leading t (k*c) (fun n => k*f n) := by
  obtain ⟨u,hu,hf⟩ := hf
  exact ⟨_, hu.mul k, fun n => by dsimp only; rw [hf n]; ring⟩

theorem Leading.sum {ι : Type*} (S : Finset ι) {F : ι → SeqR} {C : ι → ℝ}
    (h : ∀ i ∈ S, Leading t (C i) (F i)) :
    Leading t (∑ i ∈ S, C i) (fun n => ∑ i ∈ S, F i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_, .zero, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu,he⟩ := h i (by simp)
    obtain ⟨v,hv,hv'⟩ := ih fun j hj => h j (by simp [hj])
    refine ⟨_, hu.add hv, fun n => ?_⟩
    dsimp only at hv' ⊢
    rw [sum_insert hi, sum_insert hi, he n, hv' n]
    ring

theorem Leading.unique (hf : Leading t c f) (hg : Leading t d f) (ht : 0 ≤ t) : c = d :=
  (div_left_inj' (Real.Gamma_pos_of_pos (show 0 < 1+t by linarith)).ne').mp
    (tendsto_nhds_unique (hf.limit ht) (hg.limit ht))

end ElephantWalk
end
-- WalkPowers
noncomputable section
open Filter Finset
open scoped Topology
namespace ElephantWalk

def raw (q : Param) (j n : ℕ) := E q n (fun x => x^j)

theorem a_pos (q : Param) : 0 < q.a := by linarith [q.lower]

@[simp] theorem raw_zero (q : Param) : raw q 0 = fun _ => 1 := by ext; simp [raw,E]
theorem raw_one (q : Param) : raw q 1 = H q.a := by
  have h := H_unique (f := raw q 1) (s := q.a) (by
    intro n
    unfold raw
    rw [E_step, ← E_mul]
    congr 1; ext; simp [K]; ring)
  simpa [raw,E_zero] using h

def term (q : Param) (j i : ℕ) (b x : ℝ) :=
  (((b+q.a*x)*(1:ℝ)^i + (b-q.a*x)*(-1:ℝ)^i)*x^(j-i)*j.choose i)/2

theorem K_power (q : Param) (j : ℕ) (b x : ℝ) :
    K q b (fun y => y^(j+1)) x =
      (b+q.a*↑(j+1))*x^(j+1) + ∑ i ∈ range j, term q (j+1) (i+2) b x := by
  have h : K q b (fun y => y^(j+1)) x =
      ∑ i ∈ range (j+1+1), term q (j+1) i b x := by
    rw [K, add_comm x 1, sub_eq_add_neg x 1, add_comm x (-1), add_pow, add_pow,
      mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold term
    ring
  rw [h, sum_range_succ', sum_range_succ']
  simp only [term, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

theorem raw_diff (q : Param) (j : ℕ) :
    diff (q.a*↑(j+1)) (raw q (j+1)) = fun n =>
      ∑ i ∈ range j, E q n (term q (j+1) (i+2) (n+1)) := by
  funext n
  unfold diff raw
  rw [E_step, show K q (n+1) (fun x => x^(j+1)) =
    (fun x => ((n:ℝ)+1+q.a*↑(j+1))*x^(j+1) +
      ∑ i ∈ range j, term q (j+1) (i+2) (n+1) x) from funext (K_power q j (n+1)),
    E_add, E_mul, E_sum q n _ (fun i => term q (j+1) (i+2) (n+1))]
  ring

theorem leading_below {s t c : ℝ} {f : SeqR} (hf : Leading s c f)
    (hs : 0 ≤ s) (h : s < t) : Below t f := by
  obtain ⟨g,hg,e⟩ := hf
  rw [funext e]
  exact .add (.mul c (.basis hs h)) (hg.mono h.le)

theorem raw_properties (q : Param) (j : ℕ) :
    Below (q.a*j) (diff (q.a*j) (raw q j)) ∧ ∃ c, Leading (q.a*j) c (raw q j) := by
  suffices h : Below (q.a*j) (diff (q.a*j) (raw q j)) from ⟨h,leading_of_diff h⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have ha := a_pos q
    have smaller (k : ℕ) (hk : k < j) (u : ℝ) (hu : q.a*k < u) :
        Below u (raw q k) := by
      obtain ⟨_,h⟩ := leading_of_diff (ih k hk)
      exact leading_below h (by positivity) hu
    cases j with
    | zero =>
      convert Below.zero (t := q.a*↑(0:ℕ)) using 1
      funext n
      simp [raw_zero,diff]
    | succ j =>
      rw [raw_diff]
      refine Below.sum (range j) (F := fun i n => E q n (term q (j+1) (i+2) (n+1))) ?_
      intro i hi
      have hij := mem_range.mp hi
      let k := j+1-(i+2)
      have hk : k+2 ≤ j+1 := by unfold k; omega
      have hkr : (k:ℝ) + 2 ≤ ↑(j+1) := by exact_mod_cast hk
      have h1 := smaller k (by omega) (q.a*↑(j+1)-1) (by nlinarith [q.lower])
      have h2 := smaller (k+1) (by omega) (q.a*↑(j+1)) (by push_cast at *; nlinarith)
      let c := ((1+(-1:ℝ)^(i+2))*(j+1).choose (i+2))/2
      let d := (q.a*(1-(-1:ℝ)^(i+2))*(j+1).choose (i+2))/2
      have e (n : ℕ) : E q n (term q (j+1) (i+2) (n+1)) =
          c*((n+1:ℝ)*raw q k n) + d*raw q (k+1) n := by
        unfold raw
        rw [← E_mul, ← E_mul, ← E_mul, ← E_add]
        congr 1
        ext x
        unfold term c d k
        rw [one_pow,pow_succ x]
        ring
      simp_rw [e]
      have h := h1.raise
      rw [sub_add_cancel] at h
      exact .add (.mul _ h) (.mul _ h2)

def coeff (q : Param) (j : ℕ) := (raw_properties q j).2.choose
theorem raw_leading (q : Param) (j : ℕ) : Leading (q.a*j) (coeff q j) (raw q j) :=
  (raw_properties q j).2.choose_spec

theorem coeff_zero (q : Param) : coeff q 0 = 1 := by
  refine (raw_leading q 0).unique ⟨_,.zero,?_⟩ (by simp)
  simp [H_const]

theorem coeff_one (q : Param) : coeff q 1 = 1 := by
  refine (raw_leading q 1).unique ⟨_,.zero,?_⟩ (by simpa using (a_pos q).le)
  simp [raw_one]

end ElephantWalk
end
-- WalkSplit
noncomputable section
open Filter Finset
open scoped Topology
namespace ElephantWalk

def pair (q : Param) (b : ℝ) (i j : ℕ) (f : Test) :=
  E q i fun x => E q j fun y => f (x+b*y)

theorem E_K (q : Param) (i : ℕ) (t x : ℝ) (g : ℝ → Test) :
    K q t (fun z => E q i (g z)) x = E q i (fun y => K q t (fun z => g z y) x) := by
  simp only [K,div_eq_inv_mul,E_mul,E_add]

theorem K_pair (q : Param) (b : ℝ) (hb : b = 1 ∨ b = -1) (t u x y : ℝ) (f : Test) :
    K q t (fun z => f (z+b*y)) x + K q u (fun z => f (x+b*z)) y =
      K q (t+u) f (x+b*y) := by
  rcases hb with rfl | rfl <;> simp only [K] <;> ring_nf

theorem pair_step (q : Param) (b : ℝ) (hb : b = 1 ∨ b = -1) (i j : ℕ) (f : Test) :
    (i+1:ℝ)*pair q b (i+1) j f + (j+1:ℝ)*pair q b i (j+1) f =
    pair q b i j (K q (i+1+(j+1)) f) := by
  unfold pair
  rw [E_step, ← E_mul, ← E_add]
  congr 1
  ext x
  rw [E_step, E_K q j _ x (fun z y => f (z+b*y)), ← E_add]
  exact congrArg (E q j) (funext fun y => K_pair q b hb _ _ x y f)

def split (q : Param) (i j : ℕ) (f : Test) :=
  (q.p:ℝ)*pair q 1 i j f + (1-(q.p:ℝ))*pair q (-1) i j f

theorem split_step (q : Param) (i j : ℕ) (f : Test) :
    (i+1:ℝ)*split q (i+1) j f + (j+1:ℝ)*split q i (j+1) f =
    split q i j (K q (i+1+(j+1)) f) := by
  unfold split
  rw [← pair_step q 1 (.inl rfl), ← pair_step q (-1) (.inr rfl)]
  ring

/-- Exact first split, proved by the finite transition kernel. -/
theorem finite_split (q : Param) (n : ℕ) (f : Test) :
    (n+1:ℝ)*E q (n+1) f = diag (fun i j => split q i j f) n := by
  induction n generalizing f with
  | zero =>
    rw [E_step, E_zero]
    simp [diag,split,pair,E_zero,Param.p,K,sub_eq_add_neg]
    ring
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
    rw [E_step, ih, diag_next]
    refine sum_congr rfl fun ij hij => ?_
    have e : (ij.1:ℝ)+ij.2 = n := by exact_mod_cast mem_antidiagonal.mp hij
    dsimp only
    rw [split_step, show (ij.1:ℝ)+1+(ij.2+1) = ↑(n+1)+1 by push_cast; linarith]

def parity (q : Param) (k : ℕ) := if Even k then (1:ℝ) else q.a

theorem parity_mean (q : Param) (k : ℕ) :
    (q.p:ℝ)*1^k + (1-(q.p:ℝ))*(-1)^k = parity q k := by
  unfold parity
  split
  next h => rw [h.neg_one_pow,one_pow]; ring
  next h => rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,one_pow]; simp [Param.p]; ring

theorem pair_power (q : Param) (b : ℝ) (i j k : ℕ) :
    pair q b i j (fun x => x^k) = ∑ l ∈ range (k+1),
      b^l * ↑(k.choose l) * (raw q (k-l) i * raw q l j) := by
  unfold pair
  simp_rw [add_comm _ (b*_ ), add_pow, mul_pow]
  rw [show (fun x => E q j fun y => ∑ l ∈ range (k+1),
      b^l*y^l*x^(k-l)*↑(k.choose l)) =
    fun x => ∑ l ∈ range (k+1), (b^l*↑(k.choose l)*raw q l j)*x^(k-l) from by
      ext x
      rw [E_sum q j _ (fun l y => b^l*y^l*x^(k-l)*↑(k.choose l))]
      refine sum_congr rfl fun l _ => ?_
      rw [show (fun y : ℝ => b^l*y^l*x^(k-l)*↑(k.choose l)) =
        (fun y => (b^l*↑(k.choose l)*x^(k-l))*y^l) by ext; ring, E_mul]
      unfold raw; ring]
  rw [E_sum q i _ (fun l x => (b^l*↑(k.choose l)*raw q l j)*x^(k-l))]
  refine sum_congr rfl fun l _ => ?_
  rw [E_mul]; unfold raw; ring

theorem raw_split (q : Param) (k : ℕ) :
    (fun n : ℕ => (n+1:ℝ)*raw q k (n+1)) =
    fun n => ∑ l ∈ range (k+1),
      (parity q l * ↑(k.choose l)) * conv (raw q (k-l)) (raw q l) n := by
  funext n
  change (n+1:ℝ)*E q (n+1) (fun x => x^k) = _
  rw [finite_split]
  simp only [conv,diag,split]
  simp only [pair_power,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun ij _ => ?_
  rw [← parity_mean]
  ring

theorem coeff_rec (q : Param) (k : ℕ) :
    (1+q.a*k)*coeff q k =
    ∑ l ∈ range (k+1), (parity q l*↑(k.choose l))*(coeff q (k-l)*coeff q l) := by
  have h := (raw_leading q k).next (raw_properties q k).1
  rw [raw_split] at h
  have ha := a_pos q
  refine h.unique (Leading.sum _ (F := fun l n => (parity q l * ↑(k.choose l)) *
    conv (raw q (k-l)) (raw q l) n) ?_) (by positivity)
  intro l hl
  have he : q.a*↑(k-l) + q.a*l + 1 = q.a*k + 1 := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hl))]; ring
  rw [← he]
  exact ((raw_leading q (k-l)).conv_lead (raw_leading q l)
    (by positivity) (by positivity)).mul _

def m (q : Param) (j : ℕ) := coeff q j / j.factorial
@[simp] theorem m_zero (q : Param) : m q 0 = 1 := by simp [m,coeff_zero]
@[simp] theorem m_one (q : Param) : m q 1 = 1 := by simp [m,coeff_one]

theorem recurrence (q : Param) (k : ℕ) :
    (1+q.a*k)*m q k = ∑ l ∈ range (k+1),
      (if Even l then 1 else q.a)*m q l*m q (k-l) := by
  unfold m
  rw [← mul_div_assoc,coeff_rec,sum_div]
  refine sum_congr rfl fun l hl => ?_
  have hk := Nat.le_of_lt_succ (mem_range.mp hl)
  have hc : (k.choose l : ℝ)*l.factorial*(k-l).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold parity
  field_simp
  linear_combination (if Even l then 1 else q.a) * coeff q (k-l) * coeff q l * hc

end ElephantWalk
end
