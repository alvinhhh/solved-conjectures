import QueueBellman

/-! Four scalar inequalities for each pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace QueuePriority

def slack (m a w n b v : ℝ) : ℝ := w*a*(m+b) - v*b*(n+a)

/-- Four polynomial tests. The first two compare the two-job state and
the reward rates. All arguments list the higher-priority job first. -/
def passes (m a w n b v : ℝ) : Prop :=
  0 ≤ slack m a w n b v ∧
  n*v ≤ m*w ∧
  0 ≤ slack m a w n b v + w*(m*b-n*a) ∧
  0 ≤ n * slack m a w n b v + w *
    (if n ≤ m then a*(m-n)*(b-n) else b*(n-m)*(m-a))

private theorem line {A B x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t)
    (h0 : 0 ≤ A) (h1 : 0 ≤ A + B*t) : 0 ≤ A + B*x := by
  rcases le_total 0 B with h|h
  · exact add_nonneg h0 (mul_nonneg h hx)
  · exact h1.trans (add_le_add_right (mul_le_mul_of_nonpos_left ht h) _)

theorem vertex_bound {m a w n b v u y : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hp : passes m a w n b v)
    (hu : 0 ≤ u) (hw : u ≤ w) (hy : 0 ≤ y)
    (lo : min 0 ((m-n)*w) ≤ n*(y-u))
    (hi : n*(y-u) ≤ max 0 ((m-n)*w)) :
    0 ≤ slack m a w n b v + b*(m-a)*u - a*(n-b)*y := by
  obtain ⟨h0,h1,h2,h3⟩ := hp
  have h4 : 0 ≤ n * (slack m a w n b v + w * (m*b-n*a)) + a*(b-n)*((m-n)*w) := by
    unfold slack
    have h := mul_nonneg (mul_pos hb (add_pos hn ha)).le (sub_nonneg.mpr h1)
    linarith only [h]
  apply nonneg_of_mul_nonneg_right _ hn
  have h5 : 0 ≤ w := hu.trans hw
  by_cases h : n ≤ m
  · rw [ite_eq_left h] at h3
    have ht := mul_nonneg (sub_nonneg.mpr h) h5
    rw [min_eq_left ht] at lo
    rw [max_eq_right ht] at hi
    rcases le_total 0 (m*b-n*a) with hc|hc
    · have hl := line (B := a*(b-n)) lo hi (mul_nonneg hn.le h0) (by linarith only [h3])
      linarith only [hl, mul_nonneg hn.le (mul_nonneg hc hu)]
    · have hl := line (B := a*(b-n)) lo hi (mul_nonneg hn.le h2) h4
      linarith only [hl, mul_nonneg hn.le (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hw))]
  · rw [ite_eq_right h] at h3
    have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) h5
    rw [min_eq_right ht] at lo
    rw [max_eq_left ht] at hi
    have hz : 0 ≤ n*(u-y) := by linarith only [hi]
    have hz' : n*(u-y) ≤ (n-m)*w := by linarith only [lo]
    rcases le_total 0 (m*b-n*a) with hc|hc
    · have hl := line (B := b*(m-a)) hz hz' (mul_nonneg hn.le h0) (by linarith only [h3])
      linarith only [hl, mul_nonneg hn.le (mul_nonneg hc hy)]
    · have hl := line (B := a*(n-b)) hz hz' (mul_nonneg hn.le h2) (by linarith only [h4])
      linarith only [hl, mul_nonneg hn.le (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hw))]

variable {ι : Type*} [LinearOrder ι] {d : Data ι} (B : Bellman d)

/-- Difference of losses at the two service rates, scaled by the second. -/
def offset (i j : ι) (s : Finset ι) : ℝ :=
  d.speed j * (loss B j s - loss B i s)

theorem offset_race {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) :
    d.speed j * offset B i j s + G d (offset B i j) s =
      d.speed j * ((d.speed i - d.speed j) * loss B i s) := by
  unfold offset
  rw [g_mul, g_sub]
  linarith only [congrArg (fun x => d.speed j * x) (loss_race B hi),
    congrArg (fun x => d.speed j * x) (loss_race B hj)]

theorem offset_bounds {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s)
    (hw : ∀ t ⊆ s, loss B i t ≤ d.reward i) :
    min 0 ((d.speed i - d.speed j)*d.reward i) ≤ offset B i j s ∧
    offset B i j s ≤ max 0 ((d.speed i - d.speed j)*d.reward i) := by
  let c := d.speed i - d.speed j
  have hb : ∀ t ⊆ s, min 0 (c*d.reward i) ≤ c*loss B i t ∧
      c*loss B i t ≤ max 0 (c*d.reward i) := by
    intro t ht
    have hu := loss_nonneg B (i := i) (s := t) (fun e => hi (ht e))
    rcases le_total 0 c with h|h
    · exact ⟨(min_le_left _ _).trans (mul_nonneg h hu),
        (mul_le_mul_of_nonneg_left (hw t ht) h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hw t ht) h),
        (mul_nonpos_of_nonpos_of_nonneg h hu).trans (le_max_left _ _)⟩
  have eq : ∀ t ⊆ s, d.speed j * offset B i j t + G d (offset B i j) t =
      d.speed j * (c * loss B i t) :=
    fun _ ht => offset_race B (fun e => hi (ht e)) (fun e => hj (ht e))
  constructor
  · apply sub_nonneg.mp
    apply minimum (d := d) (d.speed_pos j) (fun t => offset B i j t - min 0 (c*d.reward i))
    intro t ht
    rw [g_sub, g_const]
    linarith only [eq t ht, mul_le_mul_of_nonneg_left (hb t ht).1 (d.speed_pos j).le]
  · apply sub_nonneg.mp
    apply minimum (d := d) (d.speed_pos j) (fun t => max 0 (c*d.reward i) - offset B i j t)
    intro t ht
    rw [g_sub, g_const]
    linarith only [eq t ht, mul_le_mul_of_nonneg_left (hb t ht).2 (d.speed_pos j).le]

#print axioms vertex_bound
#print axioms offset_race
#print axioms offset_bounds
end QueuePriority

#print axioms QueuePriority.slack
#print axioms QueuePriority.passes
#print axioms QueuePriority.offset
