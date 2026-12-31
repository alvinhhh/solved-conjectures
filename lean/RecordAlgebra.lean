import RecordTransfer

/-! Degree-zero series are represented by sequences. The left argument
of conv is shifted one degree, so conv f g represents x · f · g. -/
noncomputable section
open Finset
namespace ForestPeak

theorem conv_add (f g b : Seq) (j : ℕ) :
    conv (fun i => f i + g i) b j = conv f b j + conv g b j := by
  simp only [conv, add_mul, sum_add_distrib]

theorem conv_scale (p : ℝ) (f b : Seq) (j : ℕ) :
    conv (fun i => p * f i) b j = p * conv f b j := by
  simp only [conv, mul_sum, mul_assoc]

theorem conv_succ (f b : Seq) (j : ℕ) :
    conv f b (j+1) = f 0 * b j + conv (fun i => f (i+1)) b j := by
  rw [conv, sum_range_succ', add_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show j-(i+1) = j-1-i by omega]

theorem conv_assoc (f g b : Seq) (j : ℕ) :
    conv f (conv g b) j = conv (conv f g) b j := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have e : (fun i => conv f g (i+1)) =
        (fun i => f 0 * g i + conv (fun l => f (l+1)) g i) := funext (conv_succ f g)
    rw [conv_succ f, conv_succ (conv f g), conv_zero, zero_mul, zero_add,
      e, conv_add, conv_scale, ih]

theorem conv_exchange (f g b : Seq) (j : ℕ) :
    conv f (conv g b) j = conv g (conv f b) j := by
  rw [conv_assoc, conv_assoc, show conv f g = conv g f from funext (conv_swap f g)]

def step (p : ℝ) (b : Seq) : Seq := fun i => b i - p * conv d b i

theorem conv_step (p : ℝ) (f b : Seq) (j : ℕ) :
    conv f (step p b) j = conv f b j - p * conv d (conv f b) j := by
  unfold step
  rw [conv_swap, conv_sub, conv_scale, conv_swap b f,
    conv_swap (conv d b) f, conv_exchange f d]

theorem conv_step_left (p : ℝ) (f b : Seq) (j : ℕ) :
    conv (step p f) b j = conv f b j - p * conv d (conv f b) j := by
  unfold step
  rw [conv_sub, conv_scale, ← conv_assoc]

theorem euler_conv (b : Seq) (j : ℕ) :
    (j : ℝ)*conv d b j =
      conv phi b j + conv d (fun i => (i : ℝ)*b i) j := by
  unfold conv
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have e : (j : ℝ) = ((i : ℝ)+1) + ↑(j-1-i) := by
    exact_mod_cast (by omega : j = i+1+(j-1-i))
  have r : ((i : ℝ)+1)*d i = phi i := by
    unfold phi d
    field_simp
    ring
  rw [← r, e]
  ring

theorem law_step {g b : Seq} {t p : ℝ}
    (hg : ∀ i, g i = phi i + p * conv d g i)
    (hb : ∀ j : ℕ, (j : ℝ) * b j = conv (q t g) b j) (j : ℕ) :
    (j : ℝ) * step p b j = conv (q (t+p) g) (step p b) j := by
  have e : q (t+p) g = fun i => q t g i - p*g i := by
    funext i
    unfold q
    ring
  have e₁ : step p g = phi := by
    funext i
    unfold step
    linarith only [hg i]
  have e₂ : conv g (step p b) j = conv phi b j := by
    rw [conv_step, ← conv_step_left, e₁]
  have e₃ := euler_conv b j
  rw [show (fun i : ℕ => (i : ℝ)*b i) = conv (q t g) b from funext hb] at e₃
  rw [e, conv_sub, conv_scale, e₂, conv_step]
  unfold step
  linarith only [hb j, congrArg (fun r : ℝ => p*r) e₃]

end ForestPeak
