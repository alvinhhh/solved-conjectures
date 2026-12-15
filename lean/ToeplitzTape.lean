import ToeplitzSlot
import Mathlib.Algebra.BigOperators.Ring.Finset

open Polynomial Finset
noncomputable section
namespace ToeplitzBits

variable {h J W : ℕ}

def window (h : ℕ) (i : Fin J) (d : ℤ) : ℝ :=
  if 0 ≤ d + start h i then (kernel i.val).coeff (d + start h i).toNat else 0

def tape (h J : ℕ) (d : ℤ) := ∑ i : Fin J, window h i d

theorem window_bounds {i : Fin J} {d : ℤ} (e : window h i d ≠ 0) :
    0 ≤ d + start h i ∧ d + start h i < Q i.val ∧ window h i d = 1 := by
  unfold window at *
  split at e
  · rename_i hd
    obtain ⟨hs,hv⟩ := (kernel_bits _ _).resolve_left e
    exact ⟨hd,by omega,by rw [ite_eq_left hd,hv]⟩
  · exact (e rfl).elim

private theorem separate (F : Fit h J W) {i k : Fin J} {d : ℤ}
    (u : window h i d ≠ 0) (v : window h k d ≠ 0) : ¬ i < k := by
  intro l
  have := start_sep (h := h) l
  have := F.small i
  have := window_bounds u
  have := window_bounds v
  omega

theorem binary_tape (F : Fit h J W) (d : ℤ) : tape h J d = 0 ∨ tape h J d = 1 := by
  unfold tape
  by_cases h₀ : ∀ i : Fin J, window h i d = 0
  · exact Or.inl (sum_eq_zero fun i _ => h₀ i)
  push Not at h₀
  obtain ⟨i,hi⟩ := h₀
  right
  rw [sum_eq_single i]
  · exact (window_bounds hi).2.2
  · intro k _ ne
    by_contra hk
    exact ne (le_antisymm (le_of_not_gt (separate F hi hk)) (le_of_not_gt (separate F hk hi)))
  · simp

def shift (s : Slot h J) : ℕ := place (Q s.1.val) s.2.1.val s.2.2.val

def pulse (s : Slot h J) : ℝ[X] := kernel s.1.val * X ^ shift s

theorem pulse_end (s : Slot h J) {n : ℕ} (hn : h ≤ n) : (pulse s).coeff n = 0 := by
  have he : shift s + Q s.1.val ≤ h := placed _ _
  rw [pulse, coeff_mul_X_pow']
  split
  · exact (kernel_bits _ _).resolve_right (by omega)
  · rfl

/-- The full translate fits in the output rows. A shorter filter is always
placed to the right, so a selected column never samples a foreign window. -/
theorem read_pulse (F : Fit h J W) (s : Slot h J) (n : Fin h) :
    tape h J ((n.val : ℤ) - (slotCol F s).val) = (pulse s).coeff n.val := by
  have hcol : (slotCol F s).val = start h s.1 + shift s := rfl
  have he : shift s + Q s.1.val ≤ h := placed _ _
  unfold tape
  rw [sum_eq_single s.1]
  · rw [window, pulse, coeff_mul_X_pow']
    split <;> split
    · have e : ((n.val : ℤ) - (slotCol F s).val + start h s.1).toNat = n.val - shift s := by omega
      rw [e]
    · omega
    · omega
    · rfl
  · intro k _ hne
    by_contra hv
    obtain ⟨lo,hi,_⟩ := window_bounds hv
    rcases lt_or_gt_of_ne hne with hk | hk
    · have hq : Q k.val ≤ Q s.1.val := Nat.pow_le_pow_right (by decide : 0 < 4) hk.le
      have := start_sep (h := h) hk
      omega
    · have := start_sep (h := h) hk
      omega
  · simp

def extract (F : Fit h J W) (x : Fin W → Bool) : Bank h J :=
  fun i a b => x (slotCol F ⟨i,a,b⟩)

theorem read_signal (F : Fit h J W) (x : Fin W → Bool) (n : ℕ) :
    (signal (extract F x)).coeff n =
      ∑ s : Slot h J, (pulse s).coeff n * digit (x (slotCol F s)) := by
  rw [signal, Fintype.sum_sigma]
  simp only [packet, finsetSum_coeff, mul_sum, Fintype.sum_prod_type, extract,
    ← C_mul_X_pow_eq_monomial, pulse, shift]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm (C _), ← mul_assoc, coeff_mul_C]

def product (h : ℕ) (d : ℤ → ℝ) (x : Fin W → Bool) (n : Fin h) : ℝ :=
  ∑ c : Fin W, d ((n.val : ℤ) - c.val) * digit (x c)

theorem recover (F : Fit h J W) (x y : Fin W → Bool)
    (output : product h (tape h J) x = product h (tape h J) y)
    (fixed : ∀ c : Fin W, c ∉ univ.image (slotCol F) → x c = y c) : x = y := by
  have ep : signal (extract F x) = signal (extract F y) := by
    ext n
    rw [read_signal, read_signal]
    by_cases hn : h ≤ n
    · simp [pulse_end _ hn]
    let m : Fin h := ⟨n,lt_of_not_ge hn⟩
    let R := Finset.univ.image (slotCol F)
    let g (c : Fin W) := tape h J ((m.val : ℤ) - c.val) * digit (x c)
      - tape h J ((m.val : ℤ) - c.val) * digit (y c)
    have hsub : ∑ c ∈ R, g c = ∑ c, g c := by
      apply sum_subset (subset_univ _)
      intro c _ hc
      simp [g, fixed c hc]
    have hz : ∑ c ∈ R, g c = 0 := by
      rw [hsub, show ∑ c, g c = product h (tape h J) x m - product h (tape h J) y m by
        simp only [g, product, sum_sub_distrib], output, sub_self]
    rw [show R = univ.image (slotCol F) from rfl, sum_image (slot_inj F).injOn] at hz
    simp only [g, read_pulse, sum_sub_distrib, sub_eq_zero] at hz
    exact hz
  have ex := decode ep
  funext c
  by_cases e : c ∈ univ.image (slotCol F)
  · obtain ⟨⟨i,a,b⟩,_,rfl⟩ := mem_image.mp e
    exact congrFun (congrFun (congrFun ex i) a) b
  · exact fixed c e

end ToeplitzBits

#print axioms ToeplitzBits.window
#print axioms ToeplitzBits.tape
#print axioms ToeplitzBits.window_bounds
#print axioms ToeplitzBits.binary_tape
#print axioms ToeplitzBits.shift
#print axioms ToeplitzBits.pulse
#print axioms ToeplitzBits.pulse_end
#print axioms ToeplitzBits.read_pulse
#print axioms ToeplitzBits.extract
#print axioms ToeplitzBits.read_signal
#print axioms ToeplitzBits.product
#print axioms ToeplitzBits.recover
