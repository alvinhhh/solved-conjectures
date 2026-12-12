import StreamRange

/-! Once the shifts and all higher raw coordinates agree, the next
rounded coefficient is determined up to a short interval. -/
noncomputable section
namespace BinomialRows.Stream
open Polynomial
variable {α : Type*} {z : α} {d n P a ℓ Z : ℕ} [NeZero P]
  {c e f : Grid z d P} {s : ℤ} {t : Other z → ℤ}

def stretch (d : ℕ) := 2 * near d * 2^d

theorem Agrees.close (he : Agrees n a ℓ c e s t) (hf : Agrees n a ℓ c f s t)
    (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hgood : Passes n a ℓ Z c) (j : Other z) (y : ℝ)
    (hl : (a:ℝ) ≤ y) (hu : y ≤ (a:ℝ) + width d ℓ) :
    |(curve n (e j) - curve n (f j)).eval (y+s)| ≤
       2 * near d * ((Z:ℝ)/ℓ) := by
  have h := he.inside hℓ hd hgood j y hl hu
  have g := hf.inside hℓ hd hgood j y hl hu
  rw [comparison_eval,abs_le] at h g
  rw [eval_sub,abs_le]
  constructor <;> linarith

theorem Agrees.leading (he : Agrees n a ℓ c e s t) (hf : Agrees n a ℓ c f s t)
    (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hgood : Passes n a ℓ Z c) (j : Other z) (h : Fin (d+1))
    (hh : ∀ k, h < k → e j k = f j k) :
    |(curve n (e j) - curve n (f j)).coeff h.val| ≤
      2 * near d * ((Z:ℝ)/ℓ) * (2/(ℓ:ℝ))^h.val := by
  let y (i : Fin (h.val+1)) : ℝ := (a:ℝ) + (i.val:ℝ)*ℓ
  let x (i : Fin (h.val+1)) := y i + s
  have bounds (i : Fin (h.val+1)) : (a:ℝ) ≤ y i ∧ y i ≤ (a:ℝ) + width d ℓ := by
    unfold y
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hei : i.val * ℓ ≤ width d ℓ :=
        Nat.mul_le_mul_right ℓ (show i.val ≤ 2*(d+1) by omega)
      exact add_le_add le_rfl (by exact_mod_cast hei)
  have sep : ∀ i k, i < k → (ℓ:ℝ) ≤ x k - x i := by
    intro i k ik
    have g : ((i.val:ℝ)+1)*ℓ ≤ (k.val:ℝ)*ℓ := by
      exact_mod_cast Nat.mul_le_mul_right ℓ (show i.val+1 ≤ k.val from ik)
    unfold x y
    linarith
  have hi (i : Fin (h.val+1)) : |((a:ℝ)+s)-x i| ≤ width d ℓ := by
    unfold x
    rw [abs_le]
    have g : (0:ℝ) ≤ width d ℓ := by positivity
    constructor <;> linarith [(bounds i).1,(bounds i).2]
  have hq (i) := he.close hf hℓ hd hgood j (y i) (bounds i).1 (bounds i).2
  exact (interpolate (by exact_mod_cast hℓ) (by positivity) (by positivity) _
    (curve_lower n hd (e j) (f j) h hh) x sep hq _ hi).1

theorem Agrees.rounded (he : Agrees n a ℓ c e s t) (hf : Agrees n a ℓ c f s t)
    (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hgood : Passes n a ℓ Z c) (j : Other z) (h : Fin (d+1))
    (hh : ∀ k, h < k → e j k = f j k) :
    Stream.coeff n (e j) h * ℓ^(h.val+1) ≤
      Stream.coeff n (f j) h * ℓ^(h.val+1) + stretch d * Z * P := by
  have h0 := (abs_le.mp (he.leading hf hℓ hd hgood j h hh)).2
  rw [curve_coeff,div_pow] at h0
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have ht : (2:ℝ)^h.val ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ h.isLt)
  have hh' := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 2*(near d:ℝ)*Z*P by positivity)
  have g : (Stream.coeff n (e j) h : ℝ) * (ℓ:ℝ)^(h.val+1) ≤
      (Stream.coeff n (f j) h : ℝ) * (ℓ:ℝ)^(h.val+1) + (stretch d:ℝ) * Z * P := by
    rw [stretch,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    field_simp at h0
    linarith only [h0,hh']
  exact_mod_cast g

end BinomialRows.Stream

#print axioms BinomialRows.Stream.stretch
#print axioms BinomialRows.Stream.Agrees.close
#print axioms BinomialRows.Stream.Agrees.leading
#print axioms BinomialRows.Stream.Agrees.rounded
