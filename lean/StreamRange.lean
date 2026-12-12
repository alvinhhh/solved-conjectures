import StreamNodes
import StreamInterpolate

/-! A uniform bound on the cell, and a coarser bound out to either
endpoint needed to recover the prefix shifts. -/
noncomputable section
namespace BinomialRows.Stream
open Polynomial
variable {α : Type*} {z : α} {d n P a ℓ Z : ℕ} [NeZero P]
  {c e : Grid z d P} {s : ℤ} {t : Other z → ℤ}

def near (d : ℕ) := (1+4*(d+1))^d
def far (d : ℕ) := 3^d

theorem win_sep (a ℓ : ℕ) {i j : ℕ} (h : i < j) :
    (win a ℓ i : ℝ) + ℓ + ℓ ≤ (win a ℓ j : ℝ) := by
  have he := Nat.mul_le_mul_right ℓ (show 2*i+2 ≤ 2*j by omega)
  rw [Nat.add_mul,Nat.two_mul ℓ] at he
  exact_mod_cast (show win a ℓ i + ℓ + ℓ ≤ win a ℓ j by unfold win; omega)

theorem Agrees.control (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (j : Other z) (y M : ℝ) (hm : 0 ≤ M)
    (h : ∀ x : ℝ, (a:ℝ) ≤ x → x ≤ (a:ℝ) + width d ℓ → |y-x| ≤ M) :
    |(comparison n (c j) (e j) s (t j)).eval y| ≤
      ((Z:ℝ)/ℓ) * (1 + 2*M/ℓ)^d := by
  choose x hx hq using ha.node hℓ hgood j
  have hs : ∀ i j, i < j → (ℓ:ℝ) ≤ x j - x i := by
    intro i j hij
    linarith [(hx i).2,(hx j).1,win_sep a ℓ (show i.val < j.val from hij)]
  have dist (i) : |y-x i| ≤ M := by
    apply h
    · exact le_trans (by exact_mod_cast (Nat.le_add_right a (2*i.val*ℓ))) (hx i).1
    · exact le_trans (hx i).2 (by exact_mod_cast win_end a ℓ i)
  exact (interpolate (by exact_mod_cast hℓ) (by positivity) hm _
    (comparison_degree _ hd _ _ _ _) x hs hq y dist).2

theorem Agrees.inside (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (j : Other z) (y : ℝ)
    (hl : (a:ℝ) ≤ y) (hu : y ≤ (a:ℝ) + width d ℓ) :
    |(comparison n (c j) (e j) s (t j)).eval y| ≤
      (near d:ℝ) * ((Z:ℝ)/ℓ) := by
  have he := ha.control hℓ hd hgood j y (width d ℓ) (by positivity)
    (fun x h₁ h₂ => abs_le.mpr ⟨by linarith,by linarith⟩)
  apply he.trans_eq
  have hf : 1+2*(width d ℓ : ℝ)/ℓ = ((1+4*(d+1) : ℕ):ℝ) := by
    unfold width
    push_cast
    field_simp
    ring
  rw [hf,near,Nat.cast_pow,mul_comm]

theorem Agrees.outside (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (j : Other z) (hb : a + width d ℓ ≤ n)
    (hl : ℓ ≤ n) (hz : n^d ≤ ℓ^(d+1))
    (y : ℝ) (hy : 0 ≤ y) (hyn : y ≤ n) :
    |(comparison n (c j) (e j) s (t j)).eval y| ≤ (far d * Z : ℕ) := by
  have hc : (a:ℝ) + width d ℓ ≤ n := by exact_mod_cast hb
  have h := ha.control hℓ hd hgood j y n (by positivity)
    (fun x h₁ h₂ => abs_le.mpr ⟨by linarith,by linarith⟩)
  have h1 : 1+2*(n:ℝ)/ℓ ≤ 3*n/ℓ := by
    have hln : (ℓ:ℝ) ≤ n := by exact_mod_cast hl
    field_simp
    linarith
  apply h.trans
  calc
    _ ≤ ((Z:ℝ)/ℓ) * (3*(n:ℝ)/ℓ)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
    _ = ((far d * Z : ℕ):ℝ) * ((n:ℝ)^d/ℓ^(d+1)) := by
      unfold far
      push_cast
      rw [div_pow,mul_pow,pow_succ]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast hz))

end BinomialRows.Stream

#print axioms BinomialRows.Stream.near
#print axioms BinomialRows.Stream.far
#print axioms BinomialRows.Stream.win_sep
#print axioms BinomialRows.Stream.Agrees.control
#print axioms BinomialRows.Stream.Agrees.inside
#print axioms BinomialRows.Stream.Agrees.outside
