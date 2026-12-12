import StreamRange

/-! The sum constraint removes the reference shift from the count.
Extrapolate to the endpoint at which one argument is zero. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {α : Type*} {z : α} {d n P a ℓ Z : ℕ} [NeZero P]
  {c e : Grid z d P} {s : ℤ} {t : Other z → ℤ}

def allowance (d Z : ℕ) := (1+far d)*Z
def shiftFactor (p d : ℕ) := 2*p*(1+far d)+1

theorem Agrees.one_side (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (hb : a + width d ℓ ≤ n)
    (hl : ℓ ≤ n) (hz : n^d ≤ ℓ^(d+1)) (hz' : 0 < Z) :
    (0 ≤ s ∧ ∀ j, -(allowance d Z : ℤ) ≤ t j) ∨
    (s ≤ 0 ∧ ∀ j, t j ≤ (allowance d Z : ℤ)) := by
  have h1 : (1:ℝ) ≤ Z := by exact_mod_cast hz'
  have h2 : (allowance d Z : ℝ) = Z + ((far d * Z : ℕ):ℝ) := by
    rw [allowance,add_mul,one_mul,Nat.cast_add]
  rcases le_total 0 s with hs|hs
  · left
    refine ⟨hs,fun j => ?_⟩
    have hu := (abs_le.mp (ha.outside hℓ hd hgood j hb hl hz 0 le_rfl (by positivity))).1
    have he : (s.toNat:ℝ) = s := by exact_mod_cast Int.toNat_of_nonneg hs
    rw [comparison_eval,zero_add,← he,curve_eval,
      show (0:ℝ) = ((0:ℕ):ℝ) from Nat.cast_zero.symm,curve_eval] at hu
    have hlo : -(allowance d Z : ℝ) ≤ t j := by
      linarith only [hu,rate_ge n (e j) s.toNat,rate_zero n (c j),
        Nat.cast_nonneg (α:=ℝ) s.toNat,h1,h2]
    exact_mod_cast hlo
  · right
    refine ⟨hs,fun j => ?_⟩
    have hw : 0 < width d ℓ := by unfold width; positivity
    obtain ⟨v,_,hv,_⟩ := ha a le_rfl (by omega)
    have hy : (-s).toNat ≤ n := by omega
    have hsum : ((-s).toNat:ℝ)+s = 0 := by exact_mod_cast (show ((-s).toNat : ℤ)+s = 0 by omega)
    have hu := (abs_le.mp (ha.outside hℓ hd hgood j hb hl hz ((-s).toNat) (by positivity)
      (by exact_mod_cast hy))).2
    rw [comparison_eval,hsum,curve_eval,show (0:ℝ) = ((0:ℕ):ℝ) from Nat.cast_zero.symm,curve_eval] at hu
    have hup : (t j:ℝ) ≤ (allowance d Z : ℝ) := by
      linarith only [hu,rate_ge n (c j) (-s).toNat,rate_zero n (e j),
        Nat.cast_nonneg (α:=ℝ) (-s).toNat,h1,h2]
    exact_mod_cast hup

private theorem individual {J : Type*} [Fintype J] (L : ℕ) (v : J → ℤ)
    (he : ∑ j, v j ≤ 0) (hlo : ∀ j, -(L:ℤ) ≤ v j) (j : J) :
    |v j| ≤ ((Fintype.card J*L : ℕ):ℤ) := by
  have hu : v j + (L:ℤ) ≤ ∑ i, (v i + (L:ℤ)) :=
    single_le_sum (f := fun i => v i + (L:ℤ)) (fun i _ => by have := hlo i; omega)
      (mem_univ _)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hu
  have hn : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have hf := Nat.le_mul_of_pos_left L hn
  rw [Nat.cast_mul]
  have hf' : (L:ℤ) ≤ Fintype.card J * (L:ℤ) := by exact_mod_cast hf
  have := hlo j
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem Agrees.offset_bound [Fintype (Other z)]
    (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hgood : Passes n a ℓ Z c) (hb : a + width d ℓ ≤ n)
    (hl : ℓ ≤ n) (hz : n^d ≤ ℓ^(d+1)) (hz' : 0 < Z) (hs : s + ∑ j, t j = 0)
    (j : Other z) :
    |t j| ≤ ((Fintype.card (Other z)*allowance d Z : ℕ):ℤ) := by
  rcases ha.one_side hℓ hd hgood hb hl hz hz' with ⟨h,v⟩|⟨h,v⟩
  · exact individual _ t (by omega) v j
  · rw [← abs_neg]
    exact individual _ (fun i => -t i) (by rw [sum_neg_distrib]; omega)
      (fun i => neg_le_neg (v i)) j

end BinomialRows.Stream

#print axioms BinomialRows.Stream.allowance
#print axioms BinomialRows.Stream.shiftFactor
#print axioms BinomialRows.Stream.Agrees.one_side
#print axioms BinomialRows.Stream.Agrees.offset_bound
