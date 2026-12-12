import SchreierBasic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace SchreierCount

open Finset

variable {p q : ℕ}

private theorem residue_inj (h : Nat.Coprime p q) :
    Set.InjOn (fun j => p * j % q) (range q) := by
  intro i hi j hj hij
  have hmod : p * i ≡ p * j [MOD q] := hij
  exact (hmod.cancel_left_of_coprime h.symm.gcd_eq_one).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

private theorem residue_image (h : Nat.Coprime p q) :
    (range q).image (fun j => p * j % q) = range q := by
  apply eq_of_subset_of_card_le _ (card_image_of_injOn (residue_inj h)).ge
  intro k hk
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le j |>.trans_lt (mem_range.mp hj)))

theorem residue_sum (h : Nat.Coprime p q) (f : ℕ → ℤ) :
    ∑ j ∈ range q, f (p * j % q) = ∑ j ∈ range q, f j := by
  rw [← sum_image (residue_inj h), residue_image h]

theorem parameters (hp : 0 < p) (hq : 0 < q) (h : Nat.Coprime p q) :
    ∃ a b : ℕ, 0 < b ∧ b ≤ q ∧ p * b = q * a + 1 := by
  by_cases h1 : q = 1
  · subst q
    exact ⟨p - 1, 1, Nat.zero_lt_one, le_rfl, by
      rw [Nat.mul_one, Nat.one_mul, Nat.sub_add_cancel hp]⟩
  have hm : 1 ∈ (range q).image (fun j => p * j % q) := by
    rw [residue_image h, mem_range]
    omega
  obtain ⟨b, hb, hr⟩ := mem_image.mp hm
  refine ⟨p * b / q, b, ?_, (mem_range.mp hb).le, ?_⟩
  · exact Nat.pos_of_ne_zero (by intro he; simp [he] at hr)
  · exact (Nat.div_add_mod (p * b) q).symm.trans (congrArg (q * (p * b / q) + ·) hr)

theorem normalize (hp : 0 < p) (hq : 0 < q) :
    ∃ g u v : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ p = g * u ∧ q = g * v ∧ Nat.Coprime u v := by
  have hg := Nat.gcd_pos_of_pos_left q hp
  exact ⟨p.gcd q, p / p.gcd q, q / p.gcd q, hg,
    Nat.div_gcd_pos_of_pos_left q hp, Nat.div_gcd_pos_of_pos_right p hq,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)).symm,
    Nat.coprime_div_gcd_div_gcd hg⟩

end SchreierCount
