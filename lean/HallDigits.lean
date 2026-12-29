import HallChart
import Mathlib.Data.ZMod.Basic

/-! Read cyclic residues in base p, least significant digit first. -/

namespace HallShift.Radix

variable {p n : ℕ}

theorem low_digits (x y p k : ℕ) :
    x % p^k = y % p^k ↔ ∀ j : ℕ, j < k → (x / p^j) % p = (y / p^j) % p := by
  constructor
  · intro e j hj
    have hd : p^(j+1) ∣ p^k := pow_dvd_pow p hj
    have he : x % p^(j+1) = y % p^(j+1) := by
      rw [← Nat.mod_mod_of_dvd x hd,← Nat.mod_mod_of_dvd y hd,e]
    rw [pow_succ] at he
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y,he]
  · induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      intro h
      rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x := y),
        ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h k (Nat.lt_succ_self _)]

variable [NeZero p]

def digits (p n : ℕ) [NeZero p] (x : ZMod (p^n)) (i : Fin n) : Fin p :=
  ⟨x.val / p^i.val % p,Nat.mod_lt _ (NeZero.pos p)⟩

theorem low_iff {k : ℕ} (hk : k ≤ n) (x y : ZMod (p^n)) :
    (∀ j : Fin n, j.val < k → digits p n x j = digits p n y j) ↔
      x.val % p^k = y.val % p^k := by
  rw [low_digits]
  constructor
  · intro h j hj
    exact congrArg Fin.val (h ⟨j,lt_of_lt_of_le hj hk⟩ hj)
  · intro h j hj
    exact Fin.ext (h j.val hj)

theorem digits_bijective : Function.Bijective (digits p n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    have e := (low_iff le_rfl x y).mp (fun j _ => congrFun h j)
    rw [Nat.mod_eq_of_lt x.val_lt,Nat.mod_eq_of_lt y.val_lt] at e
    exact ZMod.val_injective _ e
  · rw [ZMod.card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem mod_difference {k : ℕ} (hk : k ≤ n) (x y : ZMod (p^n)) :
    x.val % p^k = y.val % p^k ↔ p^k ∣ (x-y).val := by
  let reduce := ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))
  have red (z : ZMod (p^n)) : reduce z = (z.val : ZMod (p^k)) :=
    (ZMod.castHom_apply _).trans (ZMod.cast_eq_val z)
  rw [← ZMod.natCast_eq_natCast_iff',← red x,← red y,← sub_eq_zero,← map_sub,
    red,ZMod.natCast_eq_zero_iff]

theorem layer (i : Fin n) (x y : ZMod (p^n)) :
    Split (digits p n) i x y ↔
      p^i.val ∣ (x-y).val ∧ ¬ p^(i.val+1) ∣ (x-y).val := by
  rw [← mod_difference i.isLt.le,← mod_difference i.isLt,
      ← low_iff i.isLt.le,← low_iff i.isLt]
  constructor
  · rintro ⟨h,ne⟩
    exact ⟨h,fun e => ne (e i (Nat.lt_succ_self _))⟩
  · rintro ⟨h,ne⟩
    refine ⟨h,fun he => ne ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with eq | lt
    · rwa [Fin.ext eq]
    · exact h j lt

end HallShift.Radix
