import HallRadix
import HallCounts

/-! The prime-power existence test and both counts, for an arbitrary
finite abelian complementary group of order prime to p. -/

namespace HallShift.Radix

open scoped Classical

variable {p n l : ℕ} [NeZero p] {Q I : Type} [AddCommGroup Q] [Fintype Q]
    [Fintype I] (hp : p.Prime) (a : I → ZMod (p^n) × Q)
    (cop : p.Coprime (Fintype.card Q)) (size : Fintype.card I = p^l)
    (le : l ≤ n)

def Test (hp : p.Prime) (a : I → ZMod (p^n) × Q) (l : ℕ) : Prop :=
  Function.Injective (fun i => (a i).1) ∧ Fintype.card ((chart hp n).Red a) = l

include size

omit [AddCommGroup Q] [Fintype Q] in
theorem test_key : Test hp a l ↔ Function.Bijective ((chart hp n).key a) := by
  constructor
  · rintro ⟨inj,h⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(chart hp n).key_injective a inj,?_⟩
    unfold Chart.Input
    rw [Fintype.card_fun,Fintype.card_fin,h,size]
  · intro bij
    constructor
    · intro i j he
      apply bij.injective
      funext k
      change (chart hp n).read (a i).1 k.val = (chart hp n).read (a j).1 k.val
      change (a i).1 = (a j).1 at he
      rw [he]
    · exact Nat.pow_right_injective hp.two_le
        (((chart hp n).key_count a bij).symm.trans size)

include cop le

theorem existence : (∃ B, Code a B) ↔ Test hp a l := by
  rw [test_key hp a size]
  exact (chart hp n).characterization a (by rw [ZMod.card]; exact cop.pow_left n)
    (by rw [size,ZMod.card]; exact pow_dvd_pow _ le)

theorem enumeration (h : Test hp a l) :
    Fintype.card (All a) = p ^ (chart hp n).exponent a ∧
    Fintype.card (Fixed a) = p ^ ((chart hp n).exponent a - l) := by
  have co : (Fintype.card (ZMod (p^n))).Coprime (Fintype.card Q) := by
    rw [ZMod.card]
    exact cop.pow_left n
  have sz : Fintype.card I ∣ Fintype.card (ZMod (p^n)) := by
    rw [size,ZMod.card]
    exact pow_dvd_pow _ le
  have bij := (test_key hp a size).mp h
  exact ⟨(chart hp n).total_count a co sz bij, by
    rw [(chart hp n).fixed_count a co sz bij,h.2]⟩

theorem empty (h : ¬ Test hp a l) :
    Fintype.card (All a) = 0 ∧ Fintype.card (Fixed a) = 0 := by
  have no := mt (existence hp a cop size le).mp h
  exact ⟨Fintype.card_eq_zero_iff.mpr ⟨fun B => no ⟨_,B.property⟩⟩,
    Fintype.card_eq_zero_iff.mpr ⟨fun B => no ⟨_,B.property.1⟩⟩⟩

end HallShift.Radix
