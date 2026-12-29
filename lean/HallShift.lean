import TightFrobenius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-! Dilation for a single cover by a finite list of translations.
The classical multiplier argument works without finiteness of the host. -/

namespace HallShift

open TightCayley.Tiling
open scoped Classical

variable {I G : Type} [Fintype I] [AddCommGroup G]
    {a b : I → G} {f : G → ℕ}

theorem of_lower (ha : Covers a f 1)
    (lower : ∀ x, 1 ≤ ∑ i, f (x + b i)) : Covers b f 1 := by
  have hi : Nonempty I := by
    by_contra! h
    have bad := ha 0
    simp at bad
  obtain ⟨i⟩ := hi
  intro x
  apply le_antisymm _ (lower x)
  by_contra! h
  let y := x - a i
  have bad : (∑ _ : I, (1 : ℕ)) < ∑ j, ∑ k, f (y + a j + b k) :=
    Finset.sum_lt_sum (fun j _ => lower (y + a j))
      ⟨i, Finset.mem_univ _, by simpa only [y, sub_add_cancel] using h⟩
  rw [Finset.sum_comm] at bad
  have e (k : I) : ∑ j, f (y + a j + b k) = 1 := by
    simpa only [add_right_comm y (b k)] using ha (y + b k)
  simp only [e,lt_self_iff_false] at bad

theorem prime (ha : Covers a f 1) {q : ℕ} (hq : q.Prime)
    (h : ¬ q ∣ Fintype.card I) : Covers (fun i => q • a i) f 1 := by
  apply of_lower ha
  intro x
  have hn : ¬ q ∣ Fintype.card I ^ (q-1) := fun hd => h (hq.dvd_of_dvd_pow hd)
  have he := ha.dilate_mod hq x
  rw [mul_one] at he
  apply Nat.one_le_iff_ne_zero.mpr
  intro bad
  rw [bad, Nat.zero_mod] at he
  exact hn (Nat.dvd_of_mod_eq_zero he.symm)

theorem dilate (ha : Covers a f 1) (m : ℕ) (hm : 0 < m)
    (hc : m.Coprime (Fintype.card I)) :
    Covers (fun i => m • a i) f 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · simpa only [he,one_smul] using ha
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨u,rfl⟩ := hd
    have hu : 0 < u := Nat.pos_of_mul_pos_left hm
    have hlt : u < q*u := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hu
    obtain ⟨hq',hu'⟩ := Nat.coprime_mul_iff_left.mp hc
    have step := prime (ih u hlt hu hu') hq (hq.coprime_iff_not_dvd.mp hq')
    simpa only [mul_smul] using step

def Code (a : I → G) (C : Set G) : Prop :=
  ∀ x : G, ∃! i, x + a i ∈ C

noncomputable def mark (C : Set G) (x : G) : ℕ := if x ∈ C then 1 else 0

theorem code_iff (a : I → G) (C : Set G) : Code a C ↔ Covers a (mark C) 1 := by
  simp only [Code,Covers,mark,Finset.sum_boole,Nat.cast_id,Finset.card_eq_one_iff_existsUnique,
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem Code.multiplier {C : Set G} (h : Code a C) (m : ℕ) (hm : 0 < m)
    (hc : m.Coprime (Fintype.card I)) : Code (fun i => m • a i) C :=
  (code_iff _ _).mpr (dilate ((code_iff _ _).mp h) m hm hc)

omit [Fintype I] in
theorem Code.injective {C : Set G} (h : Code a C) : Function.Injective a := by
  obtain ⟨i,hx,_⟩ := h 0
  intro j k e
  let x := 0 + a i - a j
  have hj : x + a j ∈ C := by simpa only [x,sub_add_cancel] using hx
  have hk : x + a k ∈ C := by rw [← e]; exact hj
  exact (h x).unique hj hk

end HallShift
