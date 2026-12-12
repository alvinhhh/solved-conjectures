import CubicCount
import CubicParam

namespace BinomialRows.Cubic

open Finset

def grid (B : ℕ) : Finset Param :=
  ((slopes B) ×ˢ range ((B + 7) / 8)).image fun p => ⟨p.1.1, p.1.2, p.2⟩

private lemma param_injective :
    Function.Injective (fun p : (ℕ × ℕ) × ℕ => (⟨p.1.1, p.1.2, p.2⟩ : Param)) := by
  intro a b hab
  exact Prod.ext (Prod.ext (congrArg Param.u hab) (congrArg Param.h hab))
    (congrArg Param.v hab)

private lemma grid_card (B : ℕ) :
    (grid B).card = (slopes B).card * ((B + 7) / 8) := by
  rw [grid, card_image_of_injective _ param_injective, card_product, card_range]

theorem grid_valid {B : ℕ} {a : Param} (h : a ∈ grid B) : Valid B a := by
  obtain ⟨⟨⟨u, d⟩, v⟩, hp, rfl⟩ := mem_image.mp h
  obtain ⟨hs, hv⟩ := mem_product.mp hp
  obtain ⟨hbox, hud, hcop, hBd⟩ := mem_filter.mp hs
  obtain ⟨hu, hd⟩ := mem_product.mp hbox
  obtain ⟨hu₁, _⟩ := mem_Icc.mp hu
  obtain ⟨_, hdB⟩ := mem_Icc.mp hd
  have hvB := mem_range.mp hv
  dsimp at hBd hvB
  exact ⟨hu₁, hud, hdB, hcop, by dsimp; omega⟩

theorem grid_many (B : ℕ) (hB : 4 ≤ B) : B ^ 3 ≤ 128 * (grid B).card := by
  rw [grid_card]
  have hphase : B ≤ 8 * ((B + 7) / 8) := by omega
  calc
    B ^ 3 = B ^ 2 * B := rfl
    _ ≤ (16 * (slopes B).card) * (8 * ((B + 7) / 8)) :=
      Nat.mul_le_mul (slopes_many B hB) hphase
    _ = 128 * ((slopes B).card * ((B + 7) / 8)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm (slopes B).card 8]
      omega

private lemma equal_slope {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (heq : b.u * a.h = a.u * b.h) : a.u = b.u ∧ a.h = b.h := by
  have hadvd : a.h ∣ b.h := ha.2.2.2.1.symm.dvd_of_dvd_mul_left (by
    rw [← heq]
    exact Nat.dvd_mul_left _ _)
  have hbdvd : b.h ∣ a.h := hb.2.2.2.1.symm.dvd_of_dvd_mul_left (by
    rw [heq]
    exact Nat.dvd_mul_left _ _)
  have hh : a.h = b.h := Nat.dvd_antisymm hadvd hbdvd
  refine ⟨?_, hh⟩
  rw [← hh] at heq
  exact Nat.mul_right_cancel (lt_trans ha.1 ha.2.1) heq.symm

theorem ordered {B : ℕ} {a b : Param} (ha : Valid B a) (hb : Valid B b)
    (hne : a ≠ b) : Higher a b ∨ Higher b a := by
  rcases lt_trichotomy (b.u * a.h) (a.u * b.h) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · obtain ⟨hu, hh⟩ := equal_slope ha hb heq
    have hv : a.v ≠ b.v := by
      intro hv
      apply hne
      cases a
      cases b
      simp_all
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact Or.inr (Or.inr ⟨hu.symm, hh.symm, hlt⟩)
    · exact Or.inl (Or.inr ⟨hu, hh, hgt⟩)
  · exact Or.inr (Or.inl hgt)

end BinomialRows.Cubic
