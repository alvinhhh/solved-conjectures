import SSIPair
import SSIAtom
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

namespace SSI
open Finset

private def tag {m : ℕ} (b : Bool) : Fin m ↪ Voters m :=
  ⟨fun i => .inr (b, i), by intro i j h; simpa using h⟩

private theorem tag_apply {m : ℕ} (b : Bool) (i : Fin m) :
    tag b i = Sum.inr (b, i) := rfl

private def combine {m : ℕ} (P : Finset (Fin m) × Finset (Fin m)) : Finset (Voters m) :=
  P.1.map (tag true) ∪ P.2.map (tag false)

private theorem high_mem {m : ℕ} (a : Fin m) (P : Finset (Fin m) × Finset (Fin m)) :
    Sum.inr (true, a) ∈ combine P ↔ a ∈ P.1 := by
  simp [combine, mem_map, tag_apply]

private theorem low_mem {m : ℕ} (a : Fin m) (P : Finset (Fin m) × Finset (Fin m)) :
    Sum.inr (false, a) ∈ combine P ↔ a ∈ P.2 := by
  simp [combine, mem_map, tag_apply]

private theorem combine_injective (m : ℕ) : Function.Injective (@combine m) := by
  intro P Q h
  apply Prod.ext
  · ext a
    rw [← high_mem a P, h, high_mem]
  · ext a
    rw [← low_mem a P, h, low_mem]

private theorem separate {m : ℕ} (P : Finset (Fin m) × Finset (Fin m)) :
    Disjoint (P.1.map (tag true)) (P.2.map (tag false)) := by
  refine disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.mp h₁
  obtain ⟨b, _, h⟩ := mem_map.mp h₂
  simp [tag_apply] at h

/-- Select k of each ordinary type outside the fixed pair. The extra labels
never enter, and ties cannot occur on these selected coalitions. -/
private theorem balanced_pair {m k : ℕ} (a : Fin m) (s : Bool) (μ c ε : ℝ)
    (hc : 0 < c) (he : 0 < ε) (hμ : μ = (2 * (k : ℝ)+1)*c)
    (w : Voters m → ℝ)
    (hh : ∀ b : Fin m, w (.inr (true,b)) = c*(1+ε))
    (hl : ∀ b : Fin m, w (.inr (false,b)) = c*(1-ε)) :
    (Nat.choose (m-1) k : ℝ)^2 / ((2*(m:ℝ)+1) * (Nat.choose (2*m) (2*k) : ℝ)) ≤
      phi (V s w μ) (.inr (true,a)) - phi (V s w μ) (.inr (false,a)) := by
  let X := powersetCard k (univ.erase a)
  let F := (X ×ˢ X).image combine
  have hF : F.card = (Nat.choose (m-1) k)^2 := by
    unfold F X
    rw [card_image_of_injective _ (combine_injective m), card_product, card_powersetCard,
      card_erase_of_mem (mem_univ a), card_fin, pow_two]
  have htot : Fintype.card (Voters m) = 2*m+2 := by
    simp [Voters, Fintype.card_sum, Fintype.card_prod, Nat.add_comm]
  have hgap := mul_pos hc he
  have hsep : w (.inr (false,a)) ≤ w (.inr (true,a)) := by
    rw [hl, hh]
    linarith only [hgap]
  have hsub : ∀ S ∈ F, Sum.inr (true,a) ∉ S ∧ Sum.inr (false,a) ∉ S ∧ S.card = 2*k := by
    intro S hS
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
    obtain ⟨h₁, h₂⟩ := mem_product.mp hP
    obtain ⟨hA, ha⟩ := mem_powersetCard.mp h₁
    obtain ⟨hB, hb⟩ := mem_powersetCard.mp h₂
    rw [high_mem, low_mem]
    refine ⟨fun h => notMem_erase a univ (hA h), fun h => notMem_erase a univ (hB h), ?_⟩
    rw [combine, card_union_of_disjoint (separate P), card_map, card_map, ha, hb, two_mul]
  have hcross : ∀ S ∈ F, W w S + w (.inr (false,a)) < μ ∧ μ < W w S + w (.inr (true,a)) := by
    intro S hS
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
    obtain ⟨h₁, h₂⟩ := mem_product.mp hP
    have ha := (mem_powersetCard.mp h₁).2
    have hb := (mem_powersetCard.mp h₂).2
    have hsum : W w (combine P) = 2*(k:ℝ)*c := by
      rw [W, combine, sum_union (separate P), sum_map, sum_map]
      simp only [tag_apply, hh, hl, sum_const, ha, hb, nsmul_eq_mul]
      ring
    rw [hsum, hl, hh, hμ]
    constructor <;> linarith only [hgap]
  have h := pair_lower (2*m) (2*k) htot w s μ (.inr (true,a)) (.inr (false,a))
    (by simp) hsep F hsub hcross
  rw [hF, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

/-- Summing disjoint pairs avoids a symmetry assumption on the voter labels. -/
theorem matched_error (m k : ℕ) (hk : 4 ≤ k) (hm : 3*k ≤ 2*m) (s : Bool)
    (μ c : ℝ) (hc : 0 < c) (hμ : μ = (2*(k:ℝ)+1)*c) (w : Voters m → ℝ)
    (hh : ∀ a : Fin m, w (.inr (true,a)) = c*(1+1/(1024*(k:ℝ))))
    (hl : ∀ a : Fin m, w (.inr (false,a)) = c*(1-1/(1024*(k:ℝ)))) :
    ∃ p : ℝ, 0 < p ∧ 1 ≤ 4*(k:ℝ)*p^2 ∧
      (m:ℝ)*(p/(16*(2*(m:ℝ)+1)) - 2*c*(1/(1024*(k:ℝ)))) ≤
        ∑ i, |phi (V s w μ) i - w i| := by
  obtain ⟨p, hp, hp2, hbound⟩ := pair_probability m k hk hm
  refine ⟨p, hp, hp2, ?_⟩
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε := 1/(1024*(k:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  let f := fun i => phi (V s w μ) i - w i
  have hpair (a : Fin m) :
      p/(16*(2*(m:ℝ)+1)) - 2*c*ε ≤ |f (.inr (true,a))| + |f (.inr (false,a))| := by
    have h := hbound.trans (balanced_pair a s μ c ε hc he hμ w hh hl)
    apply le_trans _ (add_le_add (le_abs_self _) (neg_le_abs _))
    change _ ≤ (phi (V s w μ) (.inr (true,a)) - w (.inr (true,a))) +
      -(phi (V s w μ) (.inr (false,a)) - w (.inr (false,a)))
    rw [hh, hl]
    unfold ε
    linarith only [h]
  have hsum := sum_le_sum (s := univ) fun a _ => hpair a
  rw [sum_const, card_fin, nsmul_eq_mul, sum_add_distrib] at hsum
  change _ ≤ ∑ i, |f i|
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  exact hsum.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))

end SSI

#print axioms SSI.matched_error
