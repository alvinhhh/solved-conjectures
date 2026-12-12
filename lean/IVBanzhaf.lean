import IVAlgebra
import IVIsoperimetry
import IVPhi
import IVPair
import IVDistance

namespace Inverse
open SSI Finset

private theorem grid_combine {n : ℕ} {x y : ℝ} (gx : Grid n x) (gy : Grid n y) :
    Grid n (x + (1-y)) := by
  obtain ⟨i,hi⟩ := gx
  obtain ⟨j,hj⟩ := gy
  refine ⟨i + (2^n-j), ?_⟩
  push_cast
  rw [← hi, ← hj]
  ring

variable {α : Type} [DecidableEq α] [Fintype α]

private theorem grid_sum_raw {v : Game α} (hv : Binary v) (U : Finset α) :
    Grid (Fintype.card α - 1) (∑ i ∈ U, raw v i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i U hi ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := raw_grid hv i
    exact ⟨k+j,by rw [sum_insert hi, add_mul, hk,hj,Int.cast_add]⟩

-- The influence outside the two distinguished voters includes the contributions
-- from the two slices where exactly one of these voters is present.
private theorem pair_tail {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v) :
    let U := (univ.erase a).erase b
    let B := fun S => v (insert a S)
    let C := fun S => v (insert b S)
    tak U.card (curve U C (1/2) + (1-curve U B (1/2))) ≤
      4 * (∑ i ∈ U, raw v i) := by
  intro U B C
  let F := fun S => v (insert a (insert b S))
  have total : 4 * (∑ i ∈ U, raw v i) =
      influence U v + influence U B + influence U C + influence U F :=
    pair_influence hab v
  have hv' := (tak_nonneg _ _).trans (iso_bound hv.1 hv.2.1 U)
  have hB : tak U.card (curve U B (1/2)) ≤ influence U B :=
    iso_bound (section_mono hv.1 a) (fun S => hv.2.1 (insert a S)) U
  have hC : tak U.card (curve U C (1/2)) ≤ influence U C :=
    iso_bound (section_mono hv.1 b) (fun S => hv.2.1 (insert b S)) U
  have hF : 0 ≤ influence U F :=
    (tak_nonneg _ _).trans (iso_bound (section_mono (section_mono hv.1 a) b)
      (fun S => hv.2.1 (insert a (insert b S))) U)
  rw [total]
  apply (tak_subadd _ _ _).trans
  rw [tak_flip]
  linarith only [hv',hB,hC,hF]

private theorem normalize_pair {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v)
    {x E W : ℝ} (ha : raw v a = 1-x/2-E) (hb : raw v b = x/2-E)
    (hW : W = ∑ i ∈ (univ.erase a).erase b, raw v i) :
    let d := distance a b (bz v)
    0 < 1-2*E+W ∧
    3/4 - (1-x/2-E)/(1-2*E+W) ≤ d/2 ∧
    1/4 - (x/2-E)/(1-2*E+W) ≤ d/2 ∧
    W/(1-2*E+W) ≤ d/2 := by
  intro d
  have total : ∑ i, raw v i = 1-2*E+W := by
    have sa := sum_erase_add univ (raw v) (mem_univ a)
    have sb := sum_erase_add (univ.erase a) (raw v)
      (show b ∈ univ.erase a by simp [hab.symm])
    linarith only [ha,hb,hW,sa,sb]
  have hs := raw_sum_pos hv
  have hp : ∑ i, bz v i = 1 := by
    unfold bz
    rw [← sum_div, div_self hs.ne']
  rw [total] at hs
  obtain ⟨d₁,d₂,d₃⟩ := discrepancies hab hp
  have p₁ : bz v a = (1-x/2-E)/(1-2*E+W) := by rw [bz, total, ha]
  have p₂ : bz v b = (x/2-E)/(1-2*E+W) := by rw [bz, total, hb]
  have tail : 1 - bz v a - bz v b = W/(1-2*E+W) := by
    rw [p₁,p₂]
    apply (eq_div_iff hs.ne').mpr
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    ring
  rw [p₁] at d₁
  rw [p₂] at d₂
  rw [tail] at d₃
  exact ⟨hs,d₁,d₂,d₃⟩

/-- The normalized Banzhaf bound in Conjecture 1 of Kurz. -/
theorem banzhaf_bound {a b : α} (hab : a ≠ b) {v : Game α} (hv : Simple v) :
    ratio ((Fintype.card α+1)/2) ≤ distance a b (bz v) := by
  let U := (univ.erase a).erase b
  have hbmem : b ∈ univ.erase a := by simp [hab.symm]
  have hca : (univ.erase a).card = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
  have hu : U.card + 1 = Fintype.card α - 1 := by
    have hpos := card_pos.mpr ⟨b,hbmem⟩
    unfold U
    rw [card_erase_of_mem hbmem]
    omega
  by_cases hn : Fintype.card α = 2
  · rw [hn, show (2+1)/2 = (1:ℕ) by rfl, ratio_one]
    exact two_voters hab hv hn
  have hm : 2 ≤ (Fintype.card α+1)/2 := by omega
  have hgrid : U.card ≤ 2 * ((Fintype.card α+1)/2 - 1) := by omega
  let B := fun S => v (insert a S)
  let C := fun S => v (insert b S)
  let F := fun S => v (insert a (insert b S))
  let x := curve U C (1/2) + (1-curve U B (1/2))
  let E := (curve U v (1/2) + (1-curve U F (1/2)))/2
  let W := ∑ i ∈ U, raw v i
  have hB : Binary B := fun S => hv.2.1 (insert a S)
  have hC : Binary C := fun S => hv.2.1 (insert b S)
  have hF : Binary F := fun S => hv.2.1 (insert a (insert b S))
  have half : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hx : 0 ≤ x := add_nonneg (curve_range hC U half).1
    (sub_nonneg.mpr (curve_range hB U half).2)
  have he : 0 ≤ E := div_nonneg (add_nonneg (curve_range hv.2.1 U half).1
    (sub_nonneg.mpr (curve_range hF U half).2)) (by norm_num)
  have ht : tak U.card x ≤ 4*W := pair_tail hab hv
  have hw : 0 ≤ W := by linarith only [ht,tak_nonneg U.card x]
  have gx : Grid U.card x := grid_combine (curve_grid U hC) (curve_grid U hB)
  have gw : Grid U.card (2*W) := by
    obtain ⟨j,hj⟩ := grid_sum_raw hv.2.1 U
    rw [← hu, pow_succ] at hj
    refine ⟨j, ?_⟩
    rw [← hj]
    unfold W
    ring
  have pair : raw v a =
      (1-1/2) * (curve U B (1/2) - curve U v (1/2)) +
      1/2 * (curve U F (1/2) - curve U C (1/2)) ∧
      raw v b = (1-1/2) * (curve U C (1/2) - curve U v (1/2)) +
      1/2 * (curve U F (1/2) - curve U B (1/2)) := pair_curve hab v (1/2)
  have ha : raw v a = 1-x/2-E := by unfold x E; linarith only [pair.1]
  have hb : raw v b = x/2-E := by unfold x E; linarith only [pair.2]
  obtain ⟨hs,h1,h2,h3⟩ := normalize_pair hab hv ha hb (W:=W) rfl
  exact grid_finish hm hgrid hx hw he gx gw ht hs h1 h2 h3

end Inverse

#print axioms Inverse.banzhaf_bound
