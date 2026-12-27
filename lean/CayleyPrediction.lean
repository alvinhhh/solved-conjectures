import CayleyDense
import CayleyEnergy

/-! A predictor for differences through an injection forces a host size bound. -/

open Finset
open scoped Classical

namespace CayleyPrediction

variable {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G] [AddCommGroup H]
variable (f : G → H) (ρ : H → G)

/-- The partners whose difference from x is predicted correctly. -/
noncomputable def partners (x : G) : Finset G :=
  univ.filter fun y => ρ (f x - f y) = x - y

/-- Read off the difference of two graph points from two host differences. -/
def readPair (p : H × H) : G × H := (ρ p.1 - ρ p.2, p.1 - p.2)

theorem common_partners (hf : Function.Injective f) (x y : G) :
    (partners f ρ x ∩ partners f ρ y).card ≤
      (univ.filter (fun p : H × H => readPair ρ p = (x - y, f x - f y))).card := by
  apply card_le_card_of_injOn (fun z => (f x - f z, f y - f z))
  · intro z hz
    have h := mem_inter.mp hz
    have a := (mem_filter.mp h.1).2
    have b := (mem_filter.mp h.2).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (ρ (f x - f z) - ρ (f y - f z), (f x - f z) - (f y - f z)) = _
    rw [a, b]
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  · intro z _ w _ he
    exact hf (sub_right_inj.mp (Prod.mk.inj he).1)

theorem support_bound (hf : Function.Injective f) (B : Finset G)
    (hp : ∀ x ∈ B, ∀ y ∈ B, Fintype.card G ≤
      4 * (partners f ρ x ∩ partners f ρ y).card) :
    (CayleyEnergy.support (fun x : B => (x : G)) (fun x => f x)).card *
      Fintype.card G ≤ 4 * (Fintype.card H) ^ 2 := by
  let u := fun x : B => (x : G)
  let v := fun x : B => f (x : G)
  let D := CayleyEnergy.support u v
  let F := fun d => univ.filter (fun p : H × H => readPair ρ p = d)
  have hc : ∀ d ∈ D, Fintype.card G ≤ 4 * (F d).card := by
    intro d hd
    obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hd
    exact (hp x x.property y y.property).trans
      (Nat.mul_le_mul_left _ (common_partners f ρ hf x y))
  have hs : ∑ d ∈ D, (F d).card ≤ (Fintype.card H) ^ 2 := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod, sq])
  calc
    _ = ∑ _d ∈ D, Fintype.card G := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, 4 * (F d).card := sum_le_sum hc
    _ = 4 * ∑ d ∈ D, (F d).card := (mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hs

/-- Three quarters correct on ordered pairs, including the diagonal, forces
the fourth power of the host order times the size of its doubling kernel
to be at least the fifth power of the source order divided by 432. -/
theorem host_bound (hG : ∀ g : G, g + g = 0) (hf : Function.Injective f)
    (hd : 3 * (Fintype.card G) ^ 2 ≤ 4 * ∑ x, (partners f ρ x).card) :
    (Fintype.card G) ^ 5 ≤ 432 * (Fintype.card H) ^ 4 * (CayleyEnergy.killed H).card := by
  let n := Fintype.card G
  let h := (CayleyEnergy.killed H).card
  let B := CayleyDense.denseRows (partners f ρ) n
  let u := fun x : B => (x : G)
  let v := fun x : B => f (x : G)
  let d := (CayleyEnergy.support u v).card
  obtain ⟨hb, hpair⟩ := CayleyDense.dense (partners f ρ) rfl rfl hd
  have hdif : d * n ≤ 4 * Fintype.card H ^ 2 := support_bound f ρ hf B hpair
  have hE : B.card ^ 3 ≤ d ^ 2 * h := by
    have hu : Function.Injective u := fun _ _ e => Subtype.ext e
    have hv : Function.Injective v := hf.comp hu
    have h₁ := CayleyEnergy.difference_bound u v hG hu hv
    rw [Fintype.card_coe] at h₁
    exact h₁
  calc
    _ = n ^ 3 * n ^ 2 := by dsimp [n]; ring
    _ ≤ (3 * B.card) ^ 3 * n ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 3)
    _ = 27 * (B.card ^ 3) * n ^ 2 := by ring
    _ ≤ 27 * (d ^ 2 * h) * n ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE)
    _ = 27 * (d * n) ^ 2 * h := by ring
    _ ≤ 27 * (4 * Fintype.card H ^ 2) ^ 2 * h :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdif 2))
    _ = _ := by dsimp [h]; ring

end CayleyPrediction

#print axioms CayleyPrediction.common_partners
#print axioms CayleyPrediction.support_bound
#print axioms CayleyPrediction.host_bound
