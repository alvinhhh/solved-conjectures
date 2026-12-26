import GapMixture
import Mathlib.Data.Finset.Lattice.Lemmas

/-! Simultaneous correlation-gap bounds for all increasing nonnegative set functions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace PositiveGap
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averages of the common-threshold distributions are positively correlated
on each pair of inclusion events. The sets need not be disjoint. -/
theorem mix_positive {w : Finset ι → ℝ} {k : Finset ι → Finset ι → ℝ}
    {p : ι → ℝ} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 4)
    (hv : ∀ i, p i * (1 - p i) ≤ d) (hw : Valid w)
    (hk : ∀ S, Valid (k S))
    (hm : ∀ i, mass (mix w k) {i} = p i)
    (h1 : ∀ S i, (∑ T, if i ∈ T then k S T else 0) = threshold p d S i)
    (h2 : ∀ S i j, (∑ T, if i ∈ T ∧ j ∈ T then k S T else 0) =
        min (threshold p d S i) (threshold p d S j)) :
    Positive (mix w k) := by
  have hu := mix_valid hw hk
  have hb (i : ι) : 0 ≤ p i ∧ p i ≤ 1 := hm i ▸ marginal_bounds hu i
  have hlow (S : Finset ι) (i : ι) : low d (p i) ≤ threshold p d S i := by
    unfold threshold
    split
    · exact (low_bounds hd hd1 (hb i)).2.1
    · exact le_rfl
  have hup (S : Finset ι) {A : Finset ι} {i : ι} (hi : i ∈ A) :
      mass (k S) A ≤ threshold p d S i := by
    have h := mass_anti (hk S).1 (singleton_subset_iff.mpr hi)
    rwa [mass_single, h1] at h
  have hub {A : Finset ι} {i : ι} (hi : i ∈ A) : mass (mix w k) A ≤ p i := by
    rw [← hm]
    exact mass_anti hu.1 (singleton_subset_iff.mpr hi)
  have order (A B : Finset ι) (i j : ι) (hi : i ∈ A) (hj : j ∈ B)
      (hA : ∀ a ∈ A, p i ≤ p a) (hB : ∀ b ∈ B, p j ≤ p b)
      (hle : p i ≤ p j) :
      mass (mix w k) A * mass (mix w k) B ≤ mass (mix w k) (A ∪ B) := by
    refine (mul_le_mul_of_nonneg_left (hub hj) (mass_nonneg hu A)).trans ?_
    have hav := hub hi
    rw [mix_mass] at hav
    rw [mix_mass, mix_mass]
    refine aggregate hd hd1 (hb i) (hb j) hle (hv j) w
      (fun S => mass (k S) A) (fun S => mass (k S) (A ∪ B))
      hw.1 hw.2 ?_ ?_ ?_ hav
    · intro S
      refine mass_lower (hk S).1 (h1 S) (h2 S) ⟨i, hi⟩ ?_
      intro a ha
      exact (low_mono hd hd1 (hb i) (hb a) (hA a ha)).trans (hlow S a)
    · intro S
      refine (hup S hi).trans ?_
      unfold threshold
      split
      · exact le_rfl
      · exact (low_bounds hd hd1 (hb i)).2.1
    · intro S
      refine mass_lower (hk S).1 (h1 S) (h2 S) ⟨i, mem_union_left _ hi⟩ ?_
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact (min_le_left _ _).trans (hup S ha)
      · exact (min_le_right _ _).trans
          ((low_mono hd hd1 (hb j) (hb a) (hB a ha)).trans (hlow S a))
  intro A B
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp only [mass_empty, hu.2, one_mul, empty_union, le_refl]
  rcases B.eq_empty_or_nonempty with rfl | hb'
  · simp only [mass_empty, hu.2, mul_one, union_empty, le_refl]
  obtain ⟨i,hi,hA⟩ := exists_min_image A p ha
  obtain ⟨j,hj,hB⟩ := exists_min_image B p hb'
  rcases le_total (p i) (p j) with hij | hji
  · exact order A B i j hi hj hA hB hij
  rw [mul_comm, union_comm]
  exact order B A j i hj hi hB hA hji

/-- One distribution works for all nonnegative increasing objectives at once.
The variance bound d may be chosen to be the maximum marginal variance. -/
theorem comparison (w : Finset ι → ℝ) (hw : Valid w) (p : ι → ℝ)
    (hm : ∀ i, mass w {i} = p i)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1 / 4) (hv : ∀ i, p i * (1 - p i) ≤ d) :
    ∃ u : Finset ι → ℝ, Valid u ∧ (∀ i, mass u {i} = p i) ∧ Positive u ∧
      ∀ f : Finset ι → ℝ, Monotone f → (∀ T, 0 ≤ f T) →
        (1 - d) * value w f ≤ value u f := by
  have hp (i : ι) : 0 ≤ p i ∧ p i ≤ 1 := hm i ▸ marginal_bounds hw i
  have h (S : Finset ι) := nested (threshold p d S) (by
      intro i
      obtain ⟨hl, hlh, hh, _⟩ := low_bounds hd hd1 (hp i)
      unfold threshold
      split
      · exact ⟨hl.trans hlh, hh⟩
      · exact ⟨hl, hlh.trans hh⟩)
    S (1 - d) ⟨by linarith, sub_le_self _ hd⟩ (by
      intro i hi
      rw [threshold, ite_eq_left hi]
      exact (low_bounds hd hd1 (hp i)).2.2.2)
  let k := fun S => Classical.choose (h S)
  have hs (S : Finset ι) := Classical.choose_spec (h S)
  have hk (S : Finset ι) : Valid (k S) := ⟨(hs S).1, (hs S).2.1⟩
  have h1 (S : Finset ι) := (hs S).2.2.1
  have h2 (S : Finset ι) := (hs S).2.2.2.1
  have hc (S : Finset ι) : 1 - d ≤ mass (k S) S := (hs S).2.2.2.2
  have hu (i : ι) : mass (mix w k) {i} = p i := by
    refine mix_marginal hd hd1 hw hm ?_ i
    intro S j
    rw [mass_single]
    exact h1 S j
  exact ⟨mix w k, mix_valid hw hk, hu, mix_positive hd hd1 hv hw hk hu h1 h2,
    mix_dominates hw hk hc⟩

theorem product_lower {u : Finset ι → ℝ} (hu : Valid u) (hc : Positive u)
    (A : Finset ι) : (∏ i ∈ A, mass u {i}) ≤ mass u A := by
  induction A using Finset.induction_on with
  | empty => simp only [prod_empty, mass_empty, hu.2, le_refl]
  | @insert i A hi ih =>
    rw [prod_insert hi, Finset.insert_eq]
    exact (mul_le_mul_of_nonneg_left ih (mass_nonneg hu {i})).trans (hc {i} A)

/-- In particular, the unrestricted optimum is at most four thirds of the
optimum over distributions with nonnegative pairwise covariances. -/
theorem four_thirds (w : Finset ι → ℝ) (hw : Valid w) (p : ι → ℝ)
    (hm : ∀ i, mass w {i} = p i) :
    ∃ u : Finset ι → ℝ, Valid u ∧ (∀ i, mass u {i} = p i) ∧
      (∀ i j, p i * p j ≤ mass u {i,j}) ∧
      (∀ A, (∏ i ∈ A, p i) ≤ mass u A) ∧ Positive u ∧
      ∀ f : Finset ι → ℝ, Monotone f → (∀ T, 0 ≤ f T) →
        3 * value w f ≤ 4 * value u f := by
  obtain ⟨u,hu,hm',hc,hf⟩ := comparison w hw p hm (1 / 4)
    (by norm_num) le_rfl (fun i => by nlinarith [sq_nonneg (p i - 1 / 2)])
  refine ⟨u,hu,hm',?_,?_,hc,?_⟩
  · intro i j
    simpa only [hm', ← Finset.insert_eq] using hc {i} {j}
  · intro A
    simpa only [hm'] using product_lower hu hc A
  · intro f hmon hn
    linarith only [hf f hmon hn]

#print axioms mix_positive
#print axioms comparison
#print axioms product_lower
#print axioms four_thirds
end PositiveGap
