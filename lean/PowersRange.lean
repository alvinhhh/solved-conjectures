import PowersMode
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace PowerLaw

open Set Filter Real
open scoped Topology

variable {V G H : ℝ → ℝ}

theorem restrict_turn (hv : StrictMono V) (he : ∀ t, G (V t) = H t)
    (ht : OneTurn id G) : OneTurn V H := by
  intro a b c d e f ab bc cd de ef bad
  have q := ht (hv ab) (hv bc) (hv.monotone cd) (hv de) (hv ef)
  simp only [chord, id_eq, he] at q
  exact q bad

/-- Extend the one-turn property to empty tails outside the image of V.
The two endpoint limits avoid any assumption of bounded support or atomlessness. -/
theorem extend_turn (hv : StrictMono V) (cv : Continuous V) (mg : Monotone G)
    (g0 : ∀ x, 0 ≤ G x) (g1 : ∀ x, G x ≤ 1)
    (bot : Tendsto H atBot (𝓝 0)) (top : Tendsto H atTop (𝓝 1))
    (he : ∀ t, G (V t) = H t) (ht : OneTurn V H) : OneTurn id G := by
  intro a b c d e f ab bc cd de ef bad
  by_contra! good
  let k := chord id G b c
  let l := chord id G d e
  have kn : 0 ≤ k := div_nonneg (sub_nonneg.mpr (mg bc.le)) (sub_pos.mpr bc).le
  have ln : 0 ≤ l := div_nonneg (sub_nonneg.mpr (mg de.le)) (sub_pos.mpr de).le
  have ka : k*(b-a) < G b - G a := (lt_div_iff₀ (sub_pos.mpr ab)).mp bad
  have lf : l*(f-e) < G f - G e := (lt_div_iff₀ (sub_pos.mpr ef)).mp good
  obtain ⟨p, hp⟩ := (bot.eventually (eventually_lt_nhds
    (show (0:ℝ) < G b-k*(b-a) by linarith [g0 a]))).exists
  obtain ⟨q, hq⟩ := (top.eventually (eventually_gt_nhds
    (show G e+l*(f-e) < 1 by linarith [g1 f]))).exists
  rw [← he] at hp hq
  have pb : V p < b := by
    by_contra! no
    linarith [mg no, mul_nonneg kn (sub_pos.mpr ab).le]
  have eq' : e < V q := by
    by_contra! no
    linarith [mg no, mul_nonneg ln (sub_pos.mpr ef).le]
  let A := max a (V p)
  let F := min f (V q)
  have a₁ : A < b := max_lt ab pb
  have f₁ : e < F := lt_min ef eq'
  have ka' : k < chord id G A b := by
    apply (lt_div_iff₀ (sub_pos.mpr a₁)).mpr
    dsimp [A]
    rcases le_total a (V p) with h|h
    · rw [max_eq_right h]
      linarith [mul_le_mul_of_nonneg_left h kn]
    · rw [max_eq_left h]
      exact ka
  have lf' : l < chord id G e F := by
    apply (lt_div_iff₀ (sub_pos.mpr f₁)).mpr
    dsimp [F]
    rcases le_total f (V q) with h|h
    · rw [min_eq_left h]
      exact lf
    · rw [min_eq_right h]
      linarith [mul_le_mul_of_nonneg_left h ln]
  have inside := intermediate_value_univ p q cv
  have pa : V p ≤ A := le_max_right _ _
  have fq : F ≤ V q := min_le_right _ _
  obtain ⟨u, hu⟩ := inside (show A ∈ Icc (V p) (V q) from ⟨pa, by linarith⟩)
  obtain ⟨v, hv'⟩ := inside (show b ∈ Icc (V p) (V q) from ⟨pb.le, by linarith⟩)
  obtain ⟨w, hw⟩ := inside (show c ∈ Icc (V p) (V q) from ⟨by linarith, by linarith⟩)
  obtain ⟨x, hx⟩ := inside (show d ∈ Icc (V p) (V q) from ⟨by linarith, by linarith⟩)
  obtain ⟨y, hy⟩ := inside (show e ∈ Icc (V p) (V q) from ⟨by linarith, eq'.le⟩)
  obtain ⟨z, hz⟩ := inside (show F ∈ Icc (V p) (V q) from ⟨by linarith, fq⟩)
  have t := ht (a:=u) (b:=v) (c:=w) (d:=x) (e:=y) (f:=z)
    (hv.lt_iff_lt.mp (by rw [hu, hv']; exact a₁)) (hv.lt_iff_lt.mp (by rw [hv', hw]; exact bc))
    (hv.le_iff_le.mp (by rw [hw, hx]; exact cd)) (hv.lt_iff_lt.mp (by rw [hx, hy]; exact de))
    (hv.lt_iff_lt.mp (by rw [hy, hz]; exact f₁))
  simp only [chord, ← he, hu, hv', hw, hx, hy, hz] at t
  exact lf'.not_ge (t ka')


end PowerLaw

#print axioms PowerLaw.restrict_turn
#print axioms PowerLaw.extend_turn
