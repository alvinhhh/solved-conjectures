import KZFace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Ring.Rat

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth

open Filter Topology
variable {q : ℕ} [NeZero q] {f : ZMod q → ℝ}

private def perturb (p : ℝ →ₗ[ℚ] ℚ) (t x : ℝ) : ℝ := x + t * (x - p x)

private theorem eventual_sign (p : ℝ →ₗ[ℚ] ℚ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ perturb p t x := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    simp [perturb]
  have hc : Continuous (fun t => perturb p t x) := by unfold perturb; fun_prop
  have hpos : 0 < perturb p 0 x := by simpa [perturb] using hp
  exact (hc.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ h => h.le

private theorem near (p : ℝ →ₗ[ℚ] ℚ) (hp : p 1 = 1) (hf : f ∈ poly q) :
    ∀ᶠ t : ℝ in 𝓝 0, (fun i => perturb p t (f i)) ∈ poly q := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ perturb p t (f i) :=
    eventually_all.mpr fun i => eventual_sign p (hf.1 i).1
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ perturb p t (f i + f j - f (i+j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventual_sign p (sub_nonneg.mpr ((subadditive_iff hf.2.2.1).mp hf.2.2.2 i j))
  filter_upwards [h1,h2] with t ht hu
  have sym (i : ZMod q) : perturb p t (f i) + perturb p t (f (1-i)) = 1 := by
    have he := hf.2.2.1 i
    have hr : p (f i) + p (f (1-i)) = 1 := by rw [← map_add, he, hp]
    have hr' : (p (f i) : ℝ) + p (f (1-i)) = 1 := by exact_mod_cast hr
    unfold perturb
    linear_combination (1+t) * he - t * hr'
  refine ⟨fun i => ⟨ht i,?_⟩,?_,sym,(subadditive_iff (f := fun i => perturb p t (f i)) sym).mpr ?_⟩
  · dsimp only
    linarith only [sym i,ht (1-i)]
  · simp [perturb,hf.2.1]
  · intro i j
    have h := hu i j
    dsimp only [perturb] at h ⊢
    rw [map_sub,map_add,Rat.cast_sub,Rat.cast_add] at h
    linarith only [h]

/-- A rational linear functional fixing 1 preserves every active rational constraint.
Small perturbations in both directions force it to fix all vertex coordinates. -/
theorem rational_vertex (h : f ∈ (poly q).extremePoints ℝ) :
    ∃ r : ZMod q → ℚ, ∀ i, f i = r i := by
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (near p hp h.1)
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hp' := he (y:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hε)
  have hm' := he (y:=-t) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; exact half_lt_self hε)
  have eq := h.2 hp' hm' ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, perturb]
    ring⟩
  refine ⟨fun i => p (f i),fun i => ?_⟩
  have hfix : perturb p t (f i) = f i := congrFun eq i
  have hz : t * (f i - p (f i)) = 0 := by unfold perturb at hfix; linarith only [hfix]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht.ne')

theorem clears_vertex (h : f ∈ (poly q).extremePoints ℝ) : ∃ D, Clears D f := by
  obtain ⟨r,hr⟩ := rational_vertex h
  let D := ∏ i, (r i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (r i).den_pos),fun i => ?_⟩
  have hd : (r i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := hd
  refine ⟨(k : ℤ) * (r i).num,?_⟩
  rw [hk,hr]
  have hc : ((r i).den : ℝ) * (r i) = (r i).num := by exact_mod_cast (r i).den_mul_eq_num
  push_cast
  rw [← hc]
  ring

end CyclicGrowth

#print axioms CyclicGrowth.rational_vertex
#print axioms CyclicGrowth.clears_vertex
