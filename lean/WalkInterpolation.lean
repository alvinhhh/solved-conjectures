import WalkEliminate
import WalkVolume

/-! Exact hitting times on a three-edge subdivision of any connected graph. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G F : Graph α} {p : α → α → α}
  {m : ℕ} {x u v y : α}

omit [DecidableEq α] in
lemma drift_lap (G : Graph α) (f : α → ℝ) (x : α) :
    G.drift f x = G.lap f x - G.D x := by
  rw [drift,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

omit [DecidableEq α] in
lemma lap_mix (G : Graph α) (f g : α → ℝ) (a b : ℝ) (x : α) :
    G.lap (fun v => a*f v+b*g v) x = a*G.lap f x + b*G.lap g x := by
  rw [lap,lap,lap,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

omit [DecidableEq α] in
lemma lap_pin {f g : α → ℝ} (hc : G.Connected) (hy : y ∈ G.V)
    (he : ∀ z ∈ G.V, G.lap f z = G.lap g z) (hx : x ∈ G.V) :
    f x - f y = g x - g y := by
  have he' (z : α) (hz : z ∈ G.V) :
      G.drift (fun i => f i - f y) z = G.drift (fun i => g i - g y) z := by
    rw [drift_shift,drift_shift,drift_lap,drift_lap,he z hz]
  exact le_antisymm
    (comparison hy (hc y hy) (show f y - f y ≤ g y - g y by simp)
      (f := fun i => f i - f y) (g := fun i => g i - g y)
      (fun z hz _ => (he' z hz).le) x hx)
    (comparison hy (hc y hy) (show g y - g y ≤ f y - f y by simp)
      (f := fun i => g i - g y) (g := fun i => f i - f y)
      (fun z hz _ => (he' z hz).ge) x hx)

namespace ThreeSubdivision

lemma mass_relation (σ : G.ThreeSubdivision F p) (hm : G.mass G.V = 2*m) :
    3*(F.mass F.V:ℝ) = 2*(m:ℝ) := by
  exact_mod_cast σ.volume.symm.trans hm

theorem hit_branch (σ : G.ThreeSubdivision F p) (hf : F.Connected)
    (hm : G.mass G.V = 2*m) (hx : x ∈ F.V) (hy : y ∈ F.V) :
    G.mean x y = 9*F.mean x y := by
  have hc := σ.connected hf
  have he (z : α) (hz : z ∈ F.V) :
      F.lap (fun i => G.mean i y) z =
      F.lap (fun i => 6*F.mean i y + 3*F.mean i y) z := by
    rw [σ.lap_mean_branch hc hm hy hz,
      lap_mix F (fun i => F.mean i y) (fun i => F.mean i y),lap_mean hf hy hz]
    split_ifs <;> linarith only [σ.mass_relation hm]
  have ht := lap_pin hf hy he hx
  have h1 : G.mean y y = 0 := (mean_hits hc y (σ.branches hy)).1
  have h2 : F.mean y y = 0 := (mean_hits hf y hy).1
  linarith only [ht,h1,h2]

theorem hit_port (σ : G.ThreeSubdivision F p) (hf : F.Connected)
    (hm : G.mass G.V = 2*m) (hx : x ∈ F.V) (hv : v ∈ F.N u) :
    G.mean x (p u v) = 6*F.mean x u + 3*F.mean x v +
      4*(m:ℝ)/3 - 2 - 2*(F.mean u v + F.mean v u) := by
  have hc := σ.connected hf
  have hu := F.mem_of_adj hv
  have hv' := F.sub u hv
  have ha := G.sub u (σ.incident u v hv)
  have he (z : α) (hz : z ∈ F.V) :
      F.lap (fun i => G.mean i (p u v)) z =
      F.lap (fun i => 6*F.mean i u + 3*F.mean i v) z := by
    rw [σ.lap_mean_internal hc hm hv hz,
      lap_mix F (fun i => F.mean i u) (fun i => F.mean i v),
      lap_mean hf hu hz,lap_mean hf hv' hz]
    split_ifs <;> linarith only [σ.mass_relation hm]
  have h1 : G.mean (p u v) (p u v) = 0 := (mean_hits hc _ ha).1
  have h2 : F.mean u u = 0 := (mean_hits hf _ hu).1
  have h3 : F.mean v v = 0 := (mean_hits hf _ hv').1
  have hne : p v u ≠ p u v := fun h =>
    F.adj_ne hv (σ.injective u v v u hv (F.flip hv) h.symm).1
  have h0 := σ.mean_internal hc hm ha hv
  rw [ite_eq_left rfl,ite_eq_right hne] at h0
  linarith only [h0,h1,h2,h3,lap_pin hf hu he hx,lap_pin hf hu he hv']

end ThreeSubdivision
end WalkExtrema.Graph
