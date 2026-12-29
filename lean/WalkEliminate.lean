import WalkRepresentation

/-! Eliminate both internal vertices on each three-edge path. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset

variable {α : Type*} [DecidableEq α] {G F : Graph α} {p : α → α → α}
  {m : ℕ} {x z t u v : α}

def lap (G : Graph α) (f : α → ℝ) (x : α) : ℝ :=
  ∑ z ∈ G.N x, (f x - f z)

theorem lap_mean (hc : G.Connected) (ht : t ∈ G.V) (hx : x ∈ G.V) :
    G.lap (fun w => G.mean w t) x =
      (G.D x : ℝ) - (if x = t then (G.mass G.V : ℝ) else 0) := by
  have hs : G.Solution t (fun w => G.mean w t) := mean_hits hc t ht
  by_cases h : x = t
  · subst x
    have ht0 : G.mean t t = 0 := hs.1
    rw [ite_eq_left rfl, lap, sum_sub_distrib, ht0, sum_const_zero, ← G.target_sum ht hs]
    ring
  · have he := hs.2 x hx h
    rw [drift, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at he
    rw [ite_eq_right h, sub_zero]
    exact sub_eq_zero.mp he

theorem lap_mean_mass (hc : G.Connected) (hm : G.mass G.V = 2 * m)
    (ht : t ∈ G.V) (hx : x ∈ G.V) :
    G.lap (fun w => G.mean w t) x =
      (G.D x : ℝ) - (if x = t then 2 * (m : ℝ) else 0) := by
  rw [lap_mean hc ht hx, hm, Nat.cast_mul, Nat.cast_ofNat]

namespace ThreeSubdivision

private theorem internal_step (σ : ThreeSubdivision G F p) (hc : G.Connected)
    (hm : G.mass G.V = 2 * m) (ht : t ∈ G.V) (hz : z ∈ F.N x) :
    (G.mean (p x z) t - G.mean x t) + (G.mean (p x z) t - G.mean (p z x) t) =
      2 - (if p x z = t then 2 * (m : ℝ) else 0) := by
  have he := lap_mean_mass hc hm ht (G.sub x (σ.incident x z hz))
  have hne : x ∉ ({p z x} : Finset α) := by
    intro h
    exact σ.interior z x (F.flip hz) ((mem_singleton.mp h) ▸ F.sub z (F.flip hz))
  rw [lap, σ.neighbors x z hz, sum_insert hne, sum_singleton, σ.degree x z hz,
    Nat.cast_ofNat] at he
  exact he

theorem mean_internal (σ : ThreeSubdivision G F p) (hc : G.Connected)
    (hm : G.mass G.V = 2 * m) (ht : t ∈ G.V) (hz : z ∈ F.N x) :
    G.mean (p x z) t = (2 * G.mean x t + G.mean z t) / 3 + 2 -
      (if p x z = t then 4 * (m : ℝ) / 3 else 0) -
      (if p z x = t then 2 * (m : ℝ) / 3 else 0) := by
  have ha := σ.internal_step hc hm ht hz
  have hb := σ.internal_step hc hm ht (F.flip hz)
  split_ifs at ha hb ⊢ <;> linarith only [ha, hb]

private theorem lap_restrict (σ : ThreeSubdivision G F p) (hc : G.Connected)
    (hm : G.mass G.V = 2 * m) (ht : t ∈ G.V) (hx : x ∈ F.V) :
    F.lap (fun w => G.mean w t) x =
      9 * (F.D x : ℝ) - 3 * (if x = t then 2 * (m : ℝ) else 0) -
      (∑ z ∈ F.N x, if p x z = t then 4 * (m : ℝ) else 0) -
      (∑ z ∈ F.N x, if p z x = t then 2 * (m : ℝ) else 0) := by
  have hi : Set.InjOn (p x) ↑(F.N x) := by
    intro a ha b hb e
    exact (σ.injective x a x b ha hb e).2
  have he := lap_mean_mass hc hm ht (σ.branches hx)
  rw [lap, D, σ.branch_neighbors x hx, card_image_of_injOn hi, sum_image hi] at he
  unfold lap
  calc
    _ = ∑ z ∈ F.N x, (3 * (G.mean x t - G.mean (p x z) t) + 6 -
          (if p x z = t then 4 * (m : ℝ) else 0) -
          (if p z x = t then 2 * (m : ℝ) else 0)) := by
      refine sum_congr rfl ?_
      intro z hz
      rw [σ.mean_internal hc hm ht hz]
      split_ifs <;> ring
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, he, D]
      ring

theorem lap_mean_branch (σ : ThreeSubdivision G F p) (hc : G.Connected)
    (hm : G.mass G.V = 2 * m) (ht : t ∈ F.V) (hx : x ∈ F.V) :
    F.lap (fun w => G.mean w t) x =
      9 * (F.D x : ℝ) - (if x = t then 6 * (m : ℝ) else 0) := by
  have ha : (∑ z ∈ F.N x, if p x z = t then 4 * (m : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    intro h
    exact σ.interior x z hz (h.symm ▸ ht)
  have hb : (∑ z ∈ F.N x, if p z x = t then 2 * (m : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    intro h
    exact σ.interior z x (F.flip hz) (h.symm ▸ ht)
  rw [σ.lap_restrict hc hm (σ.branches ht) hx, ha, hb]
  split_ifs <;> ring

private theorem sum_endpoint {q : α → Prop} [DecidablePred q] (hv : v ∈ F.N u)
    (hq : ∀ z ∈ F.N x, q z ↔ x = u ∧ z = v) (c : ℝ) :
    (∑ z ∈ F.N x, if q z then c else 0) = if x = u then c else 0 := by
  by_cases h : x = u
  · subst x
    rw [ite_eq_left rfl]
    calc
      _ = ∑ z ∈ F.N u, if z = v then c else 0 := by
        refine sum_congr rfl ?_
        intro z hz
        have hiff : q z ↔ z = v :=
          ⟨fun e => ((hq z hz).mp e).2, fun e => (hq z hz).mpr ⟨rfl, e⟩⟩
        simp only [hiff]
      _ = c := by rw [sum_ite_eq', ite_eq_left hv]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun z hz => ite_eq_right ?_
    exact fun e => h ((hq z hz).mp e).1

theorem lap_mean_internal (σ : ThreeSubdivision G F p) (hc : G.Connected)
    (hm : G.mass G.V = 2 * m) (hv : v ∈ F.N u) (hx : x ∈ F.V) :
    F.lap (fun w => G.mean w (p u v)) x = 9 * (F.D x : ℝ) -
      (if x = u then 4 * (m : ℝ) else 0) - (if x = v then 2 * (m : ℝ) else 0) := by
  have hne : x ≠ p u v := fun h => σ.interior u v hv (h ▸ hx)
  rw [σ.lap_restrict hc hm (G.sub u (σ.incident u v hv)) hx, ite_eq_right hne, mul_zero,
    sub_zero]
  have ha : ∀ z ∈ F.N x, p x z = p u v ↔ x = u ∧ z = v := by
    intro z hz
    exact ⟨σ.injective x z u v hz hv, fun ⟨h, k⟩ => by rw [h, k]⟩
  have hb : ∀ z ∈ F.N x, p z x = p u v ↔ x = v ∧ z = u := by
    intro z hz
    exact ⟨fun e => (σ.injective z x u v (F.flip hz) hv e).symm,
      fun ⟨h, k⟩ => by rw [h, k]⟩
  rw [sum_endpoint (q := fun z => p x z = p u v) hv ha,
      sum_endpoint (q := fun z => p z x = p u v) (F.flip hv) hb]

end ThreeSubdivision
end WalkExtrema.Graph
