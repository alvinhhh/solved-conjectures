import WalkResidual

/-! A finite certificate expressed entirely in powers of a lazy transition matrix. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {F : Graph α} {x y : α} {k : ℕ} {M ε : ℝ}

/-- Row distance at the terminal time and two truncated potential bounds. -/
structure Mix7 (F : Graph α) (k : ℕ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε ≤ 1/25
  terminal : ∀ x ∈ F.V, ∀ y ∈ F.V, F.distance7 k x y ≤ ε
  upper : ∀ x ∈ F.V, ∀ y ∈ F.V, F.visits7 k y y - F.visits7 k x y ≤ 12/5+ε
  edge : ∀ u v, v ∈ F.N u → 2-ε ≤ F.visits7 k v v - F.visits7 k u v

namespace Mix7

theorem from_visits (he : 0 ≤ ε) (hs : ε ≤ 1/25)
    (hd : ∀ x ∈ F.V, ∀ y ∈ F.V, F.distance7 k x y ≤ ε)
    (hr : ∀ y ∈ F.V, |F.visits7 k y y - 12/5| ≤ ε/2)
    (ha : ∀ u v, v ∈ F.N u → F.visits7 k u v ≤ 2/5+ε/2) :
    F.Mix7 k ε := by
  refine ⟨he,hs,hd,?_,?_⟩
  · intro x _ y hy
    linarith only [he,(abs_le.mp (hr y hy)).2,F.visits7_nonneg k x y]
  · intro u v hv
    linarith only [(abs_le.mp (hr v (F.sub u hv))).1,ha u v hv]

lemma upper_aux (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected)
    (hu : F.Within F.mean M) (hx : x ∈ F.V) (hy : y ∈ F.V) :
    F.mean x y ≤ 6*(F.V.card:ℝ)/5 + ε * ((F.V.card:ℝ)+M)/2 := by
  have h1 := (abs_le.mp (h.green_error hc hx hy hu (e.terminal x hx y hy))).2
  have h2 := mul_le_mul_of_nonneg_left (e.upper x hx y hy)
    (show 0 ≤ (F.V.card:ℝ)/2 by positivity)
  linarith only [h1,h2]

theorem rough (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected) :
    F.Within F.mean (5*(F.V.card:ℝ)/4) := by
  intro x hx y hy
  obtain ⟨M,hu,u,hu',v,hv,he⟩ := peak_exists (G := F) ⟨x,hx⟩
  have h1 := e.upper_aux h hc hu hu' hv
  have hM : 0 ≤ M := (hc.mean_nonneg hu' hv).trans he.le
  have h2 := mul_le_mul_of_nonneg_right e.small
    (show 0 ≤ (F.V.card:ℝ)+M by positivity)
  linarith only [h1,h2,he,hu x hx y hy,Nat.cast_nonneg (α := ℝ) F.V.card]

theorem upper_hit (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected) :
    F.Within F.mean (6*(F.V.card:ℝ)/5 + 9*ε*(F.V.card:ℝ)/8) := by
  intro x hx y hy
  linarith only [e.upper_aux h hc (e.rough h hc) hx hy]

theorem adjacent_hit (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected)
    (hy : y ∈ F.N x) : (F.V.card:ℝ) - 9*ε*(F.V.card:ℝ)/8 ≤ F.mean x y := by
  have hx := F.mem_of_adj hy
  have hy' := F.sub x hy
  have h1 := (abs_le.mp (h.green_error hc hx hy' (e.rough h hc)
    (e.terminal x hx y hy'))).1
  have h2 := mul_le_mul_of_nonneg_left (e.edge x y hy)
    (show 0 ≤ (F.V.card:ℝ)/2 by positivity)
  linarith only [h1,h2]

theorem commute_hit (e : F.Mix7 k ε) (h : F.Seven) (hc : F.Connected) :
    F.Commutes (2*(F.V.card:ℝ) - 9*ε*(F.V.card:ℝ)/4) := by
  intro x y hy
  linarith only [e.adjacent_hit h hc hy,e.adjacent_hit h hc (F.flip hy)]

end Mix7
end WalkExtrema.Graph
