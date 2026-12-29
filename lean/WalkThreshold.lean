import WalkRigidity
import WalkLeafBound

/-! Sharp sufficient edge density and the equality case. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {m k : ℕ} {H : α → α → ℝ}

/-- A graph satisfying the upper bound has a leaf or meets the density threshold. -/
theorem leaf_or_dense (hc : G.Connected) (hn : 2 ≤ G.V.card) (hm : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (e : G.Hits H) (hw : G.Within H (2*(m:ℝ)+1)) :
    (∃ y ∈ G.V, G.D y = 1) ∨
    (21*G.V.card ≤ 16*m ∧ (21*G.V.card = 16*m → G.RegularRuns)) := by
  by_cases h : ∃ y ∈ G.V, G.D y = 1
  · exact Or.inl h
  have hd : ∀ v ∈ G.V, 2 ≤ G.D v := by
    intro v hv
    have h1 := hc.nonisolated hn hv
    have hne : G.D v ≠ 1 := fun he => h ⟨v,hv,he⟩
    omega
  obtain ⟨q,c⟩ := calibrated_of_bound hd hm hl e hw
  have hq := c.density
  exact Or.inr ⟨by omega,fun he => c.rigidity (by omega)⟩

/-- The strict side of the transition. -/
theorem threshold_minimum (hc : G.Connected)
    (hm : G.mass G.V = 2*m) (hl : 12000000 ≤ m)
    (hk : 1 ≤ k) (hr : G.V.card+k=m+1) (ht : 16*(k-1) < 5*G.V.card) :
    (∃ x ∈ G.V, ∃ y ∈ G.V, 2*(m:ℝ)+1 ≤ G.mean x y) ∧
    (G.Peak (2*(m:ℝ)+1) ↔ ∃ c, G.MatchedStar c) := by
  have hn : 4 ≤ G.V.card := by omega
  have hh : 2 ≤ G.V.card := by omega
  have hd : G.V.card ≤ m := by omega
  have e := mean_hits hc
  have lower : ∃ x ∈ G.V, ∃ y ∈ G.V, 2*(m:ℝ)+1 ≤ G.mean x y := by
    by_contra h
    have hw : ∀ x ∈ G.V, ∀ y ∈ G.V, G.mean x y < 2*(m:ℝ)+1 :=
      fun x hx y hy => lt_of_not_ge fun he => h ⟨x,hx,y,hy,he⟩
    obtain ⟨q,c⟩ := calibrated_of_bound (e.no_leaves hm hd hc hh hw) hm hl e
      (fun x hx y hy => (hw x hx y hy).le)
    have hq := c.density
    omega
  refine ⟨lower,?_,?_⟩
  · intro hp
    rcases leaf_or_dense hc hh hm hl e hp.1 with ⟨y,hy,hy'⟩ | ⟨h,_⟩
    · obtain ⟨c,he⟩ := card_eq_one.mp hy'
      exact ⟨c,e.leaf_matching hm hd hc hh hy he (fun _ hx => hp.1 _ hx y hy)⟩
    · omega
  · rintro ⟨c,hc'⟩
    have hw : G.Within G.mean (2*(m:ℝ)+1) :=
      fun _ hx _ hy => (hc'.pair_values hm hn e hx hy).1
    obtain ⟨x,hx,y,hy,hlow⟩ := lower
    exact ⟨hw,x,hx,y,hy,le_antisymm (hw x hx y hy) hlow⟩

theorem threshold_value (n m k : ℕ) (hk : 1 ≤ k) (hr : n+k=m+1)
    (hl : 12000000 ≤ m) (ht : 16*(k-1) < 5*n) :
    IsLeast (Values n m) (2*(m:ℝ)+1) := by
  constructor
  · obtain ⟨F,c,hc,hn,hm,hp⟩ := exists_trimmed_star n m k hk hr (by omega)
    exact ⟨F,hc,hn,hm,(threshold_minimum hc hm hl hk (by omega) (by omega)).2.mpr ⟨c,hp⟩⟩
  · rintro a ⟨F,hc,hn,hm,hp⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := (threshold_minimum hc hm hl hk (by omega) (by omega)).1
    exact hxy.trans (hp.1 x hx y hy)

/-- At equality a graph improving on the star value has only degree-two
and degree-seven vertices, with precisely two vertices inside every run. -/
theorem boundary_signature (hc : G.Connected) (hm : G.mass G.V = 2*m)
    (hl : 12000000 ≤ m) (ht : 21*G.V.card = 16*m)
    (hw : ∀ x ∈ G.V, ∀ y ∈ G.V, G.mean x y < 2*(m:ℝ)+1) :
    G.RegularRuns := by
  have e := mean_hits hc
  obtain ⟨q,c⟩ := calibrated_of_bound (e.no_leaves hm (by omega) hc (by omega) hw)
    hm hl e (fun x hx y hy => (hw x hx y hy).le)
  exact c.rigidity (by omega)

end WalkExtrema.Graph
