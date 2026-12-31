import GaussianTail
import DispersiveMove
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace GaussianReversal

/-- Neither convergence need be uniform. -/
theorem two_limits (m : ℕ) (r₀ : ℝ) (S : ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ → ℝ)
    (ha : ∀ t, 0 < t → Tendsto (fun a => S a t) atTop (𝓝 (GaussianTail.ratio m t)))
    (hr : ∀ a, 0 < a → ∀ t, 0 < t →
      Tendsto (fun r => R a r t / a) (𝓝[>] r₀) (𝓝 (S a t))) :
    ∃ t u : ℝ, 0 < t ∧ t < u ∧
      ∀ᶠ a in atTop, ∀ᶠ r in 𝓝[>] r₀, R a r t < R a r u := by
  obtain ⟨t, u, ht, htu, h⟩ := GaussianTail.exists_ratio_increase m
  have hu := ht.trans htu
  refine ⟨t, u, ht, htu, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), (ha t ht).eventually_lt (ha u hu) h]
    with a hpos has
  filter_upwards [(hr a hpos t ht).eventually_lt (hr a hpos u hu) has] with r hlt
  exact (div_lt_div_iff_of_pos_right hpos).mp hlt

/-- Conditional transfer theorem. F and Q are the distribution and quantile
families. B and R give the density and the speed at x(a,t). -/
theorem reversal (m : ℕ) {r₀ b : ℝ} (hb : r₀ < b) (hb' : b ≤ 1)
    (F Q B R : ℝ → ℝ → ℝ → ℝ) (x S : ℝ → ℝ → ℝ)
    (ha : ∀ t, 0 < t → Tendsto (fun a => S a t) atTop (𝓝 (GaussianTail.ratio m t)))
    (hr : ∀ a, 0 < a → ∀ t, 0 < t →
      Tendsto (fun r => R a r t / a) (𝓝[>] r₀) (𝓝 (S a t)))
    (hx : ∀ a, 0 < a → StrictMono (x a))
    (hf : ∀ a, 0 < a → ∀ r ∈ Ioo r₀ 1, StrictMono (F a r) ∧
      (∀ y, F a r y ∈ Ioo 0 1) ∧ ∀ p ∈ Ioo 0 1, F a r (Q a r p) = p)
    (hd : ∀ a, 0 < a → ∀ r ∈ Ioo r₀ 1, ∀ t, 0 < t → ∀ c : ℝ,
      0 < B a r t ∧ HasDerivAt (fun h => F a (r + h) (x a t - c * h))
        (B a r t * (R a r t - c)) 0) :
    ∀ᶠ a in atTop, ∃ r s p q : ℝ, r₀ < r ∧ r < s ∧ s < b ∧
      0 < p ∧ p < q ∧ q < 1 ∧ Q a s q - Q a s p < Q a r q - Q a r p := by
  obtain ⟨t, u, ht, htu, he⟩ := two_limits m r₀ S R ha hr
  filter_upwards [eventually_gt_atTop (0 : ℝ), he] with a hpos he'
  have near : ∀ᶠ r in 𝓝[>] r₀, r < b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
  obtain ⟨r, hspeed, hrb, hr₀⟩ := (he'.and (near.and eventually_mem_nhdsWithin)).exists
  change r₀ < r at hr₀
  have hrI : r ∈ Ioo r₀ 1 := ⟨hr₀, hrb.trans_le hb'⟩
  obtain ⟨c, htc, hcu⟩ := exists_between hspeed
  obtain ⟨hbt, hdt⟩ := hd a hpos r hrI t ht c
  obtain ⟨hbu, hdu⟩ := hd a hpos r hrI u (ht.trans htu) c
  obtain ⟨hmono, hint, _⟩ := hf a hpos r hrI
  have hreg : ∀ᶠ h in 𝓝[≥] (0 : ℝ), Monotone (F a (r + h)) ∧
      ∀ p ∈ Ioo 0 1, F a (r + h) (Q a (r + h) p) = p := by
    have hsmall : ∀ᶠ h in 𝓝[≥] (0 : ℝ), h < b - r :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hrb))
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with h hh (hh' : 0 ≤ h)
    have hinside : r + h ∈ Ioo r₀ 1 := ⟨by linarith, by linarith⟩
    exact ⟨(hf a hpos _ hinside).1.monotone, (hf a hpos _ hinside).2.2⟩
  obtain ⟨hpq, hshrink⟩ := DispersiveMove.quantile_gap_shrinks (F a) (Q a)
    (hx a hpos htu) (hint _) (hint _) hmono hreg hdt hdu
    (mul_neg_of_pos_of_neg hbt (sub_neg.mpr htc)) (mul_pos hbu (sub_pos.mpr hcu))
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < b - r :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hrb))
  obtain ⟨h, hs, hh, hh'⟩ := (hshrink.and (hsmall.and eventually_mem_nhdsWithin)).exists
  change 0 < h at hh'
  exact ⟨r, r + h, F a r (x a t), F a r (x a u), hr₀, by linarith, by linarith,
    (hint _).1, hpq, (hint _).2, hs⟩

end GaussianReversal
