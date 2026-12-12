import CaptureTrees

/-! Both games start with k distinct voters. Sites and distances are fixed
before the initial choice. Every step quantifies over all legal responses. -/
noncomputable section

namespace ThreeCenters.Fresh

theorem fresh_obstruction (k : ℕ) (hk : 3 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ m e N : ℕ, 0 < m ∧ e+3 = k ∧
      Set.Finite {v : Person | legal m e N v} ∧
      (∀ y, allowed m e y → legal m e N (y,0)) ∧
      (∀ v w, legal m e N v → legal m e N w → (dist m v w = 0 ↔ v = w)) ∧
      (∀ v w, dist m v w = dist m w v) ∧
      (∀ v w u, legal m e N v → legal m e N w → legal m e N u →
        dist m v u ≤ dist m v w + dist m w u) ∧
      (seeds e).card = k ∧ (∀ v ∈ seeds e, legal m e N v) ∧ panel m e (initial e) ∧
      ∀ C, panel m e C → forced m e N A (seeds e) C := by
  obtain ⟨m,e,N,hm,he,hf,hy,hd,hs,ht,hi,hv,hc,p⟩ := fresh_trigger k hk A hA
  exact ⟨m,e,N,hm,he,hf,hy,hd,hs,ht,hi,hv,hc,fun C h => (p C h).force h⟩

end ThreeCenters.Fresh

namespace FiveCenters.Padded

theorem target_obstruction (k : ℕ) (hk : 5 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ t m H : ℕ, 5 + t = k ∧ 0 < m ∧
      Set.Finite {p : Person t | legal m H p} ∧
      (∀ y : Base t, site m y → legal m H (root y)) ∧
      (initial t).length = k ∧ (initial t).Nodup ∧
      (∀ p ∈ initial t, legal m H p) ∧
      (∀ p q : Person t, dist m p q = 0 ↔ p = q) ∧
      (∀ p q : Person t, dist m p q = dist m q p) ∧
      (∀ p q r : Person t, legal m H p → legal m H q → legal m H r →
        dist m p r ≤ dist m p q + dist m q r) ∧
      panel m (embed t seeds.toFinset) ∧
      ∀ E, panel m E → forced t m H A (initial t) E := by
  obtain ⟨t,m,H,he,hm,hf,hy,hi,nd,hp,hz,hs,ht,p⟩ := target_trigger k hk A hA
  exact ⟨t,m,H,he,hm,hf,hy,hi,nd,hp,hz,hs,ht,start_panel m t,
    fun E h => force_target (p E) h⟩

end FiveCenters.Padded

#print axioms ThreeCenters.Fresh.fresh_obstruction
#print axioms FiveCenters.Padded.target_obstruction
