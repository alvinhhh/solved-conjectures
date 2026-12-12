import GlueBounds
import GlueDefs

/-!
For sufficiently large parameters the two initial factors retain all the fibres
needed to decide whether the gluing attains the maximum-gap density bound.
This argument uses every factorization in the glued monoid directly.
-/
namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y n D E d : ℕ} {S T : Set ℕ}

theorem Two.gap (ht : Two S) : ∃ d, Gap S d := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := ht
  have he : ∃ z, z ∈ S ∧ a < z := ⟨b, hb, hab⟩
  obtain ⟨hc, hac⟩ := Nat.find_spec he
  refine ⟨Nat.find he - a, a, ha, ?_, by omega, ?_⟩
  · rwa [Nat.add_sub_of_le hac.le]
  · intro t hmem hat
    rw [Nat.add_sub_of_le hac.le]
    exact Nat.find_min' he ⟨hmem, hat⟩

theorem Sep.le_gap (hs : Sep S E) (hg : Gap S d) : E ≤ d := by
  obtain ⟨p, hp, hpd, hd, _⟩ := hg
  have := hs p hp _ hpd (by omega)
  omega

theorem Sep.pull (hs : Sep T E) (r : ℕ) (h : ∀ a ∈ S, r+a ∈ T) : Sep S E := by
  intro a ha b hb hab
  have := hs _ (h a ha) _ (h b hb) (by omega)
  omega

theorem Gap.two (hg : Gap S d) : Two S := by
  obtain ⟨p, hp, hpd, hd, _⟩ := hg
  exact ⟨p, hp, _, hpd, by omega⟩

theorem Bounds.mono (h : Bounds A D) (hDE : D ≤ E) : Bounds A E :=
  fun n d hd => Nat.le_trans (h n d hd) hDE

theorem Witness.le_bound (hw : Witness A E) (hb : Bounds A D) : E ≤ D := by
  obtain ⟨n, hn, hs⟩ := hw
  obtain ⟨d, hd⟩ := hn.gap
  exact Nat.le_trans (hs.le_gap hd) (hb n d hd)

/-- A separated nontrivial sumset has a separated nontrivial summand. -/
private theorem sum_witness (ht : Two (plus S T)) (hs : Sep (plus S T) E) :
    (Two S ∧ Sep S E) ∨ (Two T ∧ Sep T E) := by
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, hlt⟩ := ht
  by_cases h : a < c
  · left
    exact ⟨⟨a, ha, c, hc, h⟩, hs.pull b (fun s hz => ⟨s, hz, b, hb, Nat.add_comm _ _⟩)⟩
  · right
    exact ⟨⟨b, hb, d, hd, by omega⟩, hs.pull a (fun t hz => ⟨a, ha, t, hz, rfl⟩)⟩

/-- The two properties of a factor used at a large gluing parameter. -/
private def Ready (A : AddSubmonoid ℕ) (D x : ℕ) : Prop :=
  (Witness A D → ∃ n < x, Two (L A n) ∧ Sep (L A n) D) ∧
  ((∃ n, Gap (L A n) D) →
    ∃ n < x, Gap (L A n) D ∧ ∃ r, ∀ z ∈ L A n, r + z ∈ L A x)

private theorem eventually_ready (hA : Cof A) (D : ℕ) :
    ∃ K, ∀ x ≥ K, Ready A D x := by
  classical
  have hw : ∃ k, Witness A D → ∃ n < k, Two (L A n) ∧ Sep (L A n) D := by
    by_cases h : Witness A D
    · obtain ⟨n, hn⟩ := h
      exact ⟨n+1, fun _ => ⟨n, by omega, hn⟩⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  have hg : ∃ k, (∃ n, Gap (L A n) D) → ∃ n < k, Gap (L A n) D := by
    by_cases h : ∃ n, Gap (L A n) D
    · obtain ⟨n, hn⟩ := h
      exact ⟨n+1, fun _ => ⟨n, by omega, hn⟩⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  obtain ⟨k, hk⟩ := hw
  obtain ⟨m, hm⟩ := hg
  obtain ⟨s, hs⟩ := hA
  refine ⟨k+m+s, ?_⟩
  intro x hx
  constructor
  · intro hw
    obtain ⟨n, hn, hp⟩ := hk hw
    exact ⟨n, by omega, hp⟩
  · intro hg
    obtain ⟨n, hn, hp⟩ := hm hg
    obtain ⟨r, hr⟩ := L_nonempty_iff.mpr (hs (x-n) (by omega))
    refine ⟨n, by omega, hp, r, ?_⟩
    intro z hz
    have h := L_add hr hz
    rwa [Nat.sub_add_cancel (by omega : n ≤ x)] at h

private theorem lift_bound (h : Valid A B x y) (ha : Ready A D x) (hb : Ready B D y)
    (hg : (∃ n, Gap (L A n) D) ∨ (∃ n, Gap (L B n) D)) :
    (∃ n, Gap (L (glue A B x y) n) D) ∧
    ∀ E, Sep (L A x ∪ L B y) E → Witness A E ∨ Witness B E := by
  rcases hg with hg | hg
  · obtain ⟨n, hn, hd, r, hr⟩ := ha.2 hg
    refine ⟨⟨y*n, by rwa [h.left hn]⟩, ?_⟩
    intro E hs
    exact Or.inl ⟨n, hd.two, hs.pull r fun z hz => Or.inl (hr z hz)⟩
  · obtain ⟨n, hn, hd, r, hr⟩ := hb.2 hg
    refine ⟨⟨x*n, by rwa [h.right hn]⟩, ?_⟩
    intro E hs
    exact Or.inr ⟨n, hd.two, hs.pull r fun z hz => Or.inr (hr z hz)⟩

theorem quadrant (hA : Cof A) (hB : Cof B) (ha : Bounds A D) (hb : Bounds B D)
    (hg : (∃ n, Gap (L A n) D) ∨ (∃ n, Gap (L B n) D)) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, Valid A B x y →
      (ByGaps (glue A B x y) ↔
        (Witness A D ∨ Witness B D) ∧ BoundedGaps (L A x ∪ L B y) D) := by
  obtain ⟨k, hk⟩ := eventually_ready hA D
  obtain ⟨m, hm⟩ := eventually_ready hB D
  refine ⟨k+m, ?_⟩
  intro x hx y hy h
  have hax := hk x (by omega)
  have hby := hm y (by omega)
  obtain ⟨⟨n, hn⟩, hlift⟩ := lift_bound h hax hby hg
  constructor
  · rintro ⟨E, he, t, htwo, hs⟩
    have hle := he n D hn
    have hw : Witness A E ∨ Witness B E := by
      obtain ⟨z, hz, _⟩ := id htwo
      rcases h.blocks (n := t) ⟨z, hz⟩ with ⟨u, v, _, _, hab⟩ | ⟨r, hr⟩
      · rw [hab] at htwo hs
        rcases sum_witness htwo hs with hw | hw
        · exact Or.inl ⟨u, hw⟩
        · exact Or.inr ⟨v, hw⟩
      · exact hlift E (hs.pull r hr)
    have heq : E = D := by
      apply Nat.le_antisymm _ hle
      exact hw.elim (fun w => w.le_bound ha) (fun w => w.le_bound hb)
    subst E
    exact ⟨hw, by rw [← h.cross]; exact he _⟩
  · rintro ⟨hw, hc⟩
    refine ⟨D, h.bound ha hb hc, ?_⟩
    rcases hw with hw | hw
    · obtain ⟨u, hu, ht⟩ := hax.1 hw
      exact ⟨y*u, by rwa [h.left hu]⟩
    · obtain ⟨v, hv, ht⟩ := hby.1 hw
      exact ⟨x*v, by rwa [h.right hv]⟩

#print axioms Gluing.quadrant
end Gluing
