import GlueScaling

/-!
Apply the cofinite result on the normalized factors, retaining the square
cutoff and the coprimality test in the original coordinates.
-/
namespace Gluing
variable {A B : AddSubmonoid ℕ} {g h a b c d x y D E : ℕ}

theorem dilate_valid (hg : 0 < g) (hh : 0 < h) (hp : Nat.Coprime (g*x) (h*y)) :
    Valid (dilate g A) (dilate h B) (g*x) (h*y) ↔ Valid A B x y := by
  constructor
  · intro v
    refine ⟨?_, ?_, (dilate_mem hg).mp v.xm, (dilate_mem hh).mp v.ym,
      mt (dilate_atom hg).mpr v.xn, mt (dilate_atom hh).mpr v.yn,
      hp.of_dvd (Nat.dvd_mul_left x g) (Nat.dvd_mul_left y h)⟩
    · exact Nat.pos_of_ne_zero (fun e => by have := v.xp; simp [e] at this)
    · exact Nat.pos_of_ne_zero (fun e => by have := v.yp; simp [e] at this)
  · intro v
    exact ⟨Nat.mul_pos hg v.xp, Nat.mul_pos hh v.yp,
      (dilate_mem hg).mpr v.xm, (dilate_mem hh).mpr v.ym,
      mt (dilate_atom hg).mp v.xn, mt (dilate_atom hh).mp v.yn, hp⟩

theorem Valid.dilate_tasty (hg : 0 < g) (hh : 0 < h) (hA : Cof A) (hB : Cof B)
    (v : Valid (dilate g A) (dilate h B) x y) :
    Tasty (glue (dilate g A) (dilate h B) x y) ↔
      ¬ Bland (glue (dilate g A) (dilate h B) x y) := by
  obtain ⟨u, hu⟩ := dilate_dvd v.xm
  obtain ⟨w, hw⟩ := dilate_dvd v.ym
  subst x y
  rw [dilate_glue, Gluing.dilate_tasty (Nat.mul_pos hg hh), dilate_bland (Nat.mul_pos hg hh)]
  exact ((dilate_valid hg hh v.cop).mp v).tasty hA hB

theorem large_dilate_valid (hg : 0 < g) (hh : 0 < h) (hA : Cof A) (hB : Cof B)
    (ea : Extremes A a b) (eb : Extremes B c d) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, Nat.Coprime x y →
      (Valid (dilate g A) (dilate h B) x y ↔ g ∣ x ∧ h ∣ y) := by
  obtain ⟨K, hk⟩ := large_valid hA hB ea eb
  refine ⟨g*K + h*K, ?_⟩
  intro x hx y hy hc
  refine ⟨fun v => ⟨dilate_dvd v.xm, dilate_dvd v.ym⟩, ?_⟩
  rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  exact (dilate_valid hg hh hc).mpr (hk u (Nat.le_of_mul_le_mul_left (by omega) hg)
    v (Nat.le_of_mul_le_mul_left (by omega) hh)
    (hc.of_dvd (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)))

private theorem shrink_band {u v K T m : ℕ} (hm : 0 < m) (ht : m*K ≤ T)
    (h : m*u + T ≤ m*v ∨ m*v + T < m*u) : u+K ≤ v ∨ v+K < u := by
  rcases h with h | h
  · left
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_add]
    omega
  · right
    by_contra hf
    have he := Nat.mul_le_mul_left m (Nat.le_of_not_lt hf)
    rw [Nat.mul_add] at he
    omega

theorem large_dilate_region (hg : 0 < g) (hh : 0 < h) (hA : Cof A) (hB : Cof B)
    (ea : Extremes A a b) (eb : Extremes B c d) (ha : Sharp A D) (hb : Sharp B E) :
    ∃ K, ∀ x ≥ K, ∀ y ≥ K, (h*c*x + K ≤ g*b*y ∨ g*b*y + K < h*c*x) →
      (g*a*y + K ≤ h*d*x ∨ h*d*x + K < g*a*y) → Nat.Coprime x y →
      (Valid (dilate g A) (dilate h B) x y ∧ Bland (glue (dilate g A) (dilate h B) x y) ↔
        g ∣ x ∧ h ∣ y ∧ Region (dilate g A) (dilate h B) D E (g*a) (g*b) (h*c) (h*d) x y) := by
  obtain ⟨K, hk⟩ := large_region hA hB ea eb ha hb
  let T := g*K + h*K + g*h*K
  refine ⟨T, ?_⟩
  intro x hx y hy hl hr hc
  have hd : g ∣ x ∧ h ∣ y ∨ ¬ (g ∣ x ∧ h ∣ y) := Classical.em _
  rcases hd with ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ | hn
  · have hp := Nat.mul_pos hg hh
    have ht : g*h*K ≤ T := by unfold T; omega
    have e₁ : h*c*(g*u) = g*h*(c*u) := by ac_rfl
    have e₂ : g*b*(h*v) = g*h*(b*v) := by ac_rfl
    have e₃ : g*a*(h*v) = g*h*(a*v) := by ac_rfl
    have e₄ : h*d*(g*u) = g*h*(d*u) := by ac_rfl
    rw [e₁, e₂] at hl
    rw [e₃, e₄] at hr
    have hu : K ≤ u := Nat.le_of_mul_le_mul_left (by unfold T at hx; omega) hg
    have hv : K ≤ v := Nat.le_of_mul_le_mul_left (by unfold T at hy; omega) hh
    rw [dilate_valid hg hh hc, dilate_glue, dilate_bland hp,
      hk u hu v hv (shrink_band hp ht hl) (shrink_band hp ht hr)
        (hc.of_dvd (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)),
      and_iff_right (Nat.dvd_mul_right g u), and_iff_right (Nat.dvd_mul_right h v)]
    simp only [Region, Condition, dilate_bland hg, dilate_bland hh, e₁, e₂, e₃, e₄,
      Nat.mul_le_mul_left_iff hp]
  · constructor
    · rintro ⟨v,_⟩
      exact (hn ⟨dilate_dvd v.xm, dilate_dvd v.ym⟩).elim
    · rintro ⟨hx',hy',_⟩
      exact (hn ⟨hx',hy'⟩).elim

#print axioms Gluing.dilate_valid
#print axioms Gluing.large_dilate_region
end Gluing
