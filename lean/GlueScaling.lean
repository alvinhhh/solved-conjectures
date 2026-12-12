import GlueCriterion

/-!
Every nonzero additive submonoid of ℕ is the image of a cofinite one
under multiplication by a positive integer. Dilation preserves the
intrinsic sets of factorization lengths, including all their gaps.
-/

namespace Gluing
variable {A B : AddSubmonoid ℕ} {x y g h n a b D : ℕ}

def dilate (g : ℕ) (A : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {n | ∃ t ∈ A, n = g*t}
  zero_mem' := ⟨0, A.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u+v, A.add_mem hu hv, (Nat.mul_add ..).symm⟩

theorem dilate_dvd (hn : n ∈ dilate g A) : g ∣ n := by
  obtain ⟨t, _, ht⟩ := hn
  exact ⟨t, ht⟩

theorem normalize (hn : n ∈ A) (hp : 0 < n) :
    ∃ (g : ℕ) (S : AddSubmonoid ℕ), 0 < g ∧ Cof S ∧ A = dilate g S := by
  classical
  have hex : ∃ d, 0 < d ∧ ∃ u ∈ A, u+d ∈ A :=
    ⟨n, hp, 0, A.zero_mem, by simpa⟩
  let g := Nat.find hex
  obtain ⟨hg, u, hu, hu'⟩ := Nat.find_spec hex
  change 0 < g at hg
  change u + g ∈ A at hu'
  have hd (z : ℕ) (hz : z ∈ A) : g ∣ z := by
    have he : z / g * (u + g) + z % g = z / g * u + z := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (z / g) g, Nat.div_add_mod]
    by_cases h0 : z % g = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    have hle : g ≤ z % g := Nat.find_min' hex
      ⟨Nat.pos_of_ne_zero h0, _, mul_mem (z/g) hu', he.symm ▸ A.add_mem (mul_mem (z/g) hu) hz⟩
    exact (Nat.not_le_of_lt (Nat.mod_lt _ hg) hle).elim
  let S : AddSubmonoid ℕ := {
    carrier := {k | g*k ∈ A}
    zero_mem' := by simp
    add_mem' := fun {s t} hs ht => by
      change g * (s+t) ∈ A
      rw [Nat.mul_add]
      exact A.add_mem hs ht }
  refine ⟨g,S,hg,?_,?_⟩
  · obtain ⟨r, hr⟩ := hd u hu
    have hr₁ : r ∈ S := by change g*r ∈ A; rwa [← hr]
    have hr₂ : r+1 ∈ S := by change g*(r+1) ∈ A; rwa [Nat.mul_succ, ← hr]
    refine ⟨r.pred * (r+1).pred, ?_⟩
    intro k hk
    have hc : Nat.Coprime r (r+1) := Nat.coprime_self_add_right.mpr (by simp)
    obtain ⟨s,t,he⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le r (r+1) k
      (by simp [hc.gcd_eq_one]) hk
    rw [← he]
    exact S.add_mem (mul_mem s hr₁) (mul_mem t hr₂)
  · ext z
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := hd z hz
      exact ⟨t, show g*t ∈ A from ht ▸ hz, ht⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht

theorem dilate_mem (hg : 0 < g) : g*n ∈ dilate g A ↔ n ∈ A := by
  constructor
  · rintro ⟨t, ht, he⟩
    rwa [Nat.mul_left_cancel hg he]
  · exact fun h => ⟨n,h,rfl⟩

theorem dilate_atom (hg : 0 < g) : Atom (dilate g A) (g*n) ↔ Atom A n := by
  constructor
  · intro ha
    refine ⟨Nat.pos_of_ne_zero (fun e => by have := ha.1; simp [e] at this),
      (dilate_mem hg).mp ha.2.1, ?_⟩
    intro u hu v hv he
    have ht := ha.2.2 _ ((dilate_mem hg).mpr hu) _ ((dilate_mem hg).mpr hv) (by rw [he, Nat.mul_add])
    simpa [hg.ne'] using ht
  · intro ha
    refine ⟨Nat.mul_pos hg ha.1, (dilate_mem hg).mpr ha.2.1, ?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    rw [← Nat.mul_add] at he
    simpa [hg.ne'] using ha.2.2 _ hu _ hv (Nat.mul_left_cancel hg he)

theorem Extremes.dilate_ext (ha : Extremes A a b) (hg : 0 < g) :
    Extremes (dilate g A) (g*a) (g*b) := by
  refine ⟨(dilate_atom hg).mpr ha.1, (dilate_atom hg).mpr ha.2.1, ?_⟩
  intro t ht
  obtain ⟨p, _, rfl⟩ := ht.2.1
  obtain ⟨l,u⟩ := ha.2.2 p ((dilate_atom hg).mp ht)
  exact ⟨Nat.mul_le_mul_left _ l, Nat.mul_le_mul_left _ u⟩

private theorem from_dilated {w : List ℕ} (hg : 0 < g)
    (hw : ∀ t ∈ w, Atom (dilate g A) t) :
    ∃ n, w.sum = g*n ∧ w.length ∈ L A n := by
  induction w with
  | nil => exact ⟨0, by simp, L_nil A⟩
  | cons x w ih =>
    have hx := hw x (by simp)
    obtain ⟨p, _, rfl⟩ := hx.2.1
    obtain ⟨n, he, hn⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    refine ⟨p+n, by rw [List.sum_cons, he, Nat.mul_add], ?_⟩
    have hext := L_add ((dilate_atom hg).mp hx).one hn
    simpa only [List.length_cons, Nat.add_comm 1] using hext

theorem dilate_L (hg : 0 < g) : L (dilate g A) (g*n) = L A n := by
  ext k
  constructor
  · rintro ⟨w, hw, he, rfl⟩
    obtain ⟨m, hm, hl⟩ := from_dilated hg hw
    rwa [Nat.mul_left_cancel hg (he.symm.trans hm)]
  · rintro ⟨w, hw, rfl, rfl⟩
    induction w with
    | nil => simpa using L_nil (dilate g A)
    | cons x w ih =>
      have hx := (dilate_atom hg).mpr (hw x (by simp))
      rw [List.length_cons, List.sum_cons, Nat.mul_add, Nat.add_comm w.length]
      exact L_add hx.one (ih (fun t ht => hw t (List.mem_cons_of_mem x ht)))

theorem dilate_gap (hg : 0 < g) :
    (∃ n, Gap (L (dilate g A) n) D) ↔ ∃ n, Gap (L A n) D := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨_, ht, _⟩ := h.two
    obtain ⟨m, _, rfl⟩ := (L_info ht).1
    exact ⟨m, by rwa [dilate_L hg] at h⟩
  · rintro ⟨n, hn⟩
    exact ⟨g*n, by rwa [dilate_L hg]⟩

theorem dilate_sharp (hg : 0 < g) : Sharp (dilate g A) D ↔ Sharp A D := by
  unfold Sharp
  rw [dilate_gap hg]
  refine and_congr_left' ⟨?_,?_⟩
  · intro h n d hd
    exact h (g*n) d (by rwa [dilate_L hg])
  · intro h n d hd
    obtain ⟨m, hm⟩ := (dilate_gap hg).mp ⟨n, hd⟩
    exact h m d hm

theorem dilate_density (hg : 0 < g) : lengthDensity (dilate g A) = lengthDensity A := by
  unfold lengthDensity
  congr 1
  ext r
  constructor
  · rintro ⟨n, ht, hr⟩
    have hcopy := ht
    obtain ⟨_, ha, _⟩ := hcopy
    obtain ⟨t, _, rfl⟩ := (L_info ha).1
    rw [dilate_L hg] at ht hr
    exact ⟨t, ht, hr⟩
  · rintro ⟨n, hn, hr⟩
    exact ⟨g*n, by rwa [dilate_L hg], by rwa [dilate_L hg]⟩

theorem dilate_bland (hg : 0 < g) : Bland (dilate g A) ↔ Bland A := by
  simp only [Bland, dilate_sharp hg, dilate_density hg]

theorem dilate_tasty (hg : 0 < g) : Tasty (dilate g A) ↔ Tasty A := by
  simp only [Tasty, dilate_sharp hg, dilate_density hg]

theorem dilate_glue (g h x y : ℕ) (A B : AddSubmonoid ℕ) :
    glue (dilate g A) (dilate h B) (g*x) (h*y) = dilate (g*h) (glue A B x y) := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨y*u + x*v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [Nat.mul_add]
    ac_rfl
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨g*u, ⟨u,hu,rfl⟩, h*v, ⟨v,hv,rfl⟩, ?_⟩
    rw [Nat.mul_add]
    ac_rfl

#print axioms Gluing.normalize
#print axioms Gluing.dilate_L
#print axioms Gluing.dilate_density
#print axioms Gluing.dilate_glue
end Gluing
