import PaddedProjection
import PaddedGame

/-! One sufficiently large finite set of voter copies works against every response. -/

noncomputable section
namespace FiveCenters.Padded

open Finset

variable {t m H : ℕ} {A : ℝ} {C : Finset Pt} {V : List Pt} {U : List (Person t)}

private theorem unbounded_fiber {α : Type*} (F : Finset α) (P : ℕ → α → Prop)
    (h : ∀ b, ∃ H ≥ b, ∃ x ∈ F, P H x) :
    ∃ x ∈ F, ∀ b, ∃ H ≥ b, P H x := by
  classical
  by_contra! hn
  have bound : ∀ x, ∃ b, x ∈ F → ∀ H ≥ b, ¬ P H x := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨b, hb⟩ := hn x hx
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose cut hcut using bound
  obtain ⟨H, hH, x, hx, hp⟩ := h (F.sup cut)
  exact hcut x hx H ((le_sup hx).trans hH) hp

private theorem base_size (s : Safe m H A U (embed t C)) : C.card = 5 := by
  have h := s.admissible.1
  rw [embed_card] at h
  exact Nat.add_right_cancel h

private theorem base_sites (s : Safe m H A U (embed t C)) :
    ∀ y ∈ C, Site m y := fun _ hy => s.admissible.2.1 _ (embed_left.mpr hy)

theorem Rep.simulate (hm : 0 < m) (hA : 1 ≤ A) (ha : A < (m:ℝ)+1)
    (r : Rep m V U) (s : Safe m H A U (embed t C))
    (space : U.length + t + 1 ≤ H) {p : Pt} (hp : Valid m p) :
    ∃ W D, Rep m (p :: V) W ∧ Safe m H A W (embed t D) ∧ Update m A (p :: V) C D := by
  obtain ⟨W, E, r', s', step⟩ :=
    r.advance s (fun _ i y => favorite hA embed_right i y) space hp
  obtain ⟨D, rfl, hu⟩ := r'.project hm hA ha (base_size s) (base_sites s) s'.admissible step
  exact ⟨W, D, r', s', hu⟩

/-- Survival on arbitrarily large finite sets is enough for the base game.
The representations of a state need not agree across different bounds. -/
def Survives (t m : ℕ) (A : ℝ) (V : List Pt) (C : Finset Pt) :=
  ∀ b : ℕ, ∃ H ≥ b, ∃ U : List (Person t), Rep m V U ∧ Safe m H A U (embed t C)

theorem project_winner (t : ℕ) (hm : 0 < m) (hA : 1 ≤ A) (ha : A < (m:ℝ)+1) :
    Winning m A (Survives t m A) := by
  classical
  constructor
  · intro V C h
    obtain ⟨H, _, U, r, s⟩ := h 0
    have hn : C.Nonempty := card_pos.mp (by rw [base_size s]; decide)
    exact (r.fair hA ha (base_sites s) hn).mp s.admissible.2.2
  · intro V C h
    obtain ⟨H, _, U, _, s⟩ := h 0
    exact base_size s
  · intro V C h
    obtain ⟨H, _, U, _, s⟩ := h 0
    exact base_sites s
  intro V C h p hp
  let F := (valid_finite m).toFinset.powerset
  let P := fun H (D : Finset Pt) => Update m A (p :: V) C D ∧
    ∃ U : List (Person t), Rep m (p :: V) U ∧ Safe m H A U (embed t D)
  have choices : ∀ b, ∃ H ≥ b, ∃ D ∈ F, P H D := by
    intro b
    obtain ⟨H, hH, U, r, s⟩ := h (max b (V.length + t * q V.length + t + 1))
    have hspace : U.length + t + 1 ≤ H := by rw [r.len]; exact (max_le_iff.mp hH).2
    obtain ⟨W, D, r', s', hu⟩ := r.simulate hm hA ha s hspace hp
    refine ⟨H, (max_le_iff.mp hH).1, D, mem_powerset.mpr ?_, hu, W, r', s'⟩
    intro y hy
    exact (valid_finite m).mem_toFinset.mpr (site_ok (t := t) (y := .inl y) (base_sites s' y hy))
  obtain ⟨D, _, hD⟩ := unbounded_fiber F P choices
  obtain ⟨H, _, hstep, _⟩ := hD 0
  refine ⟨D, ?_, hstep⟩
  intro b
  obtain ⟨H', hh, _, hW⟩ := hD b
  exact ⟨H', hh, hW⟩
/-- The metric and initial voters are chosen before any committee or move.
Its point set is finite, and every new voter must be distinct from all previous ones. -/
theorem distinct_centers (k : ℕ) (hk : 5 ≤ k) (A : ℝ) (hA : 1 ≤ A) :
    ∃ t m H : ℕ, 5 + t = k ∧ 0 < m ∧
      Set.Finite {p : Person t | legal m H p} ∧
      (∀ y : Base t, site m y → legal m H (root y)) ∧
      (initial t).length = k ∧ (initial t).Nodup ∧
      (∀ p ∈ initial t, legal m H p) ∧
      (∀ p q : Person t, dist m p q = 0 ↔ p = q) ∧
      (∀ p q : Person t, dist m p q = dist m q p) ∧
      (∀ p q r : Person t, legal m H p → legal m H q → legal m H r →
        dist m p r ≤ dist m p q + dist m q r) ∧
      ∀ E, DefeatK m H A (ReactiveK m A) (initial t) E := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  let m := ⌊A⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr hA
  have hlo : (m:ℝ) ≤ A := Nat.floor_le (by linarith)
  have hhi : A < (m:ℝ)+1 := Nat.lt_floor_add_one A
  have hno : ¬ Survives t m A seeds seeds.toFinset :=
    no_winner hm hlo hhi (project_winner t hm hA hhi) _
  unfold Survives at hno
  push Not at hno
  obtain ⟨H, hH⟩ := hno
  refine ⟨t,m,H,rfl,hm,legal_finite t m H,fun y hy => ⟨site_ok hy,Nat.zero_le _⟩,
    initial_length t, (initial_rep t m).distinct, initial_legal t m H,
    dist_zero, dist_symm, fun _ _ _ hp hq hr => dist_tri hp hq hr, ?_⟩
  intro E
  apply defeat_reactive
  by_contra hs
  have s : Safe m H A (initial t) E := hs
  have he := initial_forced s.admissible
  subst E
  exact hH H le_rfl _ (initial_rep t m) s

#print axioms Rep.simulate
#print axioms project_winner
#print axioms distinct_centers

end FiveCenters.Padded
end
