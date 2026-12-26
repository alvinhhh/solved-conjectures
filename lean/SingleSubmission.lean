import Lean.Elab.Tactic.Omega

/-!
The two-player lower-bound game with a fixed early block, then Alice's project
of cost x = T + R, then Bob's of cost x + 1. In the intended construction all
early costs are positive and below T. The game only needs their position in
this order. It allows arbitrary ties within the early block.

A player's list contains one entry per early project. A sublist selects
occurrences, including when costs coincide. An omission total is witnessed by
the complementary *submitted* sublist. No assumption restricts deviations to
an extremizing sublist. The arithmetic extrema are inputs, without a reduction
from formulas or a complexity upper bound.
-/

namespace SingleSubmission

structure Submission where
  early : List Nat
  late : Bool

/-- A nonempty submission from the player's early list and single late project. -/
def Legal (L : List Nat) (p : Submission) : Prop :=
  p.early.Sublist L ∧ (p.early ≠ [] ∨ p.late = true)

/-- The omitted occurrences cost exactly s. The retained sublist may be empty. -/
def Attainable (L : List Nat) (s : Nat) : Prop :=
  ∃ K : List Nat, K.Sublist L ∧ K.sum + s = L.sum

/-- Both extrema are attained, and their bounds quantify over all subsets. -/
structure Extrema (A B : List Nat) (T R f g : Nat) : Prop where
  f_lt : f < R
  g_lt : g < R
  alice_min : Attainable A (T + f)
  alice_lower : ∀ s, Attainable A s → T ≤ s → T + f ≤ s
  bob_max : Attainable B (T + R - g)
  bob_upper : ∀ z, Attainable B z → z < T + R + 1 → z ≤ T + R - g

private theorem sum_le {K L : List Nat} (h : K.Sublist L) : K.sum ≤ L.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons c _ ih => rw [List.sum_cons]; omega
  | cons_cons => rw [List.sum_cons, List.sum_cons]; omega

private theorem omitted {K L : List Nat} (h : K.Sublist L) :
    Attainable L (L.sum - K.sum) :=
  ⟨K, h, Nat.add_sub_of_le (sum_le h)⟩

private theorem full_legal (L : List Nat) : Legal L ⟨L, true⟩ :=
  ⟨List.Sublist.refl L, Or.inr rfl⟩

variable {A B : List Nat} {T R f g : Nat} {a b : Submission}

/-- Every submitted early project is bought, for every legal profile. -/
theorem early_fit (ha : Legal A a) (hb : Legal B b) (R : Nat) :
    a.early.sum + b.early.sum ≤ A.sum + B.sum + R := by
  have := sum_le ha.1
  have := sum_le hb.1
  omega

/-- W is the budget. The prefix ending at x includes all submitted early costs. -/
def alice (W x : Nat) (a b : Submission) : Nat :=
  if a.late = true ∧ a.early.sum + b.early.sum + x ≤ W
  then a.early.sum + x else a.early.sum

/-- The prefix ending at x + 1 includes x whenever submitted. If x failed,
this longer prefix also fails. If x was omitted, only early costs precede Bob. -/
def bob (W x : Nat) (a b : Submission) : Nat :=
  if b.late = true ∧
      a.early.sum + b.early.sum + (if a.late = true then x else 0) + (x + 1) ≤ W
  then b.early.sum + (x + 1) else b.early.sum

/-- Neither player can improve by changing any part of a legal submission. -/
def Equilibrium (A B : List Nat) (T R : Nat) (a b : Submission) : Prop :=
  let W := A.sum + B.sum + R
  let x := T + R
  Legal A a ∧ Legal B b ∧
    (∀ c, Legal A c → alice W x c b ≤ alice W x a b) ∧
    (∀ d, Legal B d → bob W x a d ≤ bob W x a b)

private theorem bob_early (W x : Nat) (a b : Submission) :
    b.early.sum ≤ bob W x a b := by
  unfold bob
  split <;> split <;> omega

/-- The minimizing omission and x beat Alice's whole early list even if Bob
submits everything. Thus any equilibrium funds x and meets this guarantee. -/
private theorem forces_x (e : Extrema A B T R f g) (eq : Equilibrium A B T R a b) :
    a.late = true ∧ a.early.sum + b.early.sum + (T + R) ≤ A.sum + B.sum + R ∧
    A.sum + R ≤ a.early.sum + (T + R) + f := by
  obtain ⟨ha, hb, best, _⟩ := eq
  have hA := sum_le ha.1
  have hB := sum_le hb.1
  have hf := e.f_lt
  obtain ⟨K, hK, hs⟩ := e.alice_min
  have dev := best ⟨K, true⟩ ⟨hK, Or.inr rfl⟩
  have fit : K.sum + b.early.sum + (T + R) ≤ A.sum + B.sum + R := by omega
  have pay : alice (A.sum + B.sum + R) (T + R) ⟨K, true⟩ b = K.sum + (T + R) := by
    unfold alice
    exact ite_eq_left ⟨rfl, fit⟩
  rw [pay] at dev
  unfold alice at dev
  split at dev
  · rename_i h
    exact ⟨h.1, h.2, by omega⟩
  · omega

/-- For positive T, any equilibrium has exactly the minimizing Alice omission
and zero Bob omission. Bob's late flag is unrestricted subject to legality. -/
theorem equilibrium_shape (e : Extrema A B T R f g) (hT : 0 < T)
    (eq : Equilibrium A B T R a b) :
    a.late = true ∧ a.early.sum + (T + f) = A.sum ∧ b.early.sum = B.sum := by
  obtain ⟨hx, fit, guarantee⟩ := forces_x e eq
  obtain ⟨ha, hb, bestA, bestB⟩ := eq
  have hf := e.f_lt
  have hA := sum_le ha.1
  have hB := sum_le hb.1
  have floorB : B.sum ≤ bob (A.sum + B.sum + R) (T + R) a b :=
    Nat.le_trans (bob_early _ _ a ⟨B, true⟩) (bestB _ (full_legal B))
  have fullB : b.early.sum = B.sum := by
    unfold bob at floorB
    rw [ite_eq_left hx] at floorB
    split at floorB
    · rename_i both
      have spent := both.2
      -- Funding both together with Alice's guarantee leaves room for her
      -- entire early list before x if she restores all omitted entries.
      have fitAll : A.sum + b.early.sum + (T + R) ≤ A.sum + B.sum + R := by omega
      have dev := bestA _ (full_legal A)
      have pay : alice (A.sum + B.sum + R) (T + R) ⟨A, true⟩ b = A.sum + (T + R) := by
        unfold alice
        exact ite_eq_left ⟨rfl, fitAll⟩
      rw [pay] at dev
      unfold alice at dev
      rw [ite_eq_left (And.intro hx fit)] at dev
      omega
    · omega
  have lower := e.alice_lower _ (omitted ha.1) (by omega)
  exact ⟨hx, by omega, fullB⟩

/-- For every minimizing Alice witness submitted with x, and every legal Bob
submission retaining all his early cost, equilibrium is exactly f ≤ g. -/
theorem minimizing_profile_iff (e : Extrema A B T R f g)
    (ha : Legal A a) (hb : Legal B b) (hx : a.late = true)
    (hs : a.early.sum + (T + f) = A.sum) (hz : b.early.sum = B.sum) :
    Equilibrium A B T R a b ↔ f ≤ g := by
  have hf := e.f_lt
  have hg := e.g_lt
  have payA : alice (A.sum + B.sum + R) (T + R) a b = a.early.sum + (T + R) := by
    unfold alice
    exact ite_eq_left ⟨hx, by omega⟩
  have payB : bob (A.sum + B.sum + R) (T + R) a b = b.early.sum := by
    unfold bob
    rw [ite_eq_left hx]
    apply ite_eq_right
    intro h
    have := h.2
    omega
  constructor
  · intro eq
    by_cases h : f ≤ g
    · exact h
    obtain ⟨K, hK, hmax⟩ := e.bob_max
    have dev := eq.2.2.2 ⟨K, true⟩ ⟨hK, Or.inr rfl⟩
    have fit : a.early.sum + K.sum + (T + R) + (T + R + 1) ≤ A.sum + B.sum + R := by
      omega
    have pay : bob (A.sum + B.sum + R) (T + R) a ⟨K, true⟩ = K.sum + (T + R + 1) := by
      unfold bob
      rw [ite_eq_left hx]
      exact ite_eq_left ⟨rfl, fit⟩
    rw [pay, payB] at dev
    omega
  · intro hfg
    refine ⟨ha, hb, ?_, ?_⟩
    · intro c hc
      have le := sum_le hc.1
      rw [payA]
      unfold alice
      split
      · rename_i h
        have := h.2
        have lower := e.alice_lower _ (omitted hc.1) (by omega)
        omega
      · omega
    · intro d hd
      have le := sum_le hd.1
      rw [payB]
      unfold bob
      rw [ite_eq_left hx]
      split
      · rename_i h
        have := h.2
        by_cases profitable : B.sum - d.early.sum < T + R + 1
        · have upper := e.bob_upper _ (omitted hd.1) profitable
          omega
        · omega
      · omega

/-- Pure equilibrium exists precisely when Alice's minimum code is no larger
than Bob's. A witness keeps any sublist realizing Alice's minimum, includes x,
and submits every Bob project. The equivalence also covers T = 0. -/
theorem exists_equilibrium_iff (e : Extrema A B T R f g) :
    (∃ a b, Equilibrium A B T R a b) ↔ f ≤ g := by
  constructor
  · rintro ⟨a, b, eq⟩
    by_cases hT : 0 < T
    · obtain ⟨hx, hs, hz⟩ := equilibrium_shape e hT eq
      exact (minimizing_profile_iff e eq.1 eq.2.1 hx hs hz).mp eq
    · have zero : Attainable A 0 := ⟨A, List.Sublist.refl A, rfl⟩
      have lower := e.alice_lower 0 zero (by omega)
      omega
  · intro hfg
    obtain ⟨K, hK, hs⟩ := e.alice_min
    have ha : Legal A ⟨K, true⟩ := ⟨hK, Or.inr rfl⟩
    exact ⟨⟨K, true⟩, ⟨B, true⟩,
      (minimizing_profile_iff e ha (full_legal B) rfl hs rfl).mpr hfg⟩

end SingleSubmission

#print axioms SingleSubmission.Submission
#print axioms SingleSubmission.Legal
#print axioms SingleSubmission.Attainable
#print axioms SingleSubmission.Extrema
#print axioms SingleSubmission.alice
#print axioms SingleSubmission.bob
#print axioms SingleSubmission.Equilibrium
