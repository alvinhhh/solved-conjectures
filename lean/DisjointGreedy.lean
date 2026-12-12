import DisjointMove

/-! Two-sided translations of an ordered factorization.
Carry the inverse of each right multiplier into the next block. -/
namespace DisjointFactors
open Finset
variable {G : Type*} [Group G]

/-- At each step the inclusion is an equality of finite sets because
left and right multiplication are injective and the sizes agree. -/
inductive Shifted : G → List (Finset G) → List (Finset G) → G → Prop where
  | nil (g : G) : Shifted g [] [] g⁻¹
  | cons {g r v : G} {s t : Finset G} {L T : List (Finset G)}
      (size : t.card = s.card) (moves : ∀ x ∈ s, g*x*r ∈ t)
      (tail : Shifted r⁻¹ L T v) : Shifted g (s::L) (t::T) v

theorem shifted_sizes {g v : G} {L T : List (Finset G)} (h : Shifted g L T v) :
    sizes T = sizes L := by
  induction h with
  | nil => rfl
  | cons hs _ _ ih => exact congrArg₂ List.cons hs ih

theorem shifted_product {g v : G} {L T : List (Finset G)} (h : Shifted g L T v) :
    ∀ x, Represents L x → Represents T (g*x*v) := by
  induction h with
  | nil g =>
    intro x hx
    rw [represents_nil] at hx ⊢
    simp [hx]
  | @cons g r v s t L T _ hm _ ih =>
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := (represents_cons s L x).mp hx
    exact (represents_cons _ _ _).mpr
      ⟨g*a*r, hm a ha, r⁻¹*y*v, ih y hy, by simp [mul_assoc]⟩

theorem greedy [Fintype G] (L : List (Finset G)) (g : G)
    (u : Finset G) (bound : ℕ) (hu : u.card ≤ bound)
    (h : Room (Fintype.card G) bound (sizes L)) :
    ∃ (T : List (Finset G)) (v : G), T.Pairwise Disjoint ∧
      (∀ t ∈ T, Disjoint t u) ∧ Shifted g L T v := by
  classical
  induction L generalizing g u bound with
  | nil => exact ⟨[], g⁻¹, .nil, by simp, .nil g⟩
  | cons s L ih =>
    change s.card * bound < Fintype.card G ∧
      Room (Fintype.card G) (bound + s.card) (sizes L) at h
    obtain ⟨r, t, ht, htu, hsub⟩ :=
      avoid_right s u g (lt_of_le_of_lt (Nat.mul_le_mul_left s.card hu) h.1)
    have hnext : (u ∪ t).card ≤ bound + s.card :=
      le_trans (card_union_le u t) (Nat.add_le_add hu ht.le)
    obtain ⟨T, v, hpair, hprev, hmove⟩ := ih r⁻¹ (u ∪ t) (bound + s.card) hnext h.2
    refine ⟨t :: T, v, ?_, ?_, .cons ht hsub hmove⟩
    · exact List.pairwise_cons.mpr
        ⟨fun a ha => (hprev a ha).symm.mono_left subset_union_right, hpair⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact htu
      · exact (hprev a ha).mono_right subset_union_left

end DisjointFactors
