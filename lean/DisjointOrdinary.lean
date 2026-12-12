import DisjointLift
import Mathlib.Data.Fintype.EquivFin

/-! Ordinary factorizations of supersolvable groups by induction along a tower. -/
namespace DisjointFactors

private theorem split_prime (p : ℕ) (hp : p.Prime) (l : List ℕ) (hd : p ∣ l.prod) :
    ∃ a b : List ℕ, ∃ t : ℕ, l = a ++ (p*t)::b := by
  induction l with
  | nil =>
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons n l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · obtain ⟨t, rfl⟩ := h
      exact ⟨[], l, t, rfl⟩
    · obtain ⟨a,b,t,he⟩ := ih h
      exact ⟨n::a, b, t, by rw [he, List.cons_append]⟩

private theorem trivial_cover {G : Type*} [Group G] (l : List ℕ) (hl : l.prod = 1) :
    ∃ L : List (Finset G), sizes L = l ∧ Represents L 1 := by
  induction l with
  | nil => exact ⟨[], rfl, (represents_nil _).mpr rfl⟩
  | cons n l ih =>
    rw [List.prod_cons] at hl
    obtain ⟨L, hs, hr⟩ := ih (Nat.eq_one_of_mul_eq_one_left hl)
    refine ⟨{1} :: L, ?_, (represents_cons _ _ _).mpr ⟨1, by simp, 1, hr, one_mul _⟩⟩
    change ({1} : Finset G).card :: sizes L = n :: l
    rw [Finset.card_singleton, hs, Nat.eq_one_of_mul_eq_one_right hl]

theorem ordinary {G : Type*} [Group G] [Fintype G] (hG : Supersolvable G)
    (l : List ℕ) (he : l.prod = Fintype.card G) :
    ∃ L : List (Finset G), sizes L = l ∧ ∀ x, Represents L x := by
  induction hG generalizing l with
  | @trivial G _ _ h =>
    obtain ⟨L,hs,hr⟩ := trivial_cover (G := G) l (he.trans h)
    refine ⟨L,hs,fun x => ?_⟩
    rwa [Fintype.card_le_one_iff.mp h.le x 1]
  | @step G Q _ _ _ _ f p hp hf _ ih =>
    rw [card_fibers hf] at he
    obtain ⟨a,b,t,rfl⟩ := split_prime p hp l ⟨Fintype.card Q, he⟩
    have hq : (a ++ t::b).prod = Fintype.card Q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← he, List.prod_append, List.prod_append, List.prod_cons, List.prod_cons,
          Nat.mul_left_comm p a.prod, Nat.mul_assoc p t]
    obtain ⟨L, hs, hr⟩ := ih _ hq
    obtain ⟨s, hsec⟩ := section_exists hp.pos hf
    obtain ⟨T, ht, hl⟩ := lift hf hsec hs
    exact ⟨T, ht, fun x => hl x (hr (f x))⟩

end DisjointFactors
