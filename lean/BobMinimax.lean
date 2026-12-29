import BobValues
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

/-- The first coordinate is Alice's choice and the second is Bob's.
The two extrema can be attained by different moves. -/
noncomputable def minimax_extrema (S : Finset (ℕ × ℕ)) : ℕ × ℕ :=
  if h : S.Nonempty then
    ((S.image Prod.fst).min' (h.image _), (S.image Prod.snd).max' (h.image _))
  else (0, 0)

theorem minimax_bounds {S : Finset (ℕ × ℕ)} {z : ℕ × ℕ} (hz : z ∈ S) :
    (minimax_extrema S).1 ≤ z.1 ∧ z.2 ≤ (minimax_extrema S).2 := by
  rw [minimax_extrema, dite_eq_left (show S.Nonempty from ⟨z, hz⟩)]
  exact ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz),
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)⟩

theorem minimax_attained {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    (∃ z ∈ S, (minimax_extrema S).1 = z.1) ∧
    (∃ z ∈ S, (minimax_extrema S).2 = z.2) := by
  rw [minimax_extrema, dite_eq_left h]
  obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp ((S.image Prod.fst).min'_mem (h.image _))
  obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp ((S.image Prod.snd).max'_mem (h.image _))
  exact ⟨⟨x, hx, ex.symm⟩, ⟨y, hy, ey.symm⟩⟩

theorem minimax_decrease (U : Parts) (p r : ℕ) (hr : r ∈ U) :
    (U.erase r).sum + (U.erase r).card + (p + (r-1)) < U.sum + U.card + p := by
  have hs : r + (U.erase r).sum = U.sum := by
    rw [← Multiset.sum_cons, Multiset.cons_erase hr]
  have hc : (U.erase r).card + 1 = U.card := by
    rw [← Multiset.card_cons, Multiset.cons_erase hr]
  omega

/-- Opening swaps the turn. Taking from the pool also credits Bob one
point on his turn. The card term makes the recursion total even on parts of size zero. -/
noncomputable def minimax_value (U : Parts) (p : ℕ) : ℕ × ℕ :=
  if U = 0 then (0, 0) else
    let openings := U.toFinset.attach.image fun r =>
      (minimax_value (U.erase r.val) (p + (r.val-1))).swap
    minimax_extrema (match p with
      | 0 => openings
      | q+1 =>
        let z := minimax_value U q
        insert (z.2, 1 + z.1) openings)
termination_by U.sum + U.card + p
decreasing_by
  · exact minimax_decrease U p _ (Multiset.mem_toFinset.mp r.property)
  · omega

noncomputable def minimax_moves (U : Parts) (p : ℕ) : Finset (ℕ × ℕ) :=
  let openings := U.toFinset.attach.image fun r =>
    (minimax_value (U.erase r.val) (p + (r.val-1))).swap
  match p with
  | 0 => openings
  | q+1 =>
    let z := minimax_value U q
    insert (z.2, 1 + z.1) openings

theorem minimax_eq (U : Parts) (p : ℕ) (h : U ≠ 0) :
    minimax_value U p = minimax_extrema (minimax_moves U p) := by
  rw [minimax_value, ite_eq_right h]
  rfl

theorem minimax_nil (p : ℕ) : minimax_value 0 p = (0, 0) := by
  rw [minimax_value, ite_eq_left rfl]

theorem minimax_mem (U : Parts) (p : ℕ) (z : ℕ × ℕ) :
    z ∈ minimax_moves U p ↔
      (∃ q, p = q+1 ∧ z = ((minimax_value U q).2, 1 + (minimax_value U q).1)) ∨
      (∃ r V, U = r ::ₘ V ∧ z = (minimax_value V (p + (r-1))).swap) := by
  have hop : z ∈ (U.toFinset.attach.image fun r =>
      (minimax_value (U.erase r.val) (p + (r.val-1))).swap) ↔
      (∃ r V, U = r ::ₘ V ∧ z = (minimax_value V (p + (r-1))).swap) := by
    constructor
    · intro hz
      obtain ⟨r, _, he⟩ := Finset.mem_image.mp hz
      exact ⟨r.val, U.erase r.val, (Multiset.cons_erase
        (Multiset.mem_toFinset.mp r.property)).symm, he.symm⟩
    · rintro ⟨r, V, rfl, rfl⟩
      refine Finset.mem_image.mpr ⟨⟨r, Multiset.mem_toFinset.mpr
        (Multiset.mem_cons_self r V)⟩, Finset.mem_attach _ _, ?_⟩
      simp only [Multiset.erase_cons_head]
  rw [← hop]
  cases p <;> simp [minimax_moves]

theorem minimax_best (U : Parts) (p : ℕ) (h : U ≠ 0) :
    (∃ z ∈ minimax_moves U p, (minimax_value U p).1 = z.1) ∧
    (∃ z ∈ minimax_moves U p, (minimax_value U p).2 = z.2) := by
  rw [minimax_eq U p h]
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero h
  apply minimax_attained
  exact ⟨_, (minimax_mem U p _).mpr (.inr ⟨r, U.erase r, (Multiset.cons_erase hr).symm, rfl⟩)⟩

theorem minimax_pool (U : Parts) (p : ℕ) (h : U ≠ 0) :
    (minimax_value U (p+1)).1 ≤ (minimax_value U p).2 ∧
    1 + (minimax_value U p).1 ≤ (minimax_value U (p+1)).2 := by
  rw [minimax_eq U (p+1) h]
  exact minimax_bounds ((minimax_mem U (p+1) ((minimax_value U p).2,
    1 + (minimax_value U p).1)).mpr (.inl ⟨p, rfl, rfl⟩))

theorem minimax_open (r : ℕ) (U : Parts) (p : ℕ) :
    (minimax_value (r ::ₘ U) p).1 ≤ (minimax_value U (p + (r-1))).2 ∧
    (minimax_value U (p + (r-1))).1 ≤ (minimax_value (r ::ₘ U) p).2 := by
  rw [minimax_eq (r ::ₘ U) p Multiset.cons_ne_zero]
  exact minimax_bounds ((minimax_mem (r ::ₘ U) p (minimax_value U (p + (r-1))).swap).mpr
    (.inr ⟨r, U, rfl, rfl⟩))

noncomputable def gameScores : Scores where
  A U p := (minimax_value U p).1
  B U p := (minimax_value U p).2
  a_nil p := congrArg Prod.fst (minimax_nil p)
  b_nil p := congrArg Prod.snd (minimax_nil p)
  a_pool U p _ := by
    by_cases h : U = 0
    · subst U
      simp [minimax_nil]
    · exact (minimax_pool U p h).1
  b_pool U p _ h := (minimax_pool U p h).2
  a_open r U p _ _ := (minimax_open r U p).1
  b_open r U p _ _ := (minimax_open r U p).2
  a_best U p _ h := by
    obtain ⟨z, hz, he⟩ := (minimax_best U p h).1
    rcases (minimax_mem U p z).mp hz with ⟨q, hq, rfl⟩ | ⟨r, V, hv, rfl⟩
    · exact .inl ⟨q, hq, he⟩
    · exact .inr ⟨r, V, hv, he⟩
  b_best U p _ h := by
    obtain ⟨z, hz, he⟩ := (minimax_best U p h).2
    rcases (minimax_mem U p z).mp hz with ⟨q, hq, rfl⟩ | ⟨r, V, hv, rfl⟩
    · exact .inl ⟨q, hq, he⟩
    · exact .inr ⟨r, V, hv, he⟩

end BobGame
