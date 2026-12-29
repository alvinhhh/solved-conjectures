import BobValues
import Mathlib.Data.Multiset.Replicate

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

open BobSmall

def endgame_parts (x y : ℕ) : Parts :=
  Multiset.replicate x 1 + Multiset.replicate y 2

theorem endgame_one (x y : ℕ) :
    endgame_parts (x+1) y = 1 ::ₘ endgame_parts x y := by
  simp only [endgame_parts, Multiset.replicate_succ, Multiset.cons_add]

theorem endgame_two (x y : ℕ) :
    endgame_parts x (y+1) = 2 ::ₘ endgame_parts x y := by
  simp only [endgame_parts, Multiset.replicate_succ, Multiset.add_cons]

theorem endgame_good (x y : ℕ) : Good (endgame_parts x y) := by
  intro r hr
  rw [endgame_parts, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hr
  omega

theorem endgame_ne (x y : ℕ) (h : 1 ≤ x + y) : endgame_parts x y ≠ 0 := by
  intro he
  have hc := congrArg Multiset.card he
  simp [endgame_parts] at hc
  omega

theorem endgame_open {x y r : ℕ} {V : Parts} (he : endgame_parts x y = r ::ₘ V) :
    (∃ w, x = w + 1 ∧ r = 1 ∧ V = endgame_parts w y) ∨
    (∃ z, y = z + 1 ∧ r = 2 ∧ V = endgame_parts x z) := by
  have hr : r ∈ endgame_parts x y := he.symm ▸ Multiset.mem_cons_self r V
  rw [endgame_parts, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hr
  rcases hr with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
    rw [endgame_one, Multiset.cons_inj_right] at he
    exact Or.inl ⟨w, rfl, rfl, he.symm⟩
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
    rw [endgame_two, Multiset.cons_inj_right] at he
    exact Or.inr ⟨z, rfl, rfl, he.symm⟩

theorem endgame_decompose (U : Parts) (hu : Good U) (hb : Bounded 2 U) :
    ∃ x y, U = endgame_parts x y := by
  induction U using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [endgame_parts]⟩
  | @cons r V ih =>
    obtain ⟨x, y, hv⟩ := ih (fun b h => hu b (Multiset.mem_cons_of_mem h))
      (fun b h => hb b (Multiset.mem_cons_of_mem h))
    have hr := hu r (Multiset.mem_cons_self r V)
    have hr' := hb r (Multiset.mem_cons_self r V)
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
    · exact ⟨x+1, y, by rw [hv, endgame_one]⟩
    · exact ⟨x, y+1, by rw [hv, endgame_two]⟩

theorem endgame_alice (s : Scores) (x y p : ℕ) (h : 1 ≤ x + y)
    (ih : ∀ u v q, u + 2*v + q < x + 2*y + p → s.B (endgame_parts u v) q = bob u v q) :
    s.A (endgame_parts x y) p = alice x y p := by
  apply Nat.le_antisymm
  · rcases alice_attains x y p h with ⟨q, rfl, eq⟩ | ⟨w, rfl, eq⟩ | ⟨z, rfl, eq⟩
    · rw [eq, ← ih x y q (by omega)]
      exact s.a_pool _ q (endgame_good x y)
    · rw [eq, ← ih w y p (by omega), endgame_one]
      exact s.a_open 1 _ p (by decide) (endgame_good w y)
    · rw [eq, ← ih x z (p+1) (by omega), endgame_two]
      exact s.a_open 2 _ p (by decide) (endgame_good x z)
  · rcases s.a_best _ p (endgame_good x y) (endgame_ne x y h) with
      ⟨q, rfl, eq⟩ | ⟨r, V, he, eq⟩
    · rw [eq, ih x y q (by omega)]
      exact alice_le_eat x y q
    · rcases endgame_open he with ⟨w, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · rw [eq, ih w y _ (by omega)]
        exact alice_le_open_one w y p
      · rw [eq, ih x z _ (by omega)]
        exact alice_le_open_two x z p

theorem endgame_bob (s : Scores) (pool : Pool s) (x y p : ℕ) (h : 1 ≤ x + y)
    (ih : ∀ u v q, u + 2*v + q < x + 2*y + p → s.A (endgame_parts u v) q = alice u v q) :
    s.B (endgame_parts x y) p = bob x y p := by
  cases p with
  | succ q =>
    rw [pool _ q (endgame_good x y) (endgame_ne x y h), ih x y q (by omega), bob_eq_eat x y q h]
  | zero =>
    apply Nat.le_antisymm
    · rcases s.b_best _ 0 (endgame_good x y) (endgame_ne x y h) with
        ⟨q, hq, _⟩ | ⟨r, V, he, eq⟩
      · omega
      · rcases endgame_open he with ⟨w, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
        · rw [eq, ih w y _ (by omega)]
          exact bobZero_ge_open_one w y
        · rw [eq, ih x z _ (by omega)]
          exact bobZero_ge_open_two x z
    · cases x with
      | succ w =>
        rw [bobZero_eq_open_one, ← ih w y 0 (by omega), endgame_one]
        exact s.b_open 1 _ 0 (by decide) (endgame_good w y)
      | zero =>
        cases y with
        | zero => omega
        | succ z =>
          rw [bobZero_eq_open_two, ← ih 0 z 1 (by omega), endgame_two]
          exact s.b_open 2 _ 0 (by decide) (endgame_good 0 z)

theorem endgame_values (s : Scores) (pool : Pool s) (x y p : ℕ) :
    s.A (endgame_parts x y) p = alice x y p ∧
    s.B (endgame_parts x y) p = bob x y p := by
  generalize hn : x + 2*y + p = n
  induction n using Nat.strong_induction_on generalizing x y p with
  | h n ih =>
    by_cases h : 1 ≤ x + y
    · subst n
      exact ⟨endgame_alice s x y p h (fun u v q lt => (ih _ lt u v q rfl).2),
        endgame_bob s pool x y p h (fun u v q lt => (ih _ lt u v q rfl).1)⟩
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst x y
      rw [show endgame_parts 0 0 = 0 by simp [endgame_parts],
        s.a_nil, s.b_nil, alice_terminal, bob_terminal]
      exact ⟨rfl, rfl⟩

theorem end_rule (s : Scores) (pool : Pool s) (a : ℕ) (U : Parts) (ha : 0 < a)
    (hu : Good U) (h2 : Bounded 2 (a ::ₘ U)) (least : ∀ b ∈ U, a ≤ b) :
    s.B (a ::ₘ U) 0 = s.A U (a-1) := by
  have ha' := h2 a (Multiset.mem_cons_self a U)
  obtain ⟨x, y, rfl⟩ := endgame_decompose U hu (fun b h => h2 b (Multiset.mem_cons_of_mem h))
  rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl
  · rw [← endgame_one, (endgame_values s pool (x+1) y 0).2,
      (endgame_values s pool x y (1-1)).1]
    exact bobZero_eq_open_one x y
  · cases x with
    | zero =>
      rw [← endgame_two, (endgame_values s pool 0 (y+1) 0).2,
        (endgame_values s pool 0 y (2-1)).1]
      exact bobZero_eq_open_two y
    | succ w =>
      have h := least 1 (by rw [endgame_one]; exact Multiset.mem_cons_self _ _)
      omega

end BobGame
