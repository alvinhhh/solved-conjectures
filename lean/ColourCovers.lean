import Mathlib.Data.Multiset.Count
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-!
A multiset contains sets from a given family, for example all maximal
independent sets. The target T has one fewer member than the current state.
-/

namespace ColourCovers

variable {V : Type} [DecidableEq V]

abbrev Family (V : Type) := Multiset (Finset V)

def hits (P : Family V) (v : V) : ℕ :=
  P.countP fun I => v ∈ I

def enough (w : V → ℕ) (P : Family V) : Prop :=
  ∀ v, w v ≤ hits P v

def positive (P : Family V) : Prop :=
  ∀ v, 0 < hits P v

def valid (ok : Finset V → Prop) (T P : Family V) : Prop :=
  P.card = T.card + 1 ∧ ∀ I ∈ P, ok I

def finalCover (T P : Family V) : Prop :=
  ∃ I : Finset V, P = I ::ₘ T

def Exchange (ok : Finset V → Prop) (T : Family V) (w : V → ℕ) (P Q : Family V) : Prop :=
  valid ok T Q ∧ enough w Q ∧
    ∃ (R : Family V) (I J : Finset V), P = I ::ₘ R ∧ Q = J ::ₘ R

/-- Every exit loses a vertex at its minimum count over the family and T. -/
def blocks (ok : Finset V → Prop) (T : Family V) (F : Family V → Prop) : Prop :=
  (∃ P, F P) ∧ (∀ P, F P → valid ok T P ∧ positive P ∧ ¬finalCover T P) ∧
  ∀ (R : Family V) (I J : Finset V), F (I ::ₘ R) → valid ok T (J ::ₘ R) → ¬ F (J ::ₘ R) →
    ∃ v ∈ I, v ∉ J ∧ hits (I ::ₘ R) v ≤ hits T v ∧
      ∀ P, F P → hits (I ::ₘ R) v ≤ hits P v

/-- Some requirements met by T leave a starting cover unable to reach
any extension of T by single-member replacements. -/
def stuck (ok : Finset V → Prop) (T : Family V) : Prop :=
  ∃ (w : V → ℕ) (P : Family V), (∀ v, 0 < w v) ∧ enough w T ∧ valid ok T P ∧ enough w P ∧
    ∀ Q, Relation.ReflTransGen (Exchange ok T w) P Q → ¬finalCover T Q

variable {ok : Finset V → Prop} {T : Family V}

theorem obstruction_of_stuck (h : stuck ok T) : ∃ F, blocks ok T F := by
  obtain ⟨w, P, hw, ht, hp, hpw, hstop⟩ := h
  let F := Relation.ReflTransGen (Exchange ok T w) P
  have inv : ∀ Q, F Q → valid ok T Q ∧ enough w Q := by
    intro Q hq
    cases hq with
    | refl => exact ⟨hp, hpw⟩
    | tail _ e => exact ⟨e.1, e.2.1⟩
  refine ⟨F, ⟨P, .refl⟩, ?_, ?_⟩
  · intro Q hq
    exact ⟨(inv Q hq).1, fun v => (hw v).trans_le ((inv Q hq).2 v), hstop Q hq⟩
  intro R I J hi hj hout
  have hn : ¬ enough w (J ::ₘ R) := by
    intro hs
    exact hout (.tail hi ⟨hj, hs, R, I, J, rfl, rfl⟩)
  unfold enough at hn
  obtain ⟨v, hv⟩ := not_forall.mp hn
  have hiw := (inv _ hi).2 v
  have hd : v ∈ I ∧ v ∉ J ∧ hits (I ::ₘ R) v = w v := by
    simp only [hits, Multiset.countP_cons] at hiw hv ⊢
    by_cases ha : v ∈ I <;> by_cases hb : v ∈ J <;> simp [ha, hb] at hiw hv ⊢ <;> omega
  exact ⟨v, hd.1, hd.2.1, hd.2.2.le.trans (ht v),
    fun Q hq => hd.2.2.le.trans ((inv Q hq).2 v)⟩

theorem stuck_of_obstruction (ht : positive T) {F : Family V → Prop} (h : blocks ok T F) :
    stuck ok T := by
  classical
  obtain ⟨⟨P, hp⟩, hall, hexit⟩ := h
  let occurs := fun v : V => fun n : ℕ => n = hits T v ∨ ∃ Q, F Q ∧ n = hits Q v
  have ex (v : V) : ∃ n, occurs v n := ⟨_, Or.inl rfl⟩
  let w := fun v => Nat.find (ex v)
  have hw (v : V) : 0 < w v := by
    have hs : occurs v (w v) := Nat.find_spec (ex v)
    rcases hs with h1 | ⟨Q, hq, h1⟩
    · rw [h1]
      exact ht v
    · rw [h1]
      exact (hall Q hq).2.1 v
  have ht' : enough w T := fun v => Nat.find_min' (ex v) (Or.inl rfl)
  have hp' : enough w P := fun v => Nat.find_min' (ex v) (Or.inr ⟨P, hp, rfl⟩)
  refine ⟨w, P, hw, ht', (hall P hp).1, hp', ?_⟩
  intro Q hq
  apply (hall Q _).2.2
  induction hq with
  | refl => exact hp
  | tail _ e ih =>
    obtain ⟨hv, hs, R, I, J, rfl, rfl⟩ := e
    by_contra hout
    obtain ⟨v, hi, hj, hmin, hf⟩ := hexit R I J ih hv hout
    have hle : hits (I ::ₘ R) v ≤ w v := by
      have hm : occurs v (w v) := Nat.find_spec (ex v)
      rcases hm with h1 | ⟨U, hu, h1⟩
      · exact hmin.trans h1.ge
      · exact (hf U hu).trans h1.ge
    have hbad := hle.trans (hs v)
    simp [hits, hi, hj] at hbad
    omega

theorem cover_criterion (ht : positive T) : stuck ok T ↔ ∃ F, blocks ok T F :=
  ⟨obstruction_of_stuck, fun ⟨_, h⟩ => stuck_of_obstruction ht h⟩

end ColourCovers

#print axioms ColourCovers.Family
#print axioms ColourCovers.hits
#print axioms ColourCovers.enough
#print axioms ColourCovers.positive
#print axioms ColourCovers.valid
#print axioms ColourCovers.finalCover
#print axioms ColourCovers.Exchange
#print axioms ColourCovers.blocks
#print axioms ColourCovers.stuck
#print axioms ColourCovers.obstruction_of_stuck
#print axioms ColourCovers.stuck_of_obstruction
#print axioms ColourCovers.cover_criterion
