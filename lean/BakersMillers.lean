import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Full participation for the two-cost exact-cover instances. Profiles
give regular sites only. Both home and all other regular sites are deviations. -/

namespace BakersMillers
open Finset
variable {B M S : Type*} [Fintype B] [Fintype M] [DecidableEq B] [DecidableEq S]
variable {T : S → Finset B} {f : B → S} {g : M → S}

def here {A : Type*} [Fintype A] (a : A → S) (s : S) : Finset A := univ.filter (a · = s)

@[simp] theorem mem_here {A : Type*} [Fintype A] {a : A → S} {s : S} {i : A} :
    i ∈ here a s ↔ a i = s := by simp [here]

def price (T : S → Finset B) (i : B) (s : S) : ℚ := if i ∈ T s then 1/4 else 5/2

def gross {A D : Type*} [Fintype A] [Fintype D] (a : A → S) (d : D → S)
    (s : S) (extra : ℕ) : ℚ :=
  ((here d s).card : ℚ) / ((here a s).card + extra : ℕ)

def Nash (rel : ℚ → ℚ → Prop) (T : S → Finset B) (f : B → S) (g : M → S) : Prop :=
  (∀ i, let u := gross f g (f i) 0 - price T i (f i)
        rel 0 u ∧ ∀ s, s ≠ f i → rel (gross f g s 1 - price T i s) u) ∧
  (∀ j, let u := gross g f (g j) 0 - 5/2
        rel 0 u ∧ ∀ s, s ≠ g j → rel (gross g f s 1 - 5/2) u)

/-- A labelled selection of one triple per miller, covering each baker once. -/
def Cover (T : S → Finset B) (g : M → S) := ∀ i, ∃! j, i ∈ T (g j)

omit [Fintype B] [Fintype M] [DecidableEq B] [DecidableEq S] in
theorem high_cost {a d : ℕ} (ha : 0 < a) (h : (0 : ℚ) ≤ (d : ℚ)/(a : ℚ) - 5/2) :
    5*a ≤ 2*d := by
  have hq : 0 < (a : ℚ) := by exact_mod_cast ha
  have he := (le_div_iff₀ hq).mp (sub_nonneg.mp h)
  have hm : 5*(a : ℚ) ≤ 2*(d : ℚ) := by linarith
  exact_mod_cast hm

theorem baker_needs_miller (h : Nash (· ≤ ·) T f g) (i : B) :
    (here g (f i)).Nonempty := by
  by_contra he
  have z := Finset.not_nonempty_iff_eq_empty.mp he
  have hu := (h.1 i).1
  simp only [gross, z, card_empty, Nat.cast_zero, zero_div, price] at hu
  split at hu <;> norm_num at hu

theorem miller_room (h : Nash (· ≤ ·) T f g) (j : M) :
    5*(here g (g j)).card ≤ 2*(here f (g j)).card := by
  apply high_cost (card_pos.mpr ⟨j,mem_here.mpr rfl⟩)
  simpa only [gross, Nat.add_zero] using (h.2 j).1

theorem listed (h : Nash (· ≤ ·) T f g) (i : B) : i ∈ T (f i) := by
  by_contra hn
  obtain ⟨j,hj⟩ := baker_needs_miller h i
  have hm := miller_room h j
  rw [mem_here.mp hj] at hm
  have hp : 0 < (here f (f i)).card := card_pos.mpr ⟨i,mem_here.mpr rfl⟩
  have hu : 5*(here f (f i)).card ≤ 2*(here g (f i)).card := by
    apply high_cost hp
    simpa only [gross, Nat.add_zero, price, hn, ↓reduceIte] using (h.1 i).1
  omega

theorem shape (triple : ∀ s, (T s).card = 3) (h : Nash (· ≤ ·) T f g) (j : M) :
    here f (g j) = T (g j) ∧ (here g (g j)).card = 1 := by
  have hs : here f (g j) ⊆ T (g j) := by
    intro i hi
    rw [← mem_here.mp hi]
    exact listed h i
  have le := card_le_card hs
  have hm := miller_room h j
  have hp : 0 < (here g (g j)).card := card_pos.mpr ⟨j,mem_here.mpr rfl⟩
  have he := triple (g j)
  exact ⟨eq_of_subset_of_card_le hs (by omega), by omega⟩

theorem cover_of_nash (triple : ∀ s, (T s).card = 3) (h : Nash (· ≤ ·) T f g) :
    Cover T g := by
  intro i
  obtain ⟨j,hj⟩ := baker_needs_miller h i
  have eq := mem_here.mp hj
  refine ⟨j,?_,?_⟩
  · change i ∈ T (g j)
    rw [eq]; exact listed h i
  intro k hk
  rw [← (shape triple h k).1] at hk
  have he : g k = g j := (mem_here.mp hk).symm.trans eq.symm
  exact Finset.card_le_one.mp (shape triple h j).2.le k (mem_here.mpr he) j (mem_here.mpr rfl)

theorem strict_of_shape (triple : ∀ s, (T s).card = 3)
    (place : ∀ i, ∃ j, g j = f i)
    (rooms : ∀ j, here f (g j) = T (g j) ∧ (here g (g j)).card = 1) :
    Nash (· < ·) T f g := by
  have sites (s : S) :
      ((here f s).card = 3 ∧ (here g s).card = 1) ∨
      ((here f s).card = 0 ∧ (here g s).card = 0) := by
    by_cases he : ∃ j, g j = s
    · obtain ⟨j,rfl⟩ := he
      exact Or.inl ⟨by rw [(rooms j).1,triple],(rooms j).2⟩
    · right
      constructor
      · apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨j,hj⟩ := place i
        exact he ⟨j,hj.trans (mem_here.mp hi)⟩
      · apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        exact fun j hj => he ⟨j,mem_here.mp hj⟩
  constructor
  · intro i
    obtain ⟨j,hj⟩ := place i
    have hi : i ∈ T (g j) := by rw [← (rooms j).1]; exact mem_here.mpr hj.symm
    have own : gross f g (f i) 0 - price T i (f i) = 1/12 := by
      rw [← hj]
      norm_num [gross,price,hi,(rooms j).1,(rooms j).2,triple]
    dsimp only
    rw [own]
    refine ⟨by norm_num,?_⟩
    intro s _
    have hp : (1 : ℚ)/4 ≤ price T i s := by unfold price; split <;> norm_num
    rcases sites s with ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [gross,a,b] <;> linarith
  · intro j
    have own : gross g f (g j) 0 - 5/2 = 1/2 := by
      norm_num [gross,(rooms j).1,(rooms j).2,triple]
    dsimp only
    rw [own]
    refine ⟨by norm_num,?_⟩
    intro s _
    rcases sites s with ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [gross,a,b]

theorem nash_strict (triple : ∀ s, (T s).card = 3) (h : Nash (· ≤ ·) T f g) :
    Nash (· < ·) T f g := by
  apply strict_of_shape triple _ (shape triple h)
  intro i
  obtain ⟨j,hj⟩ := baker_needs_miller h i
  exact ⟨j,mem_here.mp hj⟩

omit [Fintype B] [Fintype M] [DecidableEq B] [DecidableEq S] in
theorem injective_cover (triple : ∀ s, (T s).card = 3) (h : Cover T g) :
    Function.Injective g := by
  intro j k eq
  have hp : 0 < (T (g j)).card := by rw [triple]; decide
  obtain ⟨i,hi⟩ := card_pos.mp hp
  exact (h i).unique hi (by rw [← eq]; exact hi)

theorem strict_of_cover (triple : ∀ s, (T s).card = 3) (h : Cover T g) :
    ∃ f, Nash (· < ·) T f g := by
  classical
  choose a ha using (fun i => (h i).exists)
  let f := fun i => g (a i)
  refine ⟨f,strict_of_shape triple (fun i => ⟨a i,rfl⟩) ?_⟩
  intro j
  constructor
  · ext i
    rw [mem_here]
    constructor
    · intro eq
      change g (a i) = g j at eq
      rw [← eq]
      exact ha i
    · intro hij
      exact congrArg g ((h i).unique (ha i) hij)
  · have he : here g (g j) = {j} := by
      ext k
      rw [mem_here,mem_singleton]
      exact ⟨fun eq => injective_cover triple h eq, congrArg g⟩
    rw [he,card_singleton]

theorem full_participation (triple : ∀ s, (T s).card = 3) (g : M → S) :
    Cover T g ↔ ∃ f, Nash (· ≤ ·) T f g := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := strict_of_cover triple h
    exact ⟨f,fun i => ⟨(hf.1 i).1.le,fun s hs => ((hf.1 i).2 s hs).le⟩,
      fun j => ⟨(hf.2 j).1.le,fun s hs => ((hf.2 j).2 s hs).le⟩⟩
  · rintro ⟨f,h⟩
    exact cover_of_nash triple h

/-- After the millers have been placed there is at most one baker response
that completes the profile to a full equilibrium. -/
theorem unique_completion (triple : ∀ s, (T s).card = 3) {f' : B → S}
    (h : Nash (· ≤ ·) T f g) (h' : Nash (· ≤ ·) T f' g) : f = f' := by
  funext i
  obtain ⟨j,hj⟩ := baker_needs_miller h i
  have he := mem_here.mp hj
  have hi : i ∈ here f' (g j) := by rw [(shape triple h' j).1,he]; exact listed h i
  exact he.symm.trans (mem_here.mp hi).symm

omit [DecidableEq S] in
/-- Including the occupied site in an entry maximum is harmless. -/
theorem entry_test (s : S) (pay : ℚ) (entry : S → ℚ) (bound : ℚ)
    (own : entry s ≤ pay) (greatest : ∀ t, entry t ≤ bound)
    (attained : ∃ t, entry t = bound) :
    (∀ t, t ≠ s → entry t ≤ pay) ↔ bound ≤ pay := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := attained
    by_cases he : t = s
    · rw [he]; exact own
    · exact h t he
  · exact fun h t _ => (greatest t).trans h

theorem extra_competitor (b m c : ℚ) (hb : 0 < b) (hm : 0 ≤ m) :
    m/(b+1)-c ≤ m/b-c := by
  have hp : 0 < b + 1 := by linarith
  have e : m/(b+1) ≤ m/b := (div_le_div_iff₀ hp hb).mpr (by linarith)
  linarith

theorem sorted_swap {small large first last : ℚ}
    (h : small ≤ large) (fit : large ≤ first) (inc : first ≤ last) :
    small ≤ first ∧ large ≤ last := ⟨h.trans fit, fit.trans inc⟩

#print axioms high_cost
#print axioms baker_needs_miller
#print axioms miller_room
#print axioms listed
#print axioms shape
#print axioms cover_of_nash
#print axioms strict_of_shape
#print axioms nash_strict
#print axioms injective_cover
#print axioms strict_of_cover
#print axioms full_participation
#print axioms unique_completion
#print axioms entry_test
#print axioms extra_competitor
#print axioms sorted_swap

end BakersMillers
