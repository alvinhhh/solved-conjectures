import Residuated

namespace PiciuDanChirtes.Family

/-- A bounded lattice, with no multiplication or residual assumed. -/
structure BoundedLattice (β : Type) where
  le : β → β → Prop
  bot : β
  top : β
  join : β → β → β
  meet : β → β → β
  refl : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans : ∀ x y z, le x y → le y z → le x z
  bounds : ∀ x, le bot x ∧ le x top
  lub : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z
  glb : ∀ x y z, le z (meet x y) ↔ le z x ∧ le z y

variable {β : Type} (M : BoundedLattice β)

@[simp] theorem bot_le (x : β) : M.le M.bot x := (M.bounds x).1
@[simp] theorem le_top (x : β) : M.le x M.top := (M.bounds x).2
@[simp] theorem base_refl (x : β) : M.le x x := M.refl x

theorem join_eq_right {x y : β} (h : M.le x y) : M.join x y = y := by
  apply M.antisymm
  · exact (M.lub _ _ _).2 ⟨h, M.refl _⟩
  · exact ((M.lub _ _ _).1 (M.refl _)).2

theorem join_eq_left {x y : β} (h : M.le y x) : M.join x y = x := by
  apply M.antisymm
  · exact (M.lub _ _ _).2 ⟨M.refl _, h⟩
  · exact ((M.lub _ _ _).1 (M.refl _)).1

theorem meet_eq_left {x y : β} (h : M.le x y) : M.meet x y = x := by
  apply M.antisymm
  · exact ((M.glb _ _ _).1 (M.refl _)).1
  · exact (M.glb _ _ _).2 ⟨M.refl _, h⟩

theorem meet_eq_right {x y : β} (h : M.le y x) : M.meet x y = y := by
  apply M.antisymm
  · exact ((M.glb _ _ _).1 (M.refl _)).2
  · exact (M.glb _ _ _).2 ⟨h, M.refl _⟩

@[simp] theorem join_bot (x : β) : M.join x M.bot = x := join_eq_left M (bot_le M x)
@[simp] theorem bot_join (x : β) : M.join M.bot x = x := join_eq_right M (bot_le M x)
@[simp] theorem join_self (x : β) : M.join x x = x := join_eq_right M (M.refl x)

/-- The ordinal sum of the given lattice and two new greatest elements. -/
inductive Extension (β : Type) where
  | old : β → Extension β
  | d : Extension β
  | one : Extension β
  deriving Repr

open Extension

def le : Extension β → Extension β → Prop
  | old x, old y => M.le x y
  | old _, d | old _, one | d, d | d, one | one, one => True
  | d, old _ | one, old _ | one, d => False

def join : Extension β → Extension β → Extension β
  | one, _ | _, one => one
  | d, _ | _, d => d
  | old x, old y => old (M.join x y)

def meet : Extension β → Extension β → Extension β
  | one, y => y
  | x, one => x
  | d, y => y
  | x, d => x
  | old x, old y => old (M.meet x y)

def mul : Extension β → Extension β → Extension β
  | one, y => y
  | x, one => x
  | d, d => d
  | _, _ => old M.bot

noncomputable def imp (x y : Extension β) : Extension β := by
  classical
  exact match x, y with
    | one, y => y
    | d, old _ => old M.top
    | d, d | d, one => one
    | old x, old y => if M.le x y then one else d
    | old _, d | old _, one => one

noncomputable def algebra : Algebra (Extension β) where
  le := le M
  bot := old M.bot
  top := one
  join := join M
  meet := meet M
  mul := mul M
  imp := imp M

theorem strict_tops :
    le M (old M.top) d ∧ ¬ le M d (old M.top) ∧ le M d one ∧ ¬ le M one d := by
  simp [le]

open Classical in
theorem multiplication_formula (x y : Extension β) :
    mul M x y = if x = one then y else if y = one then x
      else if x = d ∧ y = d then d else old M.bot := by
  classical
  cases x <;> cases y <;> simp [mul]

open Classical in
theorem residual_formula (x y : Extension β) :
    imp M x y = if x = one then y else if le M x y then one
      else if x = d then old M.top else d := by
  classical
  cases x <;> cases y <;> simp [imp, le]

theorem order_refl (x : Extension β) : le M x x := by
  cases x <;> simp [le]

theorem order_antisymm (x y : Extension β) (h : le M x y) (k : le M y x) : x = y := by
  cases x <;> cases y <;> simp_all [le]
  exact M.antisymm _ _ h k

theorem order_trans (x y z : Extension β) (h : le M x y) (k : le M y z) : le M x z := by
  cases x <;> cases y <;> cases z <;> simp_all [le]
  exact M.trans _ _ _ h k

theorem order_bounds (x : Extension β) : le M (old M.bot) x ∧ le M x one := by
  cases x <;> simp [le]

theorem order_lub (x y z : Extension β) :
    le M (join M x y) z ↔ le M x z ∧ le M y z := by
  cases x <;> cases y <;> cases z <;> simp [join, le, M.lub]

theorem order_glb (x y z : Extension β) :
    le M z (meet M x y) ↔ le M z x ∧ le M z y := by
  cases x <;> cases y <;> cases z <;> simp [meet, le, M.glb]

theorem mul_assoc (x y z : Extension β) : mul M (mul M x y) z = mul M x (mul M y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem mul_comm (x y : Extension β) : mul M x y = mul M y x := by
  cases x <;> cases y <;> rfl

theorem mul_unit (x : Extension β) : mul M x one = x ∧ mul M one x = x := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem adjunction (a x y : Extension β) : le M (mul M a x) y ↔ le M a (imp M x y) := by
  classical
  cases x with
  | one => cases a <;> rfl
  | d => cases a <;> cases y <;> simp [mul, imp, le]
  | old x =>
    cases y with
    | d => cases a <;> simp [mul, imp, le]
    | one => cases a <;> simp [mul, imp, le]
    | old y =>
      by_cases h : M.le x y <;> cases a <;> simp [mul, imp, le, h]

theorem laws : Residuated (algebra M) where
  refl := order_refl M
  antisymm := order_antisymm M
  trans := order_trans M
  bounds := order_bounds M
  lub := order_lub M
  glb := order_glb M
  assoc := mul_assoc M
  comm := mul_comm M
  unit := mul_unit M
  adj := adjunction M

theorem productMeet : ProductMeet (algebra M) := by
  classical
  intro x y
  cases x <;> cases y <;> try rfl
  rename_i x y
  by_cases hxy : M.le x y <;> by_cases hyx : M.le y x <;>
    simp [algebra, imp, hxy, hyx, mul, meet]

/-- Definition 3 evaluated at a single pair. -/
def CombinedAt (x y : Extension β) : Prop :=
  meet M x y = join M (mul M x (imp M (imp M y x) (imp M x y)))
    (mul M y (imp M (imp M x y) (imp M y x)))

theorem comparable_combined (x y : Extension β) (h : le M x y ∨ le M y x) :
    CombinedAt M x y := by
  classical
  cases x <;> cases y <;> simp [CombinedAt, imp, mul, meet, join]
  all_goals
    rename_i x y
    change M.le x y ∨ M.le y x at h
    by_cases hxy : M.le x y
    · by_cases hyx : M.le y x
      · have heq := M.antisymm _ _ hxy hyx
        subst y
        simp [meet_eq_left M hxy]
      · simp [hxy, hyx, meet_eq_left M hxy]
    · have hyx : M.le y x := h.resolve_left hxy
      simp [hxy, hyx, meet_eq_right M hyx]

theorem incomparable_rhs (x y : β) (hxy : ¬ M.le x y) (hyx : ¬ M.le y x) :
    join M (mul M (old x) (imp M (imp M (old y) (old x)) (imp M (old x) (old y))))
      (mul M (old y) (imp M (imp M (old x) (old y)) (imp M (old y) (old x)))) =
      old (M.join x y) := by
  classical
  simp [imp, hxy, hyx, mul, join]

theorem incomparable_not_combined (x y : β) (hxy : ¬ M.le x y) (hyx : ¬ M.le y x) :
    ¬ CombinedAt M (old x) (old y) := by
  intro h
  rw [CombinedAt, incomparable_rhs M x y hxy hyx] at h
  have heq : M.meet x y = M.join x y := Extension.old.inj h
  have hx : M.le x (M.join x y) := ((M.lub _ _ _).1 (M.refl _)).1
  have hy : M.le (M.meet x y) y := ((M.glb _ _ _).1 (M.refl _)).2
  exact hxy (M.trans _ _ _ (heq ▸ hx) hy)

theorem combinedAt_iff_comparable (x y : Extension β) :
    CombinedAt M x y ↔ le M x y ∨ le M y x := by
  classical
  constructor
  · intro h
    cases x <;> cases y <;> simp [le]
    rename_i x y
    by_cases hxy : M.le x y
    · exact Or.inl hxy
    · by_cases hyx : M.le y x
      · exact Or.inr hyx
      · exact False.elim (incomparable_not_combined M x y hxy hyx h)
  · exact comparable_combined M x y

theorem combined_iff_total :
    Combined (algebra M) ↔ ∀ x y, M.le x y ∨ M.le y x := by
  constructor
  · intro h x y
    exact (combinedAt_iff_comparable M (old x) (old y)).1 (h (old x) (old y))
  · intro h x y
    apply comparable_combined M x y
    cases x <;> cases y <;> simp [le, h]

/-- Every bounded lattice with an incomparable pair yields a separation. -/
theorem separation (h : ∃ x y, ¬ M.le x y ∧ ¬ M.le y x) :
    Residuated (algebra M) ∧ ProductMeet (algebra M) ∧ ¬ Combined (algebra M) := by
  refine ⟨laws M, productMeet M, ?_⟩
  rintro hc
  obtain ⟨x, y, hxy, hyx⟩ := h
  exact incomparable_not_combined M x y hxy hyx (hc (old x) (old y))

theorem family_counterexample (h : ∃ x y, ¬ M.le x y ∧ ¬ M.le y x) :
    ∃ (α : Type) (A : Algebra α), Residuated A ∧ ProductMeet A ∧ ¬ Combined A :=
  ⟨Extension β, algebra M, separation M h⟩

end PiciuDanChirtes.Family
