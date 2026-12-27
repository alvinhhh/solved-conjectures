import CollisionShrink
import Mathlib.Data.Fintype.Sum

/-! Finite obstruction test for paired histograms of ternary linear forms. -/

namespace OrderCollision

open Finset

variable {ι : Type} [Fintype ι]

def join (a b : ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim a b

omit [Fintype ι] in
theorem join_ternary {a b : ι → ℤ} (ha : ternary a) (hb : ternary b) :
    ternary (join a b) := by
  rintro (i | i)
  · exact ha i
  · exact hb i

theorem join_value (a b x y : ι → ℤ) :
    value (join a b) (join x y) = value a x + value b y := by
  unfold value
  rw [Fintype.sum_sum_type]
  rfl

theorem join_shrinks {x y x' y' : ι → ℤ}
    (h : shrinks (join x y) (join x' y')) {a b : ι → ℤ} (ha : ternary a) (hb : ternary b) :
    Contracts (value a x + value b y) (value a x' + value b y') := by
  have g := h.2 _ (join_ternary ha hb)
  rw [join_value, join_value] at g
  exact g

omit [Fintype ι] in
theorem neg_ternary {a : ι → ℤ} (ha : ternary a) : ternary (-a) := by
  intro i
  simpa only [Pi.neg_apply, abs_neg] using ha i

theorem neg_value (a x : ι → ℤ) : value (-a) x = -value a x := by
  simp only [value, Pi.neg_apply, neg_mul, sum_neg_distrib]

omit [Fintype ι] in
theorem zero_ternary : ternary (0 : ι → ℤ) := by
  intro i
  simp

theorem zero_value (x : ι → ℤ) : value 0 x = 0 := by simp [value]

theorem paired_zero {x y x' y' : ι → ℤ}
    (h : shrinks (join x y) (join x' y')) {a b : ι → ℤ}
    (ha : ternary a) (hb : ternary b) :
    value a x' = value b y' ↔ value a x = value b y := by
  have z := (join_shrinks h ha (neg_ternary hb)).zero
  rw [neg_value, neg_value] at z
  omega

theorem paired_abs {x y x' y' : ι → ℤ}
    (h : shrinks (join x y) (join x' y')) {a b : ι → ℤ}
    (ha : ternary a) (hb : ternary b) :
    |value a x'| = |value b y'| ↔ |value a x| = |value b y| := by
  have z := (join_shrinks h ha hb).zero
  have j := paired_zero h ha hb
  rw [abs_eq_abs, abs_eq_abs]
  omega

theorem pair_compress (x y : ι → ℤ) :
    ∃ x' y', shrinks (join x y) (join x' y') ∧
      (∀ i, |x' i| ≤ (radius (ι ⊕ ι) : ℤ)) ∧
      ∀ i, |y' i| ≤ (radius (ι ⊕ ι) : ℤ) := by
  obtain ⟨w, h, hw⟩ := compress (join x y)
  let a := fun i => w (Sum.inl i)
  let b := fun i => w (Sum.inr i)
  have hjoin : join a b = w := by
    funext i
    cases i <;> rfl
  exact ⟨a,b, by rw [hjoin]; exact h, fun i => hw (.inl i), fun i => hw (.inr i)⟩

/-- Coordinates are indexed by chords, constraints by cycles, observations by records.
The two entries in a record's tag are the cycle and fixed-point counts. -/
structure Table (I C R : Type) where
  parity : I → ℤ
  limit : C → ℤ
  cycle : C → I → ℤ
  flow : R → I → ℤ
  tag : R → ℕ × ℕ
  cycle_ok : ∀ c, ternary (cycle c)
  flow_ok : ∀ p, ternary (flow p)

variable {C R : Type} (D : Table ι C R)

def allowed (x : ι → ℤ) : Prop :=
  (∀ i, x i % 2 = D.parity i % 2) ∧
    ∀ c, |value (D.cycle c) x| ≤ D.limit c

def equalCounts (x y : ι → ℤ) : Prop :=
  ∃ e : R ≃ R, ∀ p, D.tag p = D.tag (e p) ∧ value (D.flow p) x = value (D.flow (e p)) y

def collision (x y : ι → ℤ) : Prop :=
  allowed D x ∧ allowed D y ∧ equalCounts D x y ∧
    ∃ c, |value (D.cycle c) x| ≠ |value (D.cycle c) y|

theorem collision_survives {x y x' y' : ι → ℤ}
    (h : shrinks (join x y) (join x' y')) (e : collision D x y) :
    collision D x' y' := by
  obtain ⟨⟨px, bx⟩, ⟨py, by'⟩, ⟨f, hf⟩, c, hc⟩ := e
  refine ⟨⟨fun i => (h.1 (.inl i)).trans (px i), ?_⟩,
          ⟨fun i => (h.1 (.inr i)).trans (py i), ?_⟩, ⟨f, ?_⟩, c, ?_⟩
  · intro j
    have le := (join_shrinks h (D.cycle_ok j) zero_ternary).size
    rw [zero_value, zero_value, add_zero, add_zero] at le
    exact le.trans (bx j)
  · intro j
    have le := (join_shrinks h zero_ternary (D.cycle_ok j)).size
    rw [zero_value, zero_value, zero_add, zero_add] at le
    exact le.trans (by' j)
  · intro p
    exact ⟨(hf p).1, (paired_zero h (D.flow_ok p) (D.flow_ok (f p))).mpr (hf p).2⟩
  · exact fun bad => hc ((paired_abs h (D.cycle_ok c) (D.cycle_ok c)).mp bad)

/-- It suffices to test the fixed box depending only on the number of coordinates. -/
theorem collision_box :
    (∃ x y, collision D x y) ↔
      ∃ x y, collision D x y ∧
        (∀ i, |x i| ≤ (radius (ι ⊕ ι) : ℤ)) ∧
        ∀ i, |y i| ≤ (radius (ι ⊕ ι) : ℤ) := by
  constructor
  · rintro ⟨x, y, e⟩
    obtain ⟨x', y', h, hx, hy⟩ := pair_compress x y
    exact ⟨x', y', collision_survives D h e, hx, hy⟩
  · rintro ⟨x, y, h, _⟩
    exact ⟨x, y, h⟩

end OrderCollision
