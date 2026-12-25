import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Lexicographic blocking by a common set

The comparison is ordinal. A newly included name precedes every removed
name. The Hare budget is multiplied by the population to avoid rounding.
-/
namespace LexCore
open Finset

def Better {C : Type} (rank : C → ℕ) (W T : Finset C) : Prop :=
  ∃ x ∈ T, x ∉ W ∧ ∀ y ∈ W, y ∉ T → rank x < rank y

def Blocked {C V : Type} [Fintype V] (r : V → C → ℕ) (W : Finset C) : Prop :=
  ∃ (T : Finset C) (S : Finset V), S.Nonempty ∧
    Fintype.card V * T.card ≤ W.card * S.card ∧ ∀ i ∈ S, Better (r i) W T

section Difference
variable {C V : Type} [DecidableEq C]

def diff (W T : Finset C) := (W \ T) ∪ (T \ W)

def OutsideBest (p : C → ℕ) (W B : Finset C) : Prop :=
  ∃ x ∈ B, x ∉ W ∧ ∀ y ∈ B, p x ≤ p y

theorem better_iff_first {p : C → ℕ} (strict : Function.Injective p) (W T : Finset C) :
    Better p W T ↔ OutsideBest p W (diff W T) := by
  constructor
  · rintro ⟨x, ht, ho, win⟩
    have hx : x ∈ diff W T := mem_union_right _ (mem_sdiff.mpr ⟨ht, ho⟩)
    obtain ⟨z, hz, best⟩ := exists_min_image _ p (show (diff W T).Nonempty from ⟨x, hx⟩)
    refine ⟨z, hz, ?_, best⟩
    intro zw
    rcases mem_union.mp hz with h | h
    · exact (not_lt_of_ge (best x hx)) (win z zw (mem_sdiff.mp h).2)
    · exact (mem_sdiff.mp h).2 zw
  · rintro ⟨x, hx, ho, best⟩
    have h : x ∈ T := by
      rcases mem_union.mp hx with hw | ht
      · exact False.elim (ho (mem_sdiff.mp hw).1)
      · exact (mem_sdiff.mp ht).1
    refine ⟨x, h, ho, fun y hy no => ?_⟩
    have le := best y (mem_union_left _ (mem_sdiff.mpr ⟨hy, no⟩))
    exact lt_of_le_of_ne le (fun e => no (strict e ▸ h))

theorem diff_inverse (W B : Finset C) : diff W (diff W B) = B := by
  ext x
  simp only [diff, mem_union, mem_sdiff]
  tauto

theorem diff_card (W B : Finset C) :
    (diff W B).card + (B ∩ W).card = W.card + (B \ W).card := by
  have dis : Disjoint (W \ B) (B \ W) :=
    disjoint_left.mpr (fun _ hh h => (mem_sdiff.mp hh).2 (mem_sdiff.mp h).1)
  have h := card_sdiff_add_card_inter W B
  rw [inter_comm] at h
  rw [diff, card_union_of_disjoint dis]
  omega

theorem blocked_iff_score [Fintype V] (r : V → C → ℕ)
    (strict : ∀ i, Function.Injective (r i)) (W : Finset C) :
    Blocked r W ↔ ∃ (B : Finset C) (S : Finset V), S.Nonempty ∧
      Fintype.card V * W.card + Fintype.card V * (B \ W).card ≤
      Fintype.card V * (B ∩ W).card + W.card * S.card ∧ ∀ i ∈ S, OutsideBest (r i) W B := by
  have score (B : Finset C) := congrArg (Fintype.card V * ·) (diff_card W B)
  simp only [Nat.mul_add] at score
  constructor
  · rintro ⟨T, S, ne, quota, h⟩
    refine ⟨diff W T, S, ne, ?_, fun i hi => (better_iff_first (strict i) W T).mp (h i hi)⟩
    have hs := score (diff W T)
    rw [diff_inverse] at hs
    omega
  · rintro ⟨B, S, ne, quota, h⟩
    refine ⟨diff W B, S, ne, ?_, fun i hi => (better_iff_first (strict i) W _).mpr ?_⟩
    · have hs := score B
      omega
    rw [diff_inverse]
    exact h i hi

end Difference

section Encoding

variable {a b m : ℕ} {V : Type}

abbrev Name (a b m : ℕ) := Fin a ⊕ (Fin b ⊕ Fin m)

def start (a b m : ℕ) : Finset (Name a b m) :=
  univ.image Sum.inl

def extra (a b m : ℕ) : Finset (Name a b m) :=
  (univ : Finset (Fin b)).image (fun d => Sum.inr (Sum.inl d))

def seat (a b m : ℕ) : Finset (Name a b m) :=
  start a b m ∪ extra a b m

def withSet (a b : ℕ) (U : Finset (Fin m)) : Finset (Name a b m) :=
  start a b m ∪ U.image (fun v => Sum.inr (Sum.inr v))

def chosen (T : Finset (Name a b m)) : Finset (Fin m) :=
  univ.filter (fun v => Sum.inr (Sum.inr v) ∈ T)

/-- Each row names a set of acceptable vertices. All ranks are distinct.
A gap in the rank values is immaterial to the strict order. -/
def order (a b : ℕ) (row : Finset (Fin m)) : Name a b m → ℕ
  | .inl i => i.val
  | .inr (.inl d) => a + m + d.val
  | .inr (.inr v) => if v ∈ row then a + v.val else a + m + b + v.val

theorem strict (row : Finset (Fin m)) : Function.Injective (order a b row) := by
  rintro (i | d | v) (j | e | w) eq <;> simp only [order] at eq <;>
    (try split_ifs at eq) <;> simp [Fin.ext_iff] <;> omega

theorem common_first (i : Fin a) (row : Finset (Fin m))
    (x : Fin b ⊕ Fin m) : order a b row (.inl i) < order a b row (.inr x) := by
  cases x <;> simp only [order] <;> (try split_ifs) <;> omega

theorem start_card (a b m : ℕ) : (start a b m).card = a := by
  rw [start, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

theorem seat_card (a b m : ℕ) : (seat a b m).card = a + b := by
  have hd : Disjoint (start a b m) (extra a b m) := by
    apply disjoint_left.mpr
    rintro (i | d | v) <;> simp [start, extra]
  rw [seat, card_union_of_disjoint hd, start_card, extra, card_image_of_injective,
    card_univ, Fintype.card_fin]
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj h)

theorem withSet_card (a b : ℕ) (U : Finset (Fin m)) :
    (withSet a b U).card = a + U.card := by
  have hd : Disjoint (start a b m)
      (U.image (fun v => Sum.inr (Sum.inr v))) := by
    apply disjoint_left.mpr
    rintro (i | d | v) <;> simp [start]
  rw [withSet, card_union_of_disjoint hd, start_card, card_image_of_injective]
  intro i j h
  exact Sum.inr.inj (Sum.inr.inj h)

variable {T : Finset (Name a b m)} {row : Finset (Fin m)}

theorem better_iff (bound : T.card ≤ a + b) :
    Better (order a b row) (seat a b m) T ↔
      start a b m ⊆ T ∧ ∃ v ∈ chosen T, v ∈ row := by
  constructor
  · rintro ⟨x, ht, out, win⟩
    have sub : start a b m ⊆ T := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      by_contra no
      have h := win _ (by simp [seat, start]) no
      rcases x with i' | d
      · exact out (by simp [seat, start])
      · exact (not_lt_of_ge (common_first i row d).le) h
    refine ⟨sub, ?_⟩
    rcases x with i | d | v
    · exact False.elim (out (by simp [seat, start]))
    · exact False.elim (out (by simp [seat, extra]))
    refine ⟨v, by simpa [chosen] using ht, ?_⟩
    by_contra unapproved
    have inc : seat a b m ⊆ T := by
      rintro (i | d | w) hy
      · exact sub (by simp [start])
      · by_contra no
        have h := win _ hy no
        simp only [order, unapproved, ↓reduceIte] at h
        omega
      · simp [seat, start, extra] at hy
    have he := eq_of_subset_of_card_le inc (by rwa [seat_card])
    exact out (he.symm ▸ ht)
  · rintro ⟨sub, v, hv, yes⟩
    refine ⟨.inr (.inr v), by simpa [chosen] using hv, by simp [seat, start, extra], ?_⟩
    rintro (i | d | w) hy no
    · exact False.elim (no (sub (by simp [start])))
    · simp only [order, yes, ↓reduceIte]
      omega
    · simp [seat, start, extra] at hy

theorem chosen_bound (sub : start a b m ⊆ T) (bound : T.card ≤ a + b) :
    (chosen T).card ≤ b := by
  have h : withSet a b (chosen T) ⊆ T := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact sub hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    simpa [chosen] using hv
  have hl := card_le_card h
  rw [withSet_card] at hl
  omega


theorem unanimity {n t s : ℕ} (large : n * b < a + b)
    (prefix_size : a ≤ t) (quota : n * t ≤ (a+b) * s) : n ≤ s := by
  by_contra! h
  have hi := Nat.mul_le_mul_left (a+b) (show s + 1 ≤ n from h)
  rw [Nat.mul_succ, Nat.mul_comm (a+b) n, Nat.mul_add] at hi
  have lo := Nat.mul_le_mul_left n prefix_size
  omega

def Hits (rows : V → Finset (Fin m)) (b : ℕ) : Prop :=
  ∃ U : Finset (Fin m), U.card ≤ b ∧ ∀ i, ∃ v ∈ U, v ∈ rows i

/-- A vertex cover instance is the special case of two-element rows. -/
theorem blocked_iff_hits [Fintype V] [Nonempty V] (rows : V → Finset (Fin m))
    (large : Fintype.card V * b < a + b) :
    Blocked (fun i => order a b (rows i)) (seat a b m) ↔ Hits rows b := by
  constructor
  · rintro ⟨T, S, ne, budget, improves⟩
    rw [seat_card] at budget
    have sn := card_le_univ S
    have tn : T.card ≤ a + b := by
      have adv := budget.trans (Nat.mul_le_mul_left _ sn)
      rw [Nat.mul_comm (a+b)] at adv
      exact Nat.le_of_mul_le_mul_left adv Fintype.card_pos
    obtain ⟨i, hi⟩ := ne
    have sub := ((better_iff tn).mp (improves i hi)).1
    have ct := card_le_card sub
    rw [start_card] at ct
    have eq := eq_of_subset_of_card_le (subset_univ S) (by
      rw [card_univ]
      exact unanimity large ct budget)
    refine ⟨chosen T, chosen_bound sub tn, fun j => ?_⟩
    exact ((better_iff tn).mp (improves j (eq.symm ▸ mem_univ j))).2
  · rintro ⟨U, small, cover⟩
    have size : (withSet a b U).card ≤ a + b := by rw [withSet_card]; omega
    refine ⟨withSet a b U, univ, univ_nonempty, ?_, fun i _ => (better_iff size).mpr ?_⟩
    · rw [seat_card, card_univ, Nat.mul_comm (a+b)]
      exact Nat.mul_le_mul_left _ size
    obtain ⟨v, hv, hrow⟩ := cover i
    exact ⟨subset_union_left, v, by simp [chosen, withSet, hv], hrow⟩

end Encoding
section Axis

variable {C V : Type}

/-- On a restricted set consisting entirely of top candidates, the
single-top-peaked implication applies at every middle candidate. -/
def Peak (r : V → C → ℕ) (axis : C → ℕ) (v : V) (d : C) (U : Finset C) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U,
    (axis d < axis x ∧ axis x < axis y) ∨ (axis y < axis x ∧ axis x < axis d) →
      r v x < r v y

theorem opposite_sides {r : V → C → ℕ} {axis : C → ℕ}
    {l h : V} {d x y : C} {U : Finset C}
    (hl : Peak r axis l d U) (hh : Peak r axis h d U) (hx : x ∈ U) (hy : y ∈ U)
    (dx : axis d ≠ axis x) (dy : axis d ≠ axis y) (xy : axis x ≠ axis y)
    (left : r l x < r l y) (right : r h y < r h x) :
    (axis x < axis d ↔ axis d < axis y) := by
  have a := hh x hx y hy
  have b := hl y hy x hx
  omega

/-- Two voters with peak d cannot have reverse preferences over three
other names on an axis. In the path argument the names are winners in
three intermediate blocks whose voters all place their winner above d. -/
theorem no_reverse_three {r : V → C → ℕ} {axis : C → ℕ}
    {l h : V} {d x y z : C} {U : Finset C} (inj : Function.Injective axis)
    (hl : Peak r axis l d U) (hh : Peak r axis h d U)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (ldx : r l d < r l x) (lxy : r l x < r l y) (lyz : r l y < r l z)
    (hzy : r h z < r h y) (hyx : r h y < r h x) : False := by
  have diff : ∀ u v, r l u < r l v → axis u ≠ axis v :=
    fun _ _ lt eq => (ne_of_lt lt) (congrArg (r l) (inj eq))
  have ldy := ldx.trans lxy
  have ldz := ldy.trans lyz
  have lxz := lxy.trans lyz
  have a := opposite_sides hl hh hx hy (diff _ _ ldx) (diff _ _ ldy) (diff _ _ lxy) lxy hyx
  have b := opposite_sides hl hh hx hz (diff _ _ ldx) (diff _ _ ldz) (diff _ _ lxz) lxz
    (hzy.trans hyx)
  have c := opposite_sides hl hh hy hz (diff _ _ ldy) (diff _ _ ldz) (diff _ _ lyz) lyz hzy
  have dy := diff _ _ ldy
  omega

end Axis

/-- A four-position test for the first occurrence on a path. -/
theorem first_charge {u : ℕ → Prop}
    (gap : ∀ p q, p + 3 < q → u p → u q → ¬ u (q-1) → ¬ u (q-2) → ¬ u (q-3) → False)
    (q : ℕ) (yes : u q) :
    (∀ j, j < q → q ≤ j + 3 → ¬ u j) ↔ ∀ j, j < q → ¬ u j := by
  refine ⟨?_, fun h j lt _ => h j lt⟩
  intro h j lt old
  by_cases s : q ≤ j + 3
  · exact h j lt s old
  exact gap j q (by omega) old yes (h _ (by omega) (by omega))
    (h _ (by omega) (by omega)) (h _ (by omega) (by omega))

end LexCore

#print axioms LexCore.Better
#print axioms LexCore.Blocked
#print axioms LexCore.diff
#print axioms LexCore.OutsideBest
#print axioms LexCore.better_iff_first
#print axioms LexCore.diff_inverse
#print axioms LexCore.diff_card
#print axioms LexCore.blocked_iff_score
#print axioms LexCore.Name
#print axioms LexCore.start
#print axioms LexCore.extra
#print axioms LexCore.seat
#print axioms LexCore.withSet
#print axioms LexCore.chosen
#print axioms LexCore.order
#print axioms LexCore.strict
#print axioms LexCore.common_first
#print axioms LexCore.start_card
#print axioms LexCore.seat_card
#print axioms LexCore.withSet_card
#print axioms LexCore.better_iff
#print axioms LexCore.chosen_bound
#print axioms LexCore.unanimity
#print axioms LexCore.Hits
#print axioms LexCore.blocked_iff_hits
#print axioms LexCore.Peak
#print axioms LexCore.opposite_sides
#print axioms LexCore.no_reverse_three
#print axioms LexCore.first_charge
