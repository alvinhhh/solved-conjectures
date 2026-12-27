import FashionLayout
import Mathlib.Data.Nat.Find

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ

structure Box where
  lo : Triple
  hi : Triple
  n : ℤ

structure Box.Contains (B : Box) (x : Triple) : Prop where
  lo_a : B.lo.a ≤ x.a
  hi_a : x.a ≤ B.hi.a
  lo_b : B.lo.b ≤ x.b
  hi_b : x.b ≤ B.hi.b
  lo_c : B.lo.c ≤ x.c
  hi_c : x.c ≤ B.hi.c
  sum : x.a + x.b + x.c = B.n

structure Box.Tight (B : Box) : Prop where
  a_le : B.lo.a ≤ B.hi.a
  b_le : B.lo.b ≤ B.hi.b
  c_le : B.lo.c ≤ B.hi.c
  ab_lo : B.lo.a + B.lo.b + B.hi.c ≤ B.n
  ab_hi : B.n ≤ B.hi.a + B.hi.b + B.lo.c
  bc_lo : B.lo.b + B.lo.c + B.hi.a ≤ B.n
  bc_hi : B.n ≤ B.hi.b + B.hi.c + B.lo.a
  ca_lo : B.lo.c + B.lo.a + B.hi.b ≤ B.n
  ca_hi : B.n ≤ B.hi.c + B.hi.a + B.lo.b

def Box.aggregateOn (s : Finset A) (B : A → Box) : Box :=
  ⟨⟨∑ i ∈ s, (B i).lo.a, ∑ i ∈ s, (B i).lo.b, ∑ i ∈ s, (B i).lo.c⟩,
   ⟨∑ i ∈ s, (B i).hi.a, ∑ i ∈ s, (B i).hi.b, ∑ i ∈ s, (B i).hi.c⟩,
   ∑ i ∈ s, (B i).n⟩

def Box.aggregate (B : I → Box) : Box := Box.aggregateOn Finset.univ B

namespace Box

/-- Sum of the interval endpoints and the prescribed totals. -/
def combine (P Q : Box) : Box :=
  ⟨⟨P.lo.a + Q.lo.a, P.lo.b + Q.lo.b, P.lo.c + Q.lo.c⟩,
   ⟨P.hi.a + Q.hi.a, P.hi.b + Q.hi.b, P.hi.c + Q.hi.c⟩,
   P.n + Q.n⟩

theorem add_lower {a b c n d e f m : ℤ}
    (h : a + b + c ≤ n) (k : d + e + f ≤ m) :
    (a + d) + (b + e) + (c + f) ≤ n + m := by omega

theorem add_upper {a b c n d e f m : ℤ}
    (h : n ≤ a + b + c) (k : m ≤ d + e + f) :
    n + m ≤ (a + d) + (b + e) + (c + f) := by omega

theorem combine_tight {P Q : Box} (hp : P.Tight) (hq : Q.Tight) :
    (P.combine Q).Tight :=
  ⟨add_le_add hp.a_le hq.a_le, add_le_add hp.b_le hq.b_le, add_le_add hp.c_le hq.c_le,
   add_lower hp.ab_lo hq.ab_lo, add_upper hp.ab_hi hq.ab_hi,
   add_lower hp.bc_lo hq.bc_lo, add_upper hp.bc_hi hq.bc_hi,
   add_lower hp.ca_lo hq.ca_lo, add_upper hp.ca_hi hq.ca_hi⟩

theorem aggregateOn_insert {s : Finset A} {i : A} (hi : i ∉ s) (B : A → Box) :
    aggregateOn (insert i s) B = (B i).combine (aggregateOn s B) := by
  simp only [aggregateOn, combine, Finset.sum_insert hi]

theorem aggregateOn_tight {B : A → Box} (s : Finset A) (h : ∀ i, (B i).Tight) :
    (aggregateOn s B).Tight := by
  induction s using Finset.induction_on with
  | empty => constructor <;> simp [aggregateOn]
  | @insert i s hi ih =>
    rw [aggregateOn_insert hi]
    exact combine_tight (h i) ih

theorem aggregate_tight {B : I → Box} (h : ∀ i, (B i).Tight) :
    (aggregate B).Tight :=
  aggregateOn_tight Finset.univ h

theorem sum_corners (p : ℤ → Prop) {a a' b b' c c' x y z : ℤ}
    (hx : x = a ∨ x = a') (hy : y = b ∨ y = b') (hz : z = c ∨ z = c')
    (h000 : p (a + b + c)) (h001 : p (a + b + c'))
    (h010 : p (a + b' + c)) (h011 : p (a + b' + c'))
    (h100 : p (a' + b + c)) (h101 : p (a' + b + c'))
    (h110 : p (a' + b' + c)) (h111 : p (a' + b' + c')) :
    p (x + y + z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> assumption

theorem max_alt (a b : ℤ) : max a b = a ∨ max a b = b :=
  (le_total b a).imp max_eq_left max_eq_right

theorem min_alt (a b : ℤ) : min a b = a ∨ min a b = b :=
  (le_total a b).imp min_eq_left min_eq_right

theorem lower_sum {P Q : Box} {x : Triple}
    (hp : P.Tight) (hq : Q.Tight) (hx : (P.combine Q).Contains x) :
    max P.lo.a (x.a - Q.hi.a) + max P.lo.b (x.b - Q.hi.b) +
      max P.lo.c (x.c - Q.hi.c) ≤ P.n := by
  rcases hp with ⟨_, _, pc, pab, _, pbc, _, pca, _⟩
  rcases hq with ⟨_, _, qc, _, qAB, _, qBC, _, qCA⟩
  rcases hx with ⟨la, ua, lb, ub, lc, uc, hs⟩
  dsimp only [combine] at la ua lb ub lc uc hs
  refine sum_corners (fun t => t ≤ P.n) (max_alt _ _) (max_alt _ _) (max_alt _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

theorem upper_sum {P Q : Box} {x : Triple}
    (hp : P.Tight) (hq : Q.Tight) (hx : (P.combine Q).Contains x) :
    P.n ≤ min P.hi.a (x.a - Q.lo.a) + min P.hi.b (x.b - Q.lo.b) +
      min P.hi.c (x.c - Q.lo.c) := by
  rcases hp with ⟨_, _, pc, _, pAB, _, pBC, _, pCA⟩
  rcases hq with ⟨_, _, qc, qab, _, qbc, _, qca, _⟩
  rcases hx with ⟨la, ua, lb, ub, lc, uc, hs⟩
  dsimp only [combine] at la ua lb ub lc uc hs
  refine sum_corners (fun t => P.n ≤ t) (min_alt _ _) (min_alt _ _) (min_alt _ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

theorem fill_pair {a a' b b' n : ℤ} (ha : a ≤ a') (hb : b ≤ b')
    (hl : a + b ≤ n) (hu : n ≤ a' + b') :
    ∃ x : ℤ, a ≤ x ∧ x ≤ a' ∧ b ≤ n - x ∧ n - x ≤ b' := by
  by_cases h : a + b' ≤ n
  · exact ⟨n - b', by omega, by omega, by omega, by omega⟩
  · exact ⟨a, le_rfl, ha, by omega, by omega⟩

/-- A sum between the sums of the endpoints occurs in the integer box. -/
theorem exists_contains {B : Box}
    (ha : B.lo.a ≤ B.hi.a) (hb : B.lo.b ≤ B.hi.b) (hc : B.lo.c ≤ B.hi.c)
    (hl : B.lo.a + B.lo.b + B.lo.c ≤ B.n)
    (hu : B.n ≤ B.hi.a + B.hi.b + B.hi.c) : ∃ x, B.Contains x := by
  rw [add_assoc] at hl hu
  obtain ⟨a, la, ua, l, u⟩ := fill_pair ha (add_le_add hb hc) hl hu
  obtain ⟨b, lb, ub, lc, uc⟩ := fill_pair hb hc l u
  refine ⟨⟨a, b, B.n - a - b⟩, la, ua, lb, ub, lc, uc, ?_⟩
  change a + b + (B.n - a - b) = B.n
  omega

theorem overlap {p p' q q' x : ℤ} (hp : p ≤ p') (hq : q ≤ q')
    (hl : p + q ≤ x) (hu : x ≤ p' + q') :
    max p (x - q') ≤ min p' (x - q) :=
  le_min (max_le hp (by omega)) (max_le (by omega) (by omega))

theorem unpack {p p' q q' x y : ℤ}
    (hl : max p (x - q') ≤ y) (hu : y ≤ min p' (x - q)) :
    p ≤ y ∧ y ≤ p' ∧ q ≤ x - y ∧ x - y ≤ q' := by
  obtain ⟨lp, lq⟩ := max_le_iff.mp hl
  obtain ⟨up, uq⟩ := le_min_iff.mp hu
  exact ⟨lp, up, by omega, by omega⟩

def intersection (P Q : Box) (x : Triple) : Box :=
  ⟨⟨max P.lo.a (x.a - Q.hi.a), max P.lo.b (x.b - Q.hi.b), max P.lo.c (x.c - Q.hi.c)⟩,
   ⟨min P.hi.a (x.a - Q.lo.a), min P.hi.b (x.b - Q.lo.b), min P.hi.c (x.c - Q.lo.c)⟩,
   P.n⟩

/-- Intersect the first box with the reflection of the second about x/2. -/
theorem split_two {P Q : Box} {x : Triple}
    (hp : P.Tight) (hq : Q.Tight) (hx : (P.combine Q).Contains x) :
    ∃ y z : Triple, P.Contains y ∧ Q.Contains z ∧
      y.a + z.a = x.a ∧ y.b + z.b = x.b ∧ y.c + z.c = x.c := by
  obtain ⟨y, hy⟩ := exists_contains (B := intersection P Q x)
    (overlap hp.a_le hq.a_le hx.lo_a hx.hi_a)
    (overlap hp.b_le hq.b_le hx.lo_b hx.hi_b)
    (overlap hp.c_le hq.c_le hx.lo_c hx.hi_c)
    (lower_sum hp hq hx) (upper_sum hp hq hx)
  obtain ⟨la, ua, ra, sa⟩ := unpack hy.lo_a hy.hi_a
  obtain ⟨lb, ub, rb, sb⟩ := unpack hy.lo_b hy.hi_b
  obtain ⟨lc, uc, rc, sc⟩ := unpack hy.lo_c hy.hi_c
  have sy : y.a + y.b + y.c = P.n := hy.sum
  have sx : x.a + x.b + x.c = P.n + Q.n := hx.sum
  refine ⟨y, ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩,
    ⟨la, ua, lb, ub, lc, uc, sy⟩, ⟨ra, sa, rb, sb, rc, sc, ?_⟩, ?_, ?_, ?_⟩
  · change (x.a - y.a) + (x.b - y.b) + (x.c - y.c) = Q.n
    omega
  · change y.a + (x.a - y.a) = x.a
    omega
  · change y.b + (x.b - y.b) = x.b
    omega
  · change y.c + (x.c - y.c) = x.c
    omega

theorem realizeOn {B : A → Box} (s : Finset A) {x : Triple}
    (h : ∀ i, (B i).Tight) (hx : (aggregateOn s B).Contains x) :
    ∃ y : A → Triple, (∀ i ∈ s, (B i).Contains (y i)) ∧
      (∑ i ∈ s, (y i).a) = x.a ∧ (∑ i ∈ s, (y i).b) = x.b ∧
      (∑ i ∈ s, (y i).c) = x.c := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rcases hx with ⟨la, ua, lb, ub, lc, uc, _⟩
    simp only [aggregateOn, Finset.sum_empty] at la ua lb ub lc uc
    refine ⟨fun _ => ⟨0, 0, 0⟩, by simp, ?_⟩
    simp only [Finset.sum_empty]
    exact ⟨le_antisymm la ua, le_antisymm lb ub, le_antisymm lc uc⟩
  | @insert i s hi ih =>
    rw [aggregateOn_insert hi] at hx
    obtain ⟨p, q, hp, hq, ha, hb, hc⟩ := split_two (h i) (aggregateOn_tight s h) hx
    obtain ⟨y, hy, ya, yb, yc⟩ := @ih q hq
    let g : A → Triple := fun j => if j = i then p else y j
    have gi : g i = p := ite_eq_left rfl
    have gs (j : A) (hj : j ∈ s) : g j = y j := by
      have hji : j ≠ i := by
        intro e
        exact hi (e ▸ hj)
      exact ite_eq_right hji
    have total (f : Triple → ℤ) :
        (∑ j ∈ insert i s, f (g j)) = f p + ∑ j ∈ s, f (y j) := by
      rw [Finset.sum_insert hi, gi]
      exact congrArg (fun t => f p + t) (Finset.sum_congr rfl fun j hj => congrArg f (gs j hj))
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [gi]
        exact hp
      · rw [gs j hj']
        exact hy j hj'
    · rw [total Triple.a, ya, ha]
    · rw [total Triple.b, yb, hb]
    · rw [total Triple.c, yc, hc]

/-- Every integer point of the aggregate is the sum of one point per row. -/
theorem realize {B : I → Box} {x : Triple}
    (h : ∀ i, (B i).Tight) (hx : (aggregate B).Contains x) :
    ∃ y : I → Triple, (∀ i, (B i).Contains (y i)) ∧
      (∑ i, (y i).a) = x.a ∧ (∑ i, (y i).b) = x.b ∧ (∑ i, (y i).c) = x.c := by
  obtain ⟨y, hy, ha, hb, hc⟩ := realizeOn Finset.univ h hx
  exact ⟨y, fun i => hy i (Finset.mem_univ i), ha, hb, hc⟩

/-- The integer points of the aggregate are exactly the coordinatewise sums. -/
theorem contains_aggregate_iff {B : I → Box} {x : Triple} (h : ∀ i, (B i).Tight) :
    (aggregate B).Contains x ↔
      ∃ y : I → Triple, (∀ i, (B i).Contains (y i)) ∧
        (∑ i, (y i).a) = x.a ∧ (∑ i, (y i).b) = x.b ∧ (∑ i, (y i).c) = x.c := by
  refine ⟨realize h, ?_⟩
  rintro ⟨y, hy, ha, hb, hc⟩
  constructor
  · rw [← ha]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).lo_a)
  · rw [← ha]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).hi_a)
  · rw [← hb]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).lo_b)
  · rw [← hb]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).hi_b)
  · rw [← hc]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).lo_c)
  · rw [← hc]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hy i).hi_c)
  · rw [← ha, ← hb, ← hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (hy i).sum)

end Box
end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

/-- The two permissions encode empty, fans only, rebels only, or either. -/
structure Mode where
  pro : Bool
  con : Bool

structure Labels where
  a : Mode
  b : Mode
  c : Mode

def Mode.low (m : Mode) (v : ℤ) : ℤ := if m.con then 0 else v
def Mode.high (m : Mode) (v : ℤ) : ℤ := if m.pro then v else 0

structure Mode.CellOK (m : Mode) (d t X v : ℤ) : Prop where
  nonneg : 0 ≤ v
  occupied : v = 0 ↔ m.pro = false ∧ m.con = false
  pro : m.pro = true → d + t ≤ 2 * (X - v)
  con : m.con = true → 2 * (X - v) ≤ d - t

structure RowOK (r : Cell) (d t : ℤ) (X : Triple) (p : Labels) (v : Triple) : Prop where
  a : p.a.CellOK d t X.a v.a
  b : p.b.CellOK d t X.b v.b
  c : p.c.CellOK d t X.c v.c
  qty : v.a + v.b + v.c = r.qty
  lo : p.a.low v.a + p.b.low v.b + p.c.low v.c ≤ r.fan
  hi : r.fan ≤ p.a.high v.a + p.b.high v.b + p.c.high v.c

/-- All six endpoint equalities are attained by rows with the same labels. -/
structure Hull (P : Triple → Prop) (B : Box) : Prop where
  subset : ∀ v, P v → B.Contains v
  la : ∃ v, P v ∧ v.a = B.lo.a
  ha : ∃ v, P v ∧ v.a = B.hi.a
  lb : ∃ v, P v ∧ v.b = B.lo.b
  hb : ∃ v, P v ∧ v.b = B.hi.b
  lc : ∃ v, P v ∧ v.c = B.lo.c
  hc : ∃ v, P v ∧ v.c = B.hi.c

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical

variable {I A : Type} [Fintype I]

/-- Every integer between the sums of the endpoints is a sum from the intervals. -/
theorem alloc_split {l₁ l₂ u₁ u₂ n : ℤ} (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (hl : l₁ + l₂ ≤ n) (hu : n ≤ u₁ + u₂) :
    ∃ x y : ℤ, l₁ ≤ x ∧ x ≤ u₁ ∧ l₂ ≤ y ∧ y ≤ u₂ ∧ x + y = n := by
  by_cases h : n ≤ l₁ + u₂
  · exact ⟨l₁, n - l₁, le_rfl, h₁, by omega, by omega, by omega⟩
  · exact ⟨n - u₂, u₂, by omega, by omega, h₂, le_rfl, by omega⟩

theorem alloc_bounds {m : Mode} {d t X v : ℤ} (h : m.CellOK d t X v) :
    m.low v ≤ m.high v := by
  rcases m with ⟨p, q⟩
  cases p <;> cases q
  · exact le_of_eq (h.occupied.mpr ⟨rfl, rfl⟩)
  · exact le_rfl
  · exact le_rfl
  · exact h.nonneg

theorem alloc_allowed {m : Mode} {d t X v f : ℤ} (h : m.CellOK d t X v)
    (hl : m.low v ≤ f) (hu : f ≤ m.high v) :
    Allowed d t (X - v) ⟨v, f⟩ := by
  have hn := h.nonneg
  unfold Mode.low at hl
  unfold Mode.high at hu
  constructor
  · change 0 ≤ f
    split at hl <;> omega
  · change f ≤ v
    split at hu <;> omega
  · intro hf
    change 0 < f at hf
    apply h.pro
    split at hu
    · assumption
    · exact (not_le_of_gt hf hu).elim
  · intro hf
    change f < v at hf
    apply h.con
    split at hl
    · assumption
    · exact (not_le_of_gt hf hl).elim

/-- Grant precisely the permissions used by the given cell. -/
theorem alloc_mode {d t X v f : ℤ} (h : Allowed d t (X - v) ⟨v, f⟩) :
    ∃ m : Mode, m.CellOK d t X v ∧ m.low v ≤ f ∧ f ≤ m.high v := by
  have hf : 0 ≤ f := h.lower
  have hv : f ≤ v := h.upper
  let m : Mode := ⟨decide (0 < f), decide (f < v)⟩
  have hp : m.pro = true ↔ 0 < f := by simp [m]
  have hc : m.con = true ↔ f < v := by simp [m]
  refine ⟨m, ⟨h.nonneg, ?_, fun e => h.pro (hp.mp e), fun e => h.con (hc.mp e)⟩, ?_, ?_⟩
  · simp [m]
    omega
  · unfold Mode.low
    split
    · exact hf
    · rename_i e
      exact le_of_not_gt (fun hlt => e (hc.mpr hlt))
  · unfold Mode.high
    split
    · exact hv
    · rename_i e
      exact le_of_not_gt (fun hlt => e (hp.mpr hlt))

theorem row_iff (r : Cell) (d t : ℤ) (X v : Triple) :
    (∃ p : Labels, RowOK r d t X p v) ↔
    ∃ f : Triple, Allowed d t (X.a - v.a) ⟨v.a, f.a⟩ ∧
      Allowed d t (X.b - v.b) ⟨v.b, f.b⟩ ∧
      Allowed d t (X.c - v.c) ⟨v.c, f.c⟩ ∧
      v.a + v.b + v.c = r.qty ∧ f.a + f.b + f.c = r.fan := by
  constructor
  · rintro ⟨p, h⟩
    have ha := alloc_bounds h.a
    have hb := alloc_bounds h.b
    have hc := alloc_bounds h.c
    obtain ⟨s, c, sl, su, cl, cu, ht⟩ := alloc_split (add_le_add ha hb) hc h.lo h.hi
    obtain ⟨a, b, al, au, bl, bu, hs⟩ := alloc_split ha hb sl su
    refine ⟨⟨a, b, c⟩, alloc_allowed h.a al au, alloc_allowed h.b bl bu,
      alloc_allowed h.c cl cu, h.qty, ?_⟩
    exact (congrArg (fun z => z + c) hs).trans ht
  · rintro ⟨f, ha, hb, hc, hq, hf⟩
    obtain ⟨a, ea, al, au⟩ := alloc_mode ha
    obtain ⟨b, eb, bl, bu⟩ := alloc_mode hb
    obtain ⟨c, ec, cl, cu⟩ := alloc_mode hc
    refine ⟨⟨a, b, c⟩, ⟨ea, eb, ec, hq, ?_, ?_⟩⟩
    · exact le_trans (add_le_add (add_le_add al bl) cl) (le_of_eq hf)
    · exact le_trans (le_of_eq hf.symm) (add_le_add (add_le_add au bu) cu)

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I A : Type} [Fintype I]

theorem hull_cell {m : Mode} {d t X l v u : ℤ}
    (hl : m.CellOK d t X l) (hu : m.CellOK d t X u)
    (hlv : l ≤ v) (hvu : v ≤ u) : m.CellOK d t X v := by
  have hn := hl.nonneg
  refine ⟨hn.trans hlv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hz
    exact hl.occupied.mp (by omega)
  · intro he
    have hz := hu.occupied.mpr he
    omega
  · intro hp
    have hpro := hu.pro hp
    omega
  · intro hc
    have hcon := hl.con hc
    omega

def hull_mask (a b c : Bool) (x : Triple) : ℤ :=
  (if a then x.a else 0) + (if b then x.b else 0) + (if c then x.c else 0)

/-- For a pair of coordinates, the opposite endpoints of the omitted
coordinate bound the pair sum because every row has the same total. -/
theorem hull_mask_bounds {P : Triple → Prop} {B : Box}
    (h : Hull P B) {v : Triple} (hv : B.Contains v) (a b c : Bool) :
    ∃ l u : Triple, P l ∧ P u ∧ hull_mask a b c l ≤ hull_mask a b c v ∧
      hull_mask a b c v ≤ hull_mask a b c u := by
  have total {x : Triple} (hx : P x) : x.a + x.b + x.c = v.a + v.b + v.c :=
    (h.subset x hx).sum.trans hv.sum.symm
  obtain ⟨la, hla, ela⟩ := h.la
  obtain ⟨ua, hua, eua⟩ := h.ha
  obtain ⟨lb, hlb, elb⟩ := h.lb
  obtain ⟨ub, hub, eub⟩ := h.hb
  obtain ⟨lc, hlc, elc⟩ := h.lc
  obtain ⟨uc, huc, euc⟩ := h.hc
  have al := le_trans (le_of_eq ela) hv.lo_a
  have au := le_trans hv.hi_a (le_of_eq eua.symm)
  have bl := le_trans (le_of_eq elb) hv.lo_b
  have bu := le_trans hv.hi_b (le_of_eq eub.symm)
  have cl := le_trans (le_of_eq elc) hv.lo_c
  have cu := le_trans hv.hi_c (le_of_eq euc.symm)
  cases a <;> cases b <;> cases c
  · exact ⟨la, la, hla, hla, le_rfl, le_rfl⟩
  · refine ⟨lc, uc, hlc, huc, ?_, ?_⟩
    · simpa [hull_mask] using cl
    · simpa [hull_mask] using cu
  · refine ⟨lb, ub, hlb, hub, ?_, ?_⟩
    · simpa [hull_mask] using bl
    · simpa [hull_mask] using bu
  · have sl := total hla
    have su := total hua
    refine ⟨ua, la, hua, hla, ?_, ?_⟩ <;> simp [hull_mask] <;> omega
  · refine ⟨la, ua, hla, hua, ?_, ?_⟩
    · simpa [hull_mask] using al
    · simpa [hull_mask] using au
  · have sl := total hlb
    have su := total hub
    refine ⟨ub, lb, hub, hlb, ?_, ?_⟩ <;> simp [hull_mask] <;> omega
  · have sl := total hlc
    have su := total huc
    refine ⟨uc, lc, huc, hlc, ?_, ?_⟩ <;> simp [hull_mask] <;> omega
  · exact ⟨la, la, hla, hla, (total hla).le, (total hla).ge⟩

theorem hull_low (m : Mode) (x : ℤ) :
    (if !m.con then x else 0) = m.low x := by
  unfold Mode.low
  cases m.con <;> rfl

theorem hull_complete {r : Cell} {d t : ℤ} {X : Triple} {p : Labels} {B : Box}
    (h : Hull (RowOK r d t X p) B) {v : Triple} (hv : B.Contains v) :
    RowOK r d t X p v := by
  obtain ⟨la, hla, ela⟩ := h.la
  obtain ⟨ua, hua, eua⟩ := h.ha
  obtain ⟨lb, hlb, elb⟩ := h.lb
  obtain ⟨ub, hub, eub⟩ := h.hb
  obtain ⟨lc, hlc, elc⟩ := h.lc
  obtain ⟨uc, huc, euc⟩ := h.hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hull_cell hla.a hua.a (le_trans (le_of_eq ela) hv.lo_a)
      (le_trans hv.hi_a (le_of_eq eua.symm))
  · exact hull_cell hlb.b hub.b (le_trans (le_of_eq elb) hv.lo_b)
      (le_trans hv.hi_b (le_of_eq eub.symm))
  · exact hull_cell hlc.c huc.c (le_trans (le_of_eq elc) hv.lo_c)
      (le_trans hv.hi_c (le_of_eq euc.symm))
  · exact hv.sum.trans ((h.subset la hla).sum.symm.trans hla.qty)
  · obtain ⟨_, u, _, hu, _, hsum⟩ :=
      hull_mask_bounds h hv (!p.a.con) (!p.b.con) (!p.c.con)
    simp only [hull_mask, hull_low] at hsum
    exact hsum.trans hu.lo
  · obtain ⟨l, _, hl, _, hsum, _⟩ := hull_mask_bounds h hv p.a.pro p.b.pro p.c.pro
    exact hl.hi.trans hsum

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I A : Type} [Fintype I]

theorem extrema_min {P : Triple → Prop} {v : Triple} (hv : P v)
    (f : Triple → ℤ) (hn : ∀ w, P w → 0 ≤ f w) :
    ∃ u, P u ∧ ∀ w, P w → f u ≤ f w := by
  let Q : ℕ → Prop := fun n => ∃ w, P w ∧ (f w).toNat = n
  have hQ : ∃ n, Q n := ⟨(f v).toNat, v, hv, rfl⟩
  obtain ⟨u, hu, eu⟩ := Nat.find_spec hQ
  refine ⟨u, hu, ?_⟩
  intro w hw
  have hle : (f u).toNat ≤ (f w).toNat := by
    rw [eu]
    exact Nat.find_min' hQ (show Q (f w).toNat from ⟨w, hw, rfl⟩)
  have hu0 := hn u hu
  have hw0 := hn w hw
  omega

theorem extrema_bounds {P : Triple → Prop} {v : Triple} (hv : P v)
    (q : ℤ) (f : Triple → ℤ) (h : ∀ w, P w → 0 ≤ f w ∧ f w ≤ q) :
    ∃ l u, P l ∧ P u ∧ ∀ w, P w → f l ≤ f w ∧ f w ≤ f u := by
  obtain ⟨l, hl, hlo⟩ := extrema_min hv f (fun w hw => (h w hw).1)
  have hgap (w : Triple) (hw : P w) : 0 ≤ q - f w := by
    have hwq := (h w hw).2
    omega
  obtain ⟨u, hu, hhi⟩ := extrema_min hv (fun w => q - f w) hgap
  refine ⟨l, u, hl, hu, ?_⟩
  intro w hw
  have hle : q - f u ≤ q - f w := hhi w hw
  exact ⟨hlo w hw, by omega⟩

theorem row_extrema {r : Cell} {d t : ℤ} {X : Triple} {p : Labels} {v : Triple}
    (hv : RowOK r d t X p v) : ∃ B : Box, Hull (RowOK r d t X p) B := by
  have bounds (w : Triple) (hw : RowOK r d t X p w) :
      (0 ≤ w.a ∧ w.a ≤ r.qty) ∧ (0 ≤ w.b ∧ w.b ≤ r.qty) ∧
      (0 ≤ w.c ∧ w.c ≤ r.qty) := by
    have ha := hw.a.nonneg
    have hb := hw.b.nonneg
    have hc := hw.c.nonneg
    have hs := hw.qty
    exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ⟨hc, by omega⟩⟩
  obtain ⟨la, ha, hla, hha, ba⟩ :=
    extrema_bounds hv r.qty Triple.a (fun w hw => (bounds w hw).1)
  obtain ⟨lb, hb, hlb, hhb, bb⟩ :=
    extrema_bounds hv r.qty Triple.b (fun w hw => (bounds w hw).2.1)
  obtain ⟨lc, hc, hlc, hhc, bc⟩ :=
    extrema_bounds hv r.qty Triple.c (fun w hw => (bounds w hw).2.2)
  refine ⟨⟨⟨la.a, lb.b, lc.c⟩, ⟨ha.a, hb.b, hc.c⟩, r.qty⟩,
    ⟨?_, ⟨la, hla, rfl⟩, ⟨ha, hha, rfl⟩, ⟨lb, hlb, rfl⟩,
      ⟨hb, hhb, rfl⟩, ⟨lc, hlc, rfl⟩, ⟨hc, hhc, rfl⟩⟩⟩
  intro w hw
  exact ⟨(ba w hw).1, (ba w hw).2, (bb w hw).1, (bb w hw).2,
    (bc w hw).1, (bc w hw).2, hw.qty⟩

theorem Hull.tight {P : Triple → Prop} {B : Box} (h : Hull P B) : B.Tight := by
  obtain ⟨u, hu, eu⟩ := h.la
  obtain ⟨la, ha, lb, hb, lc, hc, hs⟩ := h.subset u hu
  refine ⟨la.trans ha, lb.trans hb, lc.trans hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, ew⟩ := h.hc
    obtain ⟨a, _, b, _, _, _, s⟩ := h.subset w hw
    omega
  · obtain ⟨w, hw, ew⟩ := h.lc
    obtain ⟨_, a, _, b, _, _, s⟩ := h.subset w hw
    omega
  · obtain ⟨w, hw, ew⟩ := h.ha
    obtain ⟨_, _, b, _, c, _, s⟩ := h.subset w hw
    omega
  · omega
  · obtain ⟨w, hw, ew⟩ := h.hb
    obtain ⟨a, _, _, _, c, _, s⟩ := h.subset w hw
    omega
  · obtain ⟨w, hw, ew⟩ := h.lb
    obtain ⟨_, a, _, _, _, c, s⟩ := h.subset w hw
    omega

end FashionThree
end

noncomputable section
namespace FashionThree
open scoped Classical
variable {I : Type} [Fintype I]

/-- Try a triple of totals and one permission pattern per part. Only the six
extremal sums and the total have to be checked across different parts. -/
def IntervalTest (g : Game I) (t : ℤ) : Prop :=
  ∃ (X : Triple) (p : I → Labels) (B : I → Box),
    (∀ i, Hull (RowOK (g i) (deg g i) t X (p i)) (B i)) ∧
    (Box.aggregate B).Contains X

theorem interval_iff {g : Game I} {t : ℤ} : IntervalTest g t ↔ Fits g t := by
  constructor
  · rintro ⟨X, p, B, hB, hX⟩
    obtain ⟨v, hv, ha, hb, hc⟩ := Box.realize (fun i => (hB i).tight) hX
    have hfill (i : I) := (row_iff (g i) (deg g i) t X (v i)).mp
      ⟨p i, hull_complete (hB i) (hv i)⟩
    choose f hf using hfill
    let x : Col I := fun i => ⟨(v i).a, (f i).a⟩
    let y : Col I := fun i => ⟨(v i).b, (f i).b⟩
    let z : Col I := fun i => ⟨(v i).c, (f i).c⟩
    have hxa : size x = X.a := ha
    have hyb : size y = X.b := hb
    have hzc : size z = X.c := hc
    refine ⟨x, y, z, ?_, ?_, ?_, fun i => (hf i).2.2.2⟩
    · intro i
      rw [ext, hxa]
      exact (hf i).1
    · intro i
      rw [ext, hyb]
      exact (hf i).2.1
    · intro i
      rw [ext, hzc]
      exact (hf i).2.2.1
  · rintro ⟨x, y, z, hx, hy, hz, hr⟩
    let X : Triple := ⟨size x, size y, size z⟩
    let v : I → Triple := fun i => ⟨(x i).qty, (y i).qty, (z i).qty⟩
    have hrow (i : I) : ∃ p : Labels, RowOK (g i) (deg g i) t X p (v i) :=
      (row_iff (g i) (deg g i) t X (v i)).mpr
        ⟨⟨(x i).fan, (y i).fan, (z i).fan⟩, hx i, hy i, hz i, hr i⟩
    choose p hp using hrow
    choose B hB using (fun i => row_extrema (hp i))
    refine ⟨X, p, B, hB, ?_⟩
    exact (Box.contains_aggregate_iff (B := B) (fun i => (hB i).tight)).mpr
      ⟨v, fun i => (hB i).subset _ (hp i), rfl, rfl, rfl⟩

end FashionThree
end

#print axioms FashionThree.Triple
#print axioms FashionThree.Box
#print axioms FashionThree.Box.Contains
#print axioms FashionThree.Box.Tight
#print axioms FashionThree.Box.aggregateOn
#print axioms FashionThree.Box.aggregate
#print axioms FashionThree.Box.combine
#print axioms FashionThree.Box.add_lower
#print axioms FashionThree.Box.add_upper
#print axioms FashionThree.Box.combine_tight
#print axioms FashionThree.Box.aggregateOn_insert
#print axioms FashionThree.Box.aggregateOn_tight
#print axioms FashionThree.Box.aggregate_tight
#print axioms FashionThree.Box.sum_corners
#print axioms FashionThree.Box.max_alt
#print axioms FashionThree.Box.min_alt
#print axioms FashionThree.Box.lower_sum
#print axioms FashionThree.Box.upper_sum
#print axioms FashionThree.Box.fill_pair
#print axioms FashionThree.Box.exists_contains
#print axioms FashionThree.Box.overlap
#print axioms FashionThree.Box.unpack
#print axioms FashionThree.Box.intersection
#print axioms FashionThree.Box.split_two
#print axioms FashionThree.Box.realizeOn
#print axioms FashionThree.Box.realize
#print axioms FashionThree.Box.contains_aggregate_iff
#print axioms FashionThree.Mode
#print axioms FashionThree.Labels
#print axioms FashionThree.Mode.low
#print axioms FashionThree.Mode.high
#print axioms FashionThree.Mode.CellOK
#print axioms FashionThree.RowOK
#print axioms FashionThree.Hull
#print axioms FashionThree.alloc_split
#print axioms FashionThree.alloc_bounds
#print axioms FashionThree.alloc_allowed
#print axioms FashionThree.alloc_mode
#print axioms FashionThree.row_iff
#print axioms FashionThree.hull_cell
#print axioms FashionThree.hull_mask
#print axioms FashionThree.hull_mask_bounds
#print axioms FashionThree.hull_low
#print axioms FashionThree.hull_complete
#print axioms FashionThree.extrema_min
#print axioms FashionThree.extrema_bounds
#print axioms FashionThree.row_extrema
#print axioms FashionThree.Hull.tight
#print axioms FashionThree.IntervalTest
#print axioms FashionThree.interval_iff
