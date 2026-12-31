import Init.Grind.Ordered.Rat

/-! Integer certificates for a normalized linear objective on one simplex cell. -/

namespace GapSixReplay

open Std Lean.Grind

attribute [local instance] Ring.intCast

variable {ι R : Type} [CommRing R]

/-- The denominator belongs to the vertex block of this coordinate. -/
def charge (nonneg : Bool) (d z : Int) : Int :=
  if nonneg = true ∧ 0 ≤ z then 0 else (610000 * (z.natAbs : Int) + d - 1) / d

theorem ceil_cover (n d : Int) (hd : 0 < d) :
    n ≤ d * ((n + d - 1) / d) := by
  have h := Int.emod_add_mul_ediv (n + d - 1) d
  have hlt := Int.emod_lt_of_pos (n + d - 1) hd
  omega

def dot (x : ι → R) (a : ι → Int) : List ι → R
  | [] => 0
  | i :: is => (a i : R) * x i + dot x a is

def loss (nonneg : ι → Bool) (d z : ι → Int) : List ι → Int
  | [] => 0
  | i :: is => charge (nonneg i) (d i) (z i) + loss nonneg d z is

/-- Each entry gives the multiplier and the integer coefficients of one row. -/
def mix : List (Int × (ι → Int)) → ι → Int
  | [], _ => 0
  | r :: rs, i => r.1 * r.2 i + mix rs i

def residual (Q margin : Int) (cost norm : ι → Int)
    (rows : List (Int × (ι → Int))) (i : ι) : Int :=
  Q * cost i - (margin * norm i + mix rows i)

theorem shuffle (a b c e : R) : a + b + (c + e) = a + c + (b + e) := by
  rw [Semiring.add_assoc, Semiring.add_assoc a c, AddCommMonoid.add_left_comm b c]

theorem dot_add (x : ι → R) (a b : ι → Int) (cols : List ι) :
    dot x (fun i => a i + b i) cols = dot x a cols + dot x b cols := by
  induction cols with
  | nil => exact (Semiring.add_zero _).symm
  | cons i is ih =>
    rw [dot, dot, dot, Ring.intCast_add, Semiring.right_distrib, ih, shuffle]

theorem dot_scale (x : ι → R) (k : Int) (a : ι → Int) (cols : List ι) :
    dot x (fun i => k * a i) cols = (k : R) * dot x a cols := by
  induction cols with
  | nil => exact (Semiring.mul_zero _).symm
  | cons i is ih =>
    rw [dot, dot, Ring.intCast_mul, Semiring.mul_assoc, ih, Semiring.left_distrib]

theorem dot_zero (x : ι → R) (cols : List ι) : dot x (fun _ => 0) cols = 0 := by
  induction cols with
  | nil => rfl
  | cons i is ih => rw [dot, Ring.intCast_zero, Semiring.zero_mul, ih, Semiring.add_zero]

/-- The normalization row is evaluated once over all vertex blocks. -/
theorem decompose (x : ι → R) (cols : List ι) (Q margin : Int)
    (cost norm : ι → Int) (rows : List (Int × (ι → Int)))
    (hn : dot x norm cols = 1) :
    (Q : R) * dot x cost cols =
      dot x (residual Q margin cost norm rows) cols +
        ((margin : R) + dot x (mix rows) cols) := by
  have he : (fun i => Q * cost i) = (fun i =>
      residual Q margin cost norm rows i + (margin * norm i + mix rows i)) := by
    funext i
    exact (Int.sub_add_cancel _ _).symm
  rw [← dot_scale, he, dot_add, dot_add x (fun i => margin * norm i),
      dot_scale, hn, Semiring.mul_one]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem cast_mono {a b : Int} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub, OrderedAdd.sub_nonneg_iff] at h'
  exact h'

theorem cancel_pos {a b c : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply LinearOrder.le_of_not_lt
  intro hba
  exact Preorder.not_ge_of_lt (OrderedRing.mul_lt_mul_of_pos_left hba hc) h

/-- Bounds on the unscaled variable survive multiplication by a weight in [0,1]. -/
theorem block_bounds {x v w : R} {d : Int}
    (hx : (d : R) * x = w * v) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (lo : -(610000 : R) ≤ v) (hi : v ≤ 610000) :
    -(610000 : R) ≤ (d : R) * x ∧ (d : R) * x ≤ 610000 := by
  have hb : (0 : R) ≤ 610000 := OrderedRing.ofNat_nonneg 610000
  have hu := OrderedRing.mul_le_mul_of_nonneg_right hw' hb
  rw [Semiring.one_mul] at hu
  have hl := OrderedRing.mul_le_mul_of_nonneg_left lo hw
  rw [Ring.mul_neg] at hl
  rw [hx]
  constructor
  · have hn : -(610000 : R) ≤ -(w * 610000) := by
      rw [OrderedAdd.neg_le_iff, AddCommGroup.neg_neg]
      exact hu
    exact le_trans hn hl
  · exact le_trans (OrderedRing.mul_le_mul_of_nonneg_left hi hw) hu

theorem signed_bound {y : R} (z : Int)
    (lo : -(610000 : R) ≤ y) (hi : y ≤ 610000) :
    ((-(610000 * (z.natAbs : Int)) : Int) : R) ≤ (z : R) * y := by
  rw [Int.mul_comm]
  by_cases hz : 0 ≤ z
  · rw [Int.natAbs_of_nonneg hz, Ring.intCast_neg, Ring.intCast_mul,
        Ring.intCast_ofNat 610000, ← Ring.mul_neg]
    exact OrderedRing.mul_le_mul_of_nonneg_left lo
      (OrderedRing.nonneg_intCast_of_nonneg z hz)
  · have hz' : z ≤ 0 := by omega
    rw [Int.ofNat_natAbs_of_nonpos hz', Int.neg_mul, Int.neg_neg,
        Ring.intCast_mul, Ring.intCast_ofNat 610000]
    exact OrderedRing.mul_le_mul_of_nonpos_left hi
      (OrderedRing.nonpos_intCast_of_nonpos z hz')

theorem charge_bound (nn : Bool) (d z : Int) (x : R) (hd : 0 < d)
    (lo : -(610000 : R) ≤ (d : R) * x) (hi : (d : R) * x ≤ 610000)
    (hs : nn = true → 0 ≤ x) :
    -(charge nn d z : R) ≤ (z : R) * x := by
  unfold charge
  split
  next h =>
    rw [Ring.intCast_zero, AddCommGroup.neg_zero]
    exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg z h.2) (hs h.1)
  next =>
    apply cancel_pos (OrderedRing.pos_intCast_of_pos (R := R) d hd)
    rw [Ring.mul_neg, ← Ring.intCast_mul, ← Ring.intCast_neg,
        CommSemiring.mul_left_comm (d : R) (z : R)]
    exact le_trans (cast_mono (Int.neg_le_neg (ceil_cover _ d hd))) (signed_bound z lo hi)

/-- Free coordinates need both bounds. A role value also has the indicated sign. -/
def bounded (x : ι → R) (nn : ι → Bool) (d : ι → Int) (cols : List ι) : Prop :=
  ∀ i ∈ cols, 0 < d i ∧ -(610000 : R) ≤ (d i : R) * x i ∧
    (d i : R) * x i ≤ 610000 ∧ (nn i = true → 0 ≤ x i)

theorem loss_bound (x : ι → R) (nn : ι → Bool) (d z : ι → Int) (cols : List ι)
    (hb : bounded x nn d cols) : -(loss nn d z cols : R) ≤ dot x z cols := by
  induction cols with
  | nil =>
    rw [loss, dot, Ring.intCast_zero, AddCommGroup.neg_zero]
    exact le_refl _
  | cons i is ih =>
    obtain ⟨hd, lo, hi, hs⟩ := hb i (List.mem_cons_self ..)
    rw [loss, dot, Ring.intCast_add, AddCommGroup.neg_add]
    exact OrderedAdd.add_le_add (charge_bound _ _ _ _ hd lo hi hs)
      (ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)))

/-- An equality accepts any signed multiplier. An inequality requires both signs. -/
def checked (x : ι → R) (cols : List ι) (rows : List (Int × (ι → Int))) : Prop :=
  ∀ r ∈ rows, dot x r.2 cols = 0 ∨ (0 ≤ r.1 ∧ 0 ≤ dot x r.2 cols)

theorem mix_nonneg (x : ι → R) (cols : List ι) (rows : List (Int × (ι → Int)))
    (hc : checked x cols rows) : 0 ≤ dot x (mix rows) cols := by
  induction rows with
  | nil =>
    change 0 ≤ dot x (fun _ => 0) cols
    rw [dot_zero]
    exact le_refl _
  | cons r rs ih =>
    have hr : 0 ≤ (r.1 : R) * dot x r.2 cols := by
      cases hc r (List.mem_cons_self ..) with
      | inl he =>
        rw [he, Semiring.mul_zero]
        exact le_refl _
      | inr h =>
        exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg r.1 h.1) h.2
    have ht := ih (fun s hs => hc s (List.mem_cons_of_mem _ hs))
    change 0 ≤ dot x (fun i => r.1 * r.2 i + mix rs i) cols
    rw [dot_add, dot_scale]
    have h := OrderedAdd.add_le_add hr ht
    rw [Semiring.add_zero] at h
    exact h

/-- The surviving integer margin is a lower bound in units of the scaled cost. -/
theorem farkas (x : ι → R) (cols : List ι) (nn : ι → Bool) (d : ι → Int)
    (Q margin : Int) (cost norm : ι → Int) (rows : List (Int × (ι → Int)))
    (hb : bounded x nn d cols) (hc : checked x cols rows) (hn : dot x norm cols = 1) :
    ((margin - loss nn d (residual Q margin cost norm rows) cols : Int) : R)
      ≤ (Q : R) * dot x cost cols := by
  rw [decompose x cols Q margin cost norm rows hn, Ring.intCast_sub,
      Ring.sub_eq_add_neg, Semiring.add_comm (margin : R)]
  have h := OrderedAdd.add_le_right (margin : R) (mix_nonneg x cols rows hc)
  rw [Semiring.add_zero] at h
  exact OrderedAdd.add_le_add (loss_bound x nn d _ cols hb) h

/-- The integer objective evaluates to 622 times the normalized gap. -/
theorem objective_bound (x : ι → R) (cols : List ι) (nn : ι → Bool) (d : ι → Int)
    (Q margin : Int) (cost norm : ι → Int) (rows : List (Int × (ι → Int))) (D : R)
    (hb : bounded x nn d cols) (hc : checked x cols rows)
    (hn : dot x norm cols = 1) (ho : dot x cost cols = 622 * D) :
    ((margin - loss nn d (residual Q margin cost norm rows) cols : Int) : R)
      ≤ ((Q : R) * 622) * D := by
  rw [Semiring.mul_assoc, ← ho]
  exact farkas x cols nn d Q margin cost norm rows hb hc hn

theorem scale_pos (Q : Int) (hq : 0 < Q) : (0 : R) < (Q : R) * 622 := by
  have h := OrderedRing.pos_intCast_of_pos (R := R) 622 (by decide)
  rw [Ring.intCast_ofNat 622] at h
  exact OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ hq) h

/-- Zero charge allows the boundary case of zero margin. -/
theorem exact_leaf (x : ι → R) (cols : List ι) (nn : ι → Bool) (d : ι → Int)
    (Q margin : Int) (cost norm : ι → Int) (rows : List (Int × (ι → Int))) (D : R)
    (hb : bounded x nn d cols) (hc : checked x cols rows)
    (hn : dot x norm cols = 1) (ho : dot x cost cols = 622 * D)
    (hq : 0 < Q) (hm : 0 ≤ margin)
    (he : loss nn d (residual Q margin cost norm rows) cols = 0) : 0 ≤ D := by
  have h := objective_bound x cols nn d Q margin cost norm rows D hb hc hn ho
  rw [he, Int.sub_zero] at h
  apply cancel_pos (scale_pos (R := R) Q hq)
  rw [Semiring.mul_zero]
  exact le_trans (OrderedRing.nonneg_intCast_of_nonneg _ hm) h

/-- The rounded criterion works at any positive scale, in particular 10^16. -/
theorem rounded_leaf (x : ι → R) (cols : List ι) (nn : ι → Bool) (d : ι → Int)
    (Q margin : Int) (cost norm : ι → Int) (rows : List (Int × (ι → Int))) (D : R)
    (hb : bounded x nn d cols) (hc : checked x cols rows)
    (hn : dot x norm cols = 1) (ho : dot x cost cols = 622 * D)
    (hq : 0 < Q)
    (hm : loss nn d (residual Q margin cost norm rows) cols < margin) : 0 < D := by
  have h := objective_bound x cols nn d Q margin cost norm rows D hb hc hn ho
  have hp := Preorder.lt_of_lt_of_le
    (OrderedRing.pos_intCast_of_pos _ (Int.sub_pos_of_lt hm)) h
  apply LinearOrder.lt_of_not_le
  intro hd
  exact Preorder.not_ge_of_lt hp (OrderedRing.mul_nonpos_of_nonneg_of_nonpos
    (Preorder.le_of_lt (scale_pos Q hq)) hd)

end GapSixReplay
