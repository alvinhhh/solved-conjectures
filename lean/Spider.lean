import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Finset.Max

/-!
# Maximizing the grouped arm count

One multiset in a profile corresponds to one stem vertex. Its entries are
the positive integer lengths of the attached arms. The empty multiset models
a stem vertex without arms. We optimize over all such profiles, including
ones a tree might not realize. This permits arbitrary mergers.

The count is the rational expression in the arm lengths. No tree decomposition
or zero forcing results are assumed as Lean axioms. Relating a graph to its
profile and proving that the expression counts its connected zero forcing sets
are separate graph-theoretic steps outside this file.

* `merger_lower`, `merger_rigid`, `eq_gain` give the local comparison.
* `reduce` minimizes stem order, then sum of squares, among the original
  profile and all strictly better profiles. This avoids assuming an optimizer.
* `balanced_exists`, `maximum`, `twins_ok`, `tie_unique` classify the maximizers.
* `threshold` characterizes all permanent thresholds.
-/

namespace Spider
open Multiset
abbrev Group := Multiset ℕ
abbrev Profile := Multiset Group

def H (p : ℕ) := (p - 2)^2 / 4
def Pos (X : Group) := ∀ x ∈ X, 0 < x
def Short (d : ℕ) (X : Group) := ∀ x ∈ X, d ≤ x
def Bal (X : Group) := ∀ x ∈ X, ∀ y ∈ X, y ≤ x+1
def R (X : Group) : ℚ := (X.map (fun x : ℕ => (x : ℚ)⁻¹)).sum
def P (X : Group) : ℚ := (X.map (fun x : ℕ => (x : ℚ))).prod
def F (X : Group) := P X * (1 + R X)
def C (G : Profile) := (G.map F).prod

variable {d e p n : ℕ} {X Y : Group} {G : Profile}

@[simp] lemma r_cons : R (d ::ₘ X) = (d : ℚ)⁻¹ + R X := by simp [R]
@[simp] lemma p_cons : P (d ::ₘ X) = d * P X := by simp [P]
@[simp] lemma r_add : R (X+Y) = R X + R Y := by simp [R]
@[simp] lemma p_add : P (X+Y) = P X * P Y := by simp [P]
@[simp] lemma c_cons : C (X ::ₘ G) = F X * C G := by simp [C]
@[simp] lemma pos_cons : Pos (d ::ₘ X) ↔ 0 < d ∧ Pos X := by simp [Pos]
@[simp] lemma pos_add : Pos (X+Y) ↔ Pos X ∧ Pos Y := by
  simp [Pos, or_imp, forall_and]
@[simp] lemma short_add : Short d (X+Y) ↔ Short d X ∧ Short d Y := by
  simp [Short, or_imp, forall_and]
lemma r_nonneg (X : Group) : 0 ≤ R X := by
  induction X using Multiset.induction_on with
  | empty => simp [R]
  | cons d X ih => rw [r_cons]; positivity
lemma p_pos (h : Pos X) : 0 < P X := by
  induction X using Multiset.induction_on with
  | empty => simp [P]
  | cons d X ih =>
    obtain ⟨hd,hX⟩ := pos_cons.mp h
    exact p_cons.symm ▸ mul_pos (Nat.cast_pos.mpr hd) (ih hX)
lemma f_pos (h : Pos X) : 0 < F X :=
  mul_pos (p_pos h) (add_pos_of_pos_of_nonneg one_pos (r_nonneg X))
lemma c_pos (h : Pos G.join) : 0 < C G := by
  induction G using Multiset.induction_on with
  | empty => simp [C]
  | cons X G ih =>
    rw [join_cons, pos_add] at h
    rw [c_cons]
    exact mul_pos (f_pos h.1) (ih h.2)
lemma f_cons (hd : 0 < d) :
    F (d ::ₘ X) = P X * (d * (1 + R X) + 1) := by
  have hd' : (d : ℚ) ≠ 0 := by positivity
  rw [F, p_cons, r_cons]
  field_simp
  ring

def gain (d : ℕ) (X Y : Group) :=
  F ((d+1) ::ₘ (X+Y)) - F (d ::ₘ X) * F Y

theorem merger (hd : 0 < d) (X Y : Group) :
    gain d X Y = P X * P Y * (1 - R X * (d * R Y - 1)) := by
  rw [gain, f_cons (Nat.succ_pos _), f_cons hd, F, p_add, r_add, Nat.cast_succ]
  ring

theorem recip_bound (hd : 0 < d) (h : Short d X) :
    (d : ℚ) * R X ≤ X.card ∧
    ((d : ℚ) * R X = X.card ↔ X = replicate X.card d) := by
  induction X using Multiset.induction_on with
  | empty => simp [R]
  | cons x X ih =>
    simp [Short] at h
    obtain ⟨hl,he⟩ := ih h.2
    have hx : (0 : ℚ) < x := by exact_mod_cast lt_of_lt_of_le hd h.1
    have hx' : (d : ℚ) * (x : ℚ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx, one_mul]
      exact_mod_cast h.1
    rw [r_cons, mul_add, card_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · rw [← card_cons, eq_replicate_card]
      simp only [mem_cons, or_imp, forall_and, forall_eq]
      rw [← eq_replicate_card, ← he]
      constructor
      · intro Hx
        have t : (d : ℚ) * (x : ℚ)⁻¹ = 1 := by linarith
        rw [← div_eq_mul_inv, div_eq_iff hx.ne', one_mul] at t
        exact ⟨by exact_mod_cast t.symm, by linarith⟩
      · rintro ⟨rfl,ht⟩
        rw [mul_inv_cancel₀ hx.ne', ht, add_comm]

theorem split_bound {x y : ℕ} (h : x+y+2 = p) :
    x*y ≤ H p ∧ (x*y = H p ↔ x ≤ y+1 ∧ y ≤ x+1) := by
  have key (a b : ℕ) (hab : a ≤ b) (hp : a+b+2 = p) :
      a*b ≤ H p ∧ (a*b = H p ↔ a ≤ b+1 ∧ b ≤ a+1) := by
    have eq : (p-2)^2 = 4*(a*b) + (b-a)^2 := by
      rw [show p-2 = a+b by omega]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]
      ring
    unfold H
    by_cases k : b ≤ a+1
    · have : (b-a)^2 ≤ 1 := by nlinarith [show b-a ≤ 1 by omega]
      omega
    · have : 4 ≤ (b-a)^2 := by nlinarith [show 2 ≤ b-a by omega]
      omega
  rcases le_total x y with hl | hl
  · exact key x y hl h
  · have ht := key y x hl (by omega)
    rw [mul_comm y x] at ht
    exact ⟨ht.1, ht.2.trans and_comm⟩

theorem many_gap {x y : ℕ} (hp : 5 ≤ p) (h : x+y+4 ≤ p) :
    x*y + 2 ≤ H p := by
  have h1 : 4*(x*y) ≤ (x+y)^2 := by
    rcases le_total x y with hl | hl
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
      nlinarith [Nat.zero_le (z^2)]
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hl
      nlinarith [Nat.zero_le (z^2)]
  have h2 := Nat.pow_le_pow_left (show x+y ≤ p-2-2 by omega) 2
  have h3 : (p-2-2)^2 + 8 ≤ (p-2)^2 := by
    calc
      _ ≤ (p-2-2+2)^2 := by nlinarith [show 1 ≤ p-2-2 by omega]
      _ = _ := by rw [show p-2-2+2 = p-2 by omega]
  unfold H
  omega

#print axioms merger
#print axioms recip_bound
#print axioms split_bound
#print axioms many_gap

lemma scaled (hd : 0 < d) (X Y : Group) :
    (d : ℚ) * gain d X Y = P X * P Y *
      (d - (d * R X) * (d * R Y - 1)) := by
  rw [merger hd]
  ring

lemma shortest_pos (hd : 0 < d) (h : Short d X) : Pos X :=
  fun _ hx => lt_of_lt_of_le hd (h _ hx)

theorem merger_lower (hd : 0 < d) (hs : Short d (X+Y)) (hy : 1 ≤ Y.card) :
    P X * P Y * (1 - X.card * ((Y.card : ℚ) - 1) / d) ≤ gain d X Y := by
  obtain ⟨hx,hy'⟩ := short_add.mp hs
  have hp := mul_pos (p_pos (shortest_pos hd hx)) (p_pos (shortest_pos hd hy'))
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hY : (0 : ℚ) ≤ (Y.card : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hy)
  have ha := r_nonneg X
  have h := mul_le_mul (sub_le_sub_right (recip_bound hd hy').1 1)
    (recip_bound hd hx).1 (by positivity) hY
  apply le_of_mul_le_mul_left _ hd'
  rw [scaled hd, mul_left_comm, mul_sub, mul_one, mul_div_cancel₀ _ hd'.ne']
  apply mul_le_mul_of_nonneg_left _ hp.le
  linarith

theorem merger_rigid (hd : 0 < d) (hs : Short d (X+Y))
    (hb : X.card * (Y.card - 1) ≤ d) (h : gain d X Y ≤ 0) :
    X.card * (Y.card - 1) = d ∧ X = replicate X.card d ∧ Y = replicate Y.card d := by
  obtain ⟨hx,hy⟩ := short_add.mp hs
  have hp := mul_pos (p_pos (shortest_pos hd hx)) (p_pos (shortest_pos hd hy))
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hm := mul_nonpos_of_nonneg_of_nonpos hd'.le h
  rw [scaled hd] at hm
  have hc := le_of_mul_le_mul_left (hm.trans_eq (mul_zero (P X * P Y)).symm) hp
  have hl := sub_nonpos.mp hc
  have hB := pos_of_mul_pos_right (lt_of_lt_of_le hd' hl) (mul_nonneg hd'.le (r_nonneg X))
  have hA := pos_of_mul_pos_left (lt_of_lt_of_le hd' hl) hB.le
  obtain ⟨ha,ea⟩ := recip_bound hd hx
  obtain ⟨hb',eb⟩ := recip_bound hd hy
  have hy1 : 1 ≤ Y.card := by
    have : (1 : ℚ) ≤ Y.card := by linarith
    exact_mod_cast this
  have hmax : (X.card : ℚ) * ((Y.card : ℚ) - 1) ≤ d := by
    have t : ((X.card * (Y.card - 1) : ℕ) : ℚ) ≤ d := by exact_mod_cast hb
    rw [Nat.cast_mul, Nat.cast_sub hy1, Nat.cast_one] at t
    exact t
  have ha' := mul_le_mul_of_nonneg_right ha hB.le
  have hb'' := mul_le_mul_of_nonneg_left (sub_le_sub_right hb' 1) (hA.trans_le ha).le
  have eq : (X.card : ℚ) * ((Y.card : ℚ) - 1) = d := by linarith
  refine ⟨?_, ea.mp ?_, eb.mp ?_⟩
  · rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hy1, ← Nat.cast_mul] at eq
    exact_mod_cast eq
  · exact (mul_right_cancel₀ hB.ne' (by linarith :
      (d : ℚ) * R X * (d * R Y - 1) = X.card * (d * R Y - 1)))
  · have heq := mul_left_cancel₀ (hA.trans_le ha).ne' (by linarith :
      (X.card : ℚ) * (d * R Y - 1) = X.card * ((Y.card : ℚ) - 1))
    linarith

#print axioms merger_lower
#print axioms merger_rigid

lemma transfer_same (hd : 0 < d) (he : d+1 ≤ e) (hx : Pos X) :
    F (d ::ₘ (e+1) ::ₘ X) < F ((d+1) ::ₘ e ::ₘ X) := by
  have he' : 0 < e := by omega
  have h : (d : ℚ) < e := by exact_mod_cast (show d < e by omega)
  have t := mul_pos (p_pos hx) (mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg one_pos (r_nonneg X)))
  have pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      F (a ::ₘ b ::ₘ X) = P X * (a*b*(1+R X) + a + b) := by
    have : (b : ℚ) ≠ 0 := by positivity
    rw [f_cons ha, p_cons, r_cons]
    field_simp
    ring
  rw [pair _ _ hd (by omega), pair _ _ (by omega) he']
  push_cast
  linarith

lemma transfer_diff (hd : 0 < d) (he : d+1 ≤ e) (hx : Pos X) (hy : Pos Y) :
    F (d ::ₘ X) * F ((e+1) ::ₘ Y) < F ((d+1) ::ₘ X) * F (e ::ₘ Y) := by
  have he' : 0 < e := by omega
  have h : (1 : ℚ) ≤ e - (d : ℚ) := by
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1+d ≤ e by omega))
  have ht : 0 < ((e : ℚ)-d)*(1+R X)*(1+R Y) + (1+R X) - (1+R Y) := by
    have hr := r_nonneg X
    have hs := r_nonneg Y
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (1+R X)*(1+R Y) by positivity)
    linarith [mul_nonneg hr hs]
  rw [f_cons hd, f_cons (Nat.succ_pos e), f_cons (Nat.succ_pos d), f_cons he']
  push_cast
  linarith [mul_pos (mul_pos (p_pos hx) (p_pos hy)) ht]

#print axioms transfer_same
#print axioms transfer_diff

lemma h_pos (hp : 5 ≤ p) : 0 < H p := by
  have := Nat.pow_le_pow_left (show 3 ≤ p-2 by omega) 2
  unfold H
  omega

/-- The chosen minimum occurs once, and every remaining length is at most d+1. -/
lemma min_bound {k : ℕ} (ht : p * H p + 2 ≤ n)
    (hc : X.card + 1 = p) (hs : d + X.sum + k = n)
    (hb : ∀ x ∈ X, x ≤ d+1) :
    (k ≤ 2 → H p ≤ d) ∧ (k ≤ p → H p ≤ d+1) := by
  have h := sum_le_card_nsmul X (d+1) hb
  rw [Nat.nsmul_eq_mul] at h
  have h1 : n+1 ≤ p*(d+1)+k := by
    rw [← hc, add_mul, one_mul]
    omega
  constructor
  · intro hk
    by_contra! hlt
    have := Nat.mul_le_mul_left p (show d+1 ≤ H p by omega)
    omega
  · intro hk
    by_contra! hlt
    have := Nat.mul_le_mul_left p (show d+1+1 ≤ H p by omega)
    rw [mul_add, mul_one] at this
    omega

def Tie (p : ℕ) (G : Profile) : Prop :=
  ∃ a b : ℕ, a+b = p ∧ a ≤ b+1 ∧ b ≤ a+1 ∧
    G = replicate a (H p) ::ₘ replicate b (H p) ::ₘ 0

/-- In the two-group case, failure to improve pins down the order and profile. -/
theorem last_tie (ht : p * H p + 2 ≤ n)
    (hc : X.card + Y.card + 1 = p) (hs : d + (X+Y).sum + 2 = n)
    (hd : 0 < d) (hm : Short d (X+Y)) (hb : ∀ x ∈ X+Y, x ≤ d+1)
    (hg : gain d X Y ≤ 0) :
    n = p * H p + 2 ∧ Tie p ((d ::ₘ X) ::ₘ Y ::ₘ 0) := by
  have hy : 1 ≤ Y.card := by
    by_contra! h
    have hz : Y.card - 1 = 0 := by omega
    have he := (merger_rigid hd hm (by rw [hz,mul_zero]; omega) hg).1
    rw [hz,mul_zero] at he
    omega
  have hl := (min_bound ht (by rw [card_add]; exact hc) hs hb).1 le_rfl
  obtain ⟨hu,hiff⟩ := split_bound (x := X.card) (y := Y.card-1) (p := p) (by omega)
  obtain ⟨he,hx,hy'⟩ := merger_rigid hd hm (hu.trans hl) hg
  have hEq : d = H p := by omega
  have hbal := hiff.mp (he.trans hEq)
  have sx : X.sum = X.card * d := by
    calc
      _ = (replicate X.card d).sum := congrArg Multiset.sum hx
      _ = _ := by rw [sum_replicate, Nat.nsmul_eq_mul]
  have sy : Y.sum = Y.card * d := by
    calc
      _ = (replicate Y.card d).sum := congrArg Multiset.sum hy'
      _ = _ := by rw [sum_replicate, Nat.nsmul_eq_mul]
  rw [sum_add, sx, sy] at hs
  constructor
  · rw [← hEq, ← hc, add_mul, add_mul, one_mul]
    omega
  · refine ⟨X.card+1,Y.card,by omega,by omega,by omega,?_⟩
    rw [← hEq, replicate_succ]
    exact congrArg₂ Multiset.cons (congrArg (Multiset.cons d) hx)
      (congrArg (fun Z => Z ::ₘ (0 : Profile)) hy')

theorem many_strict (hp : 5 ≤ p) (hd : 0 < d) (hm : Short d (X+Y))
    (hl : H p ≤ d+1) (hc : X.card + Y.card + 3 ≤ p) :
    0 < gain d X Y := by
  have h : X.card * (Y.card-1) < d := by
    by_cases hy : 1 ≤ Y.card
    · have := many_gap (x := X.card) (y := Y.card-1) hp (by omega)
      omega
    · rw [show Y.card-1 = 0 by omega, mul_zero]
      exact hd
  by_contra! ht
  exact h.ne (merger_rigid hd hm h.le ht).1

#print axioms last_tie
#print axioms many_strict

def Valid (n p : ℕ) (G : Profile) :=
  Pos G.join ∧ G.join.card = p ∧ G.join.sum + G.card = n

def sq (X : Group) : ℕ := (X.map (fun x : ℕ => x^2)).sum
@[simp] lemma sq_cons : sq (d ::ₘ X) = d^2 + sq X := by simp [sq]
@[simp] lemma sq_add : sq (X+Y) = sq X + sq Y := by simp [sq]

def Stable (n p : ℕ) (G : Profile) :=
  ∀ T, Valid n p T → C G < C T →
    G.card ≤ T.card ∧ (T.card = G.card → sq G.join ≤ sq T.join)

theorem reduce (hv : Valid n p G) :
    ∃ T, Valid n p T ∧ (T = G ∨ C G < C T) ∧ Stable n p T := by
  classical
  let A := fun k => ∃ T, Valid n p T ∧ (T = G ∨ C G < C T) ∧ T.card = k
  have ha : ∃ k, A k := ⟨_,G,hv,Or.inl rfl,rfl⟩
  let k := Nat.find ha
  let B := fun s => ∃ T, Valid n p T ∧ (T = G ∨ C G < C T) ∧ T.card = k ∧ sq T.join = s
  have hb : ∃ s, B s := by
    obtain ⟨T,ht,hc,hk⟩ := Nat.find_spec ha
    exact ⟨_,T,ht,hc,hk,rfl⟩
  obtain ⟨T,ht,hc,hk,hs⟩ := Nat.find_spec hb
  refine ⟨T,ht,hc,?_⟩
  have hle : C G ≤ C T := by
    rcases hc with he | he
    · rw [he]
    · exact he.le
  intro U hu htu
  constructor
  · rw [hk]
    exact Nat.find_min' ha ⟨U,hu,Or.inr (hle.trans_lt htu),rfl⟩
  · intro he
    rw [hs]
    exact Nat.find_min' hb ⟨U,hu,Or.inr (hle.trans_lt htu),he.trans hk,rfl⟩

lemma stable_bal (hv : Valid n p G) (ht : Stable n p G) : Bal G.join := by
  intro d hd e he
  by_contra! h
  obtain _ | e := e
  · omega
  have hd' := hv.1 d hd
  have he' : 0 < e := by omega
  obtain ⟨A,hA,ha⟩ := mem_join.mp hd
  obtain ⟨X,rfl⟩ := exists_cons_of_mem ha
  obtain ⟨T,rfl⟩ := exists_cons_of_mem hA
  rw [join_cons, mem_add] at he
  rcases he with he | he
  · obtain ⟨Y,rfl⟩ := exists_cons_of_mem ((mem_cons.mp he).resolve_left (by omega))
    let U := ((d+1) ::ₘ e ::ₘ Y) ::ₘ T
    obtain ⟨hp,hc,hn⟩ := hv
    simp only [join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons] at hp hc hn
    have hu : Valid n p U := by
      simp only [Valid,U,join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons]
      exact ⟨⟨⟨by omega,he',hp.1.2.2⟩,hp.2⟩,hc,by omega⟩
    have hlt : C (((d ::ₘ (e+1) ::ₘ Y)) ::ₘ T) < C U := by
      simp only [U,c_cons]
      exact mul_lt_mul_of_pos_right (transfer_same hd' (by omega) hp.1.2.2) (c_pos hp.2)
    have hsq := (ht U hu hlt).2 (by simp only [U,card_cons])
    simp only [U,join_cons,sq_add,sq_cons] at hsq
    nlinarith only [h,hsq]
  · obtain ⟨B,hB,hb⟩ := mem_join.mp he
    obtain ⟨Y,rfl⟩ := exists_cons_of_mem hb
    obtain ⟨W,rfl⟩ := exists_cons_of_mem hB
    let U := ((d+1) ::ₘ X) ::ₘ (e ::ₘ Y) ::ₘ W
    obtain ⟨hp,hc,hn⟩ := hv
    simp only [join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons] at hp hc hn
    have hu : Valid n p U := by
      simp only [Valid,U,join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons]
      exact ⟨⟨⟨by omega,hp.1.2⟩,⟨he',hp.2.1.2⟩,hp.2.2⟩,hc,by omega⟩
    have hlt : C ((d ::ₘ X) ::ₘ ((e+1) ::ₘ Y) ::ₘ W) < C U := by
      simp only [U,c_cons,← mul_assoc]
      exact mul_lt_mul_of_pos_right (transfer_diff hd' (by omega) hp.1.2 hp.2.1.2) (c_pos hp.2.2)
    have hsq := (ht U hu hlt).2 (by simp only [U,card_cons])
    simp only [U,join_cons,sq_add,sq_cons] at hsq
    nlinarith only [h,hsq]

lemma stable_merge (hv : Valid n p ((d ::ₘ X) ::ₘ Y ::ₘ G))
    (ht : Stable n p ((d ::ₘ X) ::ₘ Y ::ₘ G)) : gain d X Y ≤ 0 := by
  by_contra! h
  let U := ((d+1) ::ₘ (X+Y)) ::ₘ G
  obtain ⟨hp,hc,hn⟩ := hv
  simp only [join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons] at hp hc hn
  have hu : Valid n p U := by
    simp only [Valid,U,join_cons,pos_add,pos_cons,card_add,card_cons,sum_add,sum_cons]
    exact ⟨⟨⟨by omega,hp.1.2,hp.2.1⟩,hp.2.2⟩,by omega,by omega⟩
  have hle : C ((d ::ₘ X) ::ₘ Y ::ₘ G) < C U := by
    simp only [U,c_cons,← mul_assoc]
    exact mul_lt_mul_of_pos_right (sub_pos.mp h) (c_pos hp.2.2)
  have := (ht U hu hle).1
  simp only [U,card_cons] at this
  omega

#print axioms reduce
#print axioms stable_bal
#print axioms stable_merge

lemma pick_min {α : Type} (S : Multiset α) (f : α → ℕ) (h : S ≠ 0) :
    ∃ x T, S = x ::ₘ T ∧ ∀ y ∈ T, f x ≤ f y := by
  classical
  obtain ⟨u,hu⟩ := exists_mem_of_ne_zero h
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image S.toFinset f ⟨u,mem_toFinset.mpr hu⟩
  obtain ⟨T,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp hx)
  exact ⟨x,T,rfl,fun y hy => hm y (mem_toFinset.mpr (mem_cons.mpr (.inr hy)))⟩

lemma global_min (h : X ≠ 0) : ∃ x ∈ X, Short x X := by
  obtain ⟨x,T,rfl,hm⟩ := pick_min X id h
  exact ⟨x, mem_cons_self _ _, by simp [Short]; exact hm⟩

def Winner (p n : ℕ) (G : Profile) :=
  (∃ D, G = D ::ₘ 0 ∧ Bal D) ∨ (n = p * H p + 2 ∧ Tie p G)

theorem classify (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n)
    (hv : Valid n p G) (ht : Stable n p G) : Winner p n G := by
  have hb := stable_bal hv ht
  obtain ⟨d,hd,hm⟩ := global_min (X := G.join) (card_pos.mp (by rw [hv.2.1]; omega))
  have hd' := hv.1 d hd
  have hu := hb d hd
  obtain ⟨A,hA,hda⟩ := mem_join.mp hd
  obtain ⟨X,rfl⟩ := exists_cons_of_mem hda
  obtain ⟨T,rfl⟩ := exists_cons_of_mem hA
  by_cases hz : T = 0
  · subst T
    exact .inl ⟨_,rfl,by simpa using hb⟩
  obtain ⟨Y,W,rfl,hY⟩ := pick_min T Multiset.card hz
  have hg := stable_merge hv ht
  have hc := hv.2.1
  have hs := hv.2.2
  rw [join_cons, join_cons, cons_add] at hm hu hc hs
  have hshort : Short d (X+Y) := by
    rw [← add_assoc] at hm
    exact (short_add.mp (show Short d (X+Y+W.join) from
      fun z hz => hm z (mem_cons.mpr (.inr hz)))).1
  by_cases hw : W = 0
  · subst W
    simp only [join_zero,add_zero,card_cons,card_add,card_zero,sum_cons] at hc hs hu
    exact .inr (last_tie hn hc hs hd' hshort
      (fun z hz => hu z (mem_cons.mpr (.inr hz))) hg)
  have hsize : 2 ≤ Y.card := by
    by_contra! h
    have he := (merger_rigid hd' hshort (by rw [show Y.card-1 = 0 by omega,mul_zero]; omega) hg).1
    rw [show Y.card-1 = 0 by omega,mul_zero] at he
    omega
  have hwc : W.card * 2 ≤ W.join.card := by
    rw [card_join, ← Nat.nsmul_eq_mul, ← card_map (f := Multiset.card) (s := W)]
    apply card_nsmul_le_sum
    intro z hz
    obtain ⟨Z,hZ,rfl⟩ := mem_map.mp hz
    exact hsize.trans (hY Z hZ)
  have hwpos := card_pos.mpr hw
  simp only [card_cons,sum_cons] at hc hs
  have hkc := hc
  rw [card_add,card_add] at hkc
  have hl := (min_bound hn hc hs
    (fun z hz => hu z (mem_cons.mpr (.inr hz)))).2 (by omega)
  exact ((many_strict hp hd' hshort hl (by omega)).not_ge hg).elim

theorem optimization (hp : 5 ≤ p) (hn : p * H p + 2 ≤ n)
    (hv : Valid n p G) :
    Winner p n G ∨ ∃ T, Valid n p T ∧ Winner p n T ∧ C G < C T := by
  obtain ⟨T,ht,h,hs⟩ := reduce hv
  have hw := classify hp hn ht hs
  rcases h with rfl | hlt
  · exact .inl hw
  · exact .inr ⟨T,ht,hw,hlt⟩

#print axioms optimization

lemma bal_unique (hx : Bal X) (hy : Bal Y) (hc : X.card = Y.card) (hs : X.sum = Y.sum) :
    X = Y := by
  induction X using Multiset.induction_on generalizing Y with
  | empty =>
    rw [card_zero] at hc
    exact (card_eq_zero.mp hc.symm).symm
  | cons x X ih =>
    rw [card_cons] at hc
    rw [sum_cons] at hs
    have hm : x ∈ Y := by
      by_contra h
      by_cases ha : ∀ y ∈ Y, x+1 ≤ y
      · have h1 := card_nsmul_le_sum ha
        have h2 := sum_le_card_nsmul X (x+1)
          (fun y he => hx x (mem_cons_self _ _) y (mem_cons.mpr (.inr he)))
        rw [Nat.nsmul_eq_mul, ← hc, add_mul, one_mul] at h1
        rw [Nat.nsmul_eq_mul] at h2
        omega
      · push Not at ha
        obtain ⟨y,hY,hlt⟩ := ha
        have hne : y ≠ x := by rintro rfl; contradiction
        have h1 := sum_le_card_nsmul Y (x-1) (by
          intro z hz
          have := hy y hY z hz
          have hn : z ≠ x := by rintro rfl; contradiction
          omega)
        have h2 := card_nsmul_le_sum (s := X) (a := x-1) (by
          intro z hz
          have := hx z (mem_cons.mpr (.inr hz)) x (mem_cons_self _ _)
          omega)
        rw [Nat.nsmul_eq_mul, ← hc, add_mul, one_mul] at h1
        rw [Nat.nsmul_eq_mul] at h2
        omega
    obtain ⟨T,rfl⟩ := exists_cons_of_mem hm
    rw [card_cons] at hc
    rw [sum_cons] at hs
    exact congrArg (Multiset.cons x) (ih
      (fun a ha b hb => hx a (mem_cons.mpr (.inr ha)) b (mem_cons.mpr (.inr hb)))
      (fun a ha b hb => hy a (mem_cons.mpr (.inr ha)) b (mem_cons.mpr (.inr hb)))
      (by omega) (by omega))

lemma eq_gain (hd : 0 < d) (hx : X = replicate X.card d)
    (hy : Y = replicate Y.card d) (hb : X.card * (Y.card-1) = d) :
    gain d X Y = 0 := by
  have hy1 : 1 ≤ Y.card := by
    by_contra! hn
    rw [show Y.card - 1 = 0 by omega,mul_zero] at hb
    omega
  have ha := (recip_bound hd (X := X)
    (fun x h => ((eq_replicate_card.mp hx) x h).ge)).2.mpr hx
  have hc := (recip_bound hd (X := Y)
    (fun y h => ((eq_replicate_card.mp hy) y h).ge)).2.mpr hy
  have ht : ((X.card * (Y.card-1) : ℕ) : ℚ) = d := by exact_mod_cast hb
  rw [Nat.cast_mul,Nat.cast_sub hy1,Nat.cast_one] at ht
  apply mul_left_cancel₀ (show (d : ℚ) ≠ 0 by positivity)
  rw [scaled hd,ha,hc,ht,sub_self,mul_zero,mul_zero]

def tieSpider (p : ℕ) : Group := (H p + 1) ::ₘ replicate (p-1) (H p)

lemma tie_count (hp : 5 ≤ p) (ht : Tie p G) :
    C G = F (tieSpider p) := by
  obtain ⟨a,b,hab,ha,hb,rfl⟩ := ht
  obtain _ | a := a
  · omega
  have hs := (split_bound (x := a) (y := b-1) (p := p) (by omega)).2.mpr
    ⟨by omega,by omega⟩
  have hg := eq_gain (X := replicate a (H p)) (Y := replicate b (H p))
    (h_pos hp) (by rw [card_replicate]) (by rw [card_replicate]) (by simpa using hs)
  rw [gain,← replicate_add,show a+b = p-1 by omega] at hg
  rw [replicate_succ,c_cons,c_cons,show C 0 = 1 by simp [C],mul_one]
  exact (sub_eq_zero.mp hg).symm

lemma tie_spider_ok (hp : 5 ≤ p) :
    Valid (p*H p+2) p (tieSpider p ::ₘ 0) ∧ Bal (tieSpider p) := by
  have hh := h_pos hp
  have hsum : H p + 1 + (p-1)*H p + 1 = p*H p+2 := by
    have he : (p-1+1)*H p = p*H p := congrArg (· * H p) (by omega)
    rw [add_mul,one_mul] at he
    omega
  simp only [tieSpider,Valid,join_cons,join_zero,add_zero,pos_cons,
    card_cons,card_zero,card_replicate,sum_cons,sum_replicate,Nat.nsmul_eq_mul]
  refine ⟨⟨⟨by omega,?_⟩,by omega,hsum⟩,?_⟩
  · intro x hx
    rw [(mem_replicate.mp hx).2]
    exact hh
  · intro x hx y hy
    simp only [mem_cons,mem_replicate] at hx hy
    omega

lemma balanced_exists (hp : 5 ≤ p) (hn : p*H p+2 ≤ n) :
    ∃ D : Group, Valid n p (D ::ₘ 0) ∧ Bal D := by
  let q := (n-1)/p
  let r := (n-1)%p
  have hp' : 0 < p := by omega
  have hr : r < p := Nat.mod_lt _ hp'
  have hn' : p ≤ n-1 := by
    have : p*1 ≤ p*H p := Nat.mul_le_mul_left p (h_pos hp)
    rw [mul_one] at this
    omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hp').mpr (by simpa using hn')
  have hm : r+p*q = n-1 := Nat.mod_add_div _ _
  have hsum : (p-r)*q + r*(q+1) + 1 = n := by
    have he : (p-r+r)*q = p*q := congrArg (· * q) (by omega)
    rw [add_mul] at he
    rw [mul_add,mul_one]
    omega
  refine ⟨replicate (p-r) q + replicate r (q+1),?_,?_⟩
  · simp only [Valid,join_cons,join_zero,add_zero,card_add,card_replicate,card_cons,
      card_zero,sum_add,sum_replicate,Nat.nsmul_eq_mul]
    refine ⟨?_,by omega,hsum⟩
    intro x hx
    simp only [mem_add,mem_replicate] at hx
    omega
  · intro x hx y hy
    simp only [mem_add,mem_replicate] at hx hy
    omega

lemma same_spider (hx : Valid n p (X ::ₘ 0)) (hy : Valid n p (Y ::ₘ 0))
    (bx : Bal X) (by' : Bal Y) : X = Y := by
  simp only [Valid,join_cons,join_zero,add_zero,card_cons,card_zero] at hx hy
  exact bal_unique bx by' (hx.2.1.trans hy.2.1.symm) (Nat.add_right_cancel (hx.2.2.trans hy.2.2.symm))

lemma winner_count (hp : 5 ≤ p) (hx : Valid n p (X ::ₘ 0)) (bx : Bal X)
    (hv : Valid n p G) (hw : Winner p n G) : C G = F X := by
  rcases hw with ⟨Y,rfl,by'⟩ | ⟨rfl,ht⟩
  · rw [same_spider hv hx by' bx,c_cons,show C 0 = 1 by simp [C],mul_one]
  · obtain ⟨hy,by'⟩ := tie_spider_ok hp
    rw [tie_count hp ht,same_spider hy hx by' bx]

theorem maximum (hp : 5 ≤ p) (hn : p*H p+2 ≤ n)
    (hx : Valid n p (X ::ₘ 0)) (bx : Bal X) (hv : Valid n p G) :
    C G ≤ F X ∧ (C G = F X ↔ G = X ::ₘ 0 ∨ (n = p * H p + 2 ∧ Tie p G)) := by
  have he : C G = F X ↔ Winner p n G := by
    refine ⟨fun h => ?_,winner_count hp hx bx hv⟩
    rcases optimization hp hn hv with hw | ⟨T,ht,hw,hl⟩
    · exact hw
    · rw [winner_count hp hx bx ht hw,h] at hl
      exact (lt_irrefl _ hl).elim
  constructor
  · rcases optimization hp hn hv with hw | ⟨T,ht,hw,hl⟩
    · exact (he.mpr hw).le
    · exact hl.le.trans_eq (winner_count hp hx bx ht hw)
  · rw [he]
    constructor
    · rintro (⟨D,rfl,bd⟩ | h)
      · exact .inl (by rw [same_spider hv hx bd bx])
      · exact .inr h
    · rintro (h | h)
      · exact .inl ⟨X,h,bx⟩
      · exact .inr h

def twins (p : ℕ) : Profile :=
  replicate (p/2) (H p) ::ₘ replicate (p-p/2) (H p) ::ₘ 0

lemma twins_ok (hp : 5 ≤ p) :
    Valid (p*H p+2) p (twins p) ∧ Tie p (twins p) ∧ (twins p).card = 2 := by
  refine ⟨?_,⟨p/2,p-p/2,by omega,by omega,by omega,rfl⟩,by simp [twins]⟩
  simp only [twins,Valid,join_cons,join_zero,add_zero,← replicate_add,
    show p/2+(p-p/2) = p by omega,card_replicate,card_cons,card_zero,sum_replicate,
    Nat.nsmul_eq_mul]
  refine ⟨?_,by trivial,by trivial⟩
  intro x hx
  rw [(mem_replicate.mp hx).2]
  exact h_pos hp

lemma tie_unique (ht : Tie p G) : G = twins p := by
  obtain ⟨a,b,hab,ha,hb,rfl⟩ := ht
  unfold twins
  rcases le_total a b with h | h
  · rw [show p/2 = a by omega,show p-a = b by omega]
  · rw [show p/2 = b by omega,show p-b = a by omega,cons_swap]

def Permanent (p N : ℕ) :=
  p+2 ≤ N ∧ ∀ m, N ≤ m → ∀ D : Group, Valid m p (D ::ₘ 0) → Bal D →
    ∀ T, Valid m p T → 2 ≤ T.card → C T < F D

theorem threshold (hp : 5 ≤ p) (N : ℕ) :
    Permanent p N ↔ p*H p+3 ≤ N := by
  constructor
  · intro h
    by_contra! hN
    obtain ⟨hv,ht,hc⟩ := twins_ok hp
    obtain ⟨hx,bx⟩ := tie_spider_ok hp
    have hl := h.2 (p*H p+2) (by omega) _ hx bx _ hv hc.ge
    exact hl.ne (tie_count hp ht)
  · intro h
    have hmul : p*1 ≤ p*H p := Nat.mul_le_mul_left p (h_pos hp)
    rw [mul_one] at hmul
    refine ⟨by omega,?_⟩
    intro m hm D hx bx T hv ht
    obtain ⟨hle,he⟩ := maximum hp (by omega) hx bx hv
    apply lt_of_le_of_ne hle
    intro heq
    rcases he.mp heq with rfl | he'
    · simp at ht
    · omega

#print axioms eq_gain
#print axioms balanced_exists
#print axioms maximum
#print axioms tie_unique
#print axioms twins_ok
#print axioms threshold
end Spider
