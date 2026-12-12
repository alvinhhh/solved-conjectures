import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Best finite binary linear sketches

A column list represents the sum of the columns selected by independent
Bernoulli bits. The main result, `finite_interior_full`, uses exactly n
columns in the binary k-cube. It compares full-rank lists by stochastic
kernels shared by both hypotheses. The intermediate result `finite_interior`
omits zero columns, which preserve the output law.

The proof counts distinct subset sums to measure rank. For parameters
below one half, split each Bernoulli bit into a mixture of zero and a fair
bit. Averaging a test over the latter introduces a translation period.
Each new independent period doubles the number of known periods, so
at most k such steps can cost a likelihood factor. A redundant nonzero
column yields strict slack. Comparing complementary parameters separately
then gives the result for the entire open square off the diagonal.
-/
namespace SketchExistence
noncomputable section
open Finset

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Expectation of a test applied to the sketch. -/
def E (p : ℝ) : List V → (V → ℝ) → ℝ
  | [], f => f 0
  | v :: l, f => (1-p) * E p l f + p * E p l (fun x => f (x+v))

def atom (s : V) : V → ℝ := fun x => if x = s then 1 else 0

def mass (p : ℝ) (l : List V) (s : V) := E p l (atom s)

/-- All binary subset sums, including the empty sum. -/
def reach : List V → Finset V
  | [] => {0}
  | v :: l => reach l ∪ (reach l).image (· + v)

def Binary (V : Type*) [AddCommGroup V] := ∀ x : V, x + x = 0

variable (two : Binary V)
include two

omit [DecidableEq V] in
lemma cancel (x v : V) : x + v + v = x := by rw [add_assoc, two, add_zero]

omit [DecidableEq V] in
lemma swap_eq (x v s : V) : x + v = s ↔ x = s + v := by
  constructor
  · rintro rfl
    exact (cancel two x v).symm
  · rintro rfl
    exact cancel two s v

lemma mass_cons (p : ℝ) (v : V) (l : List V) (s : V) :
    mass p (v :: l) s = (1-p) * mass p l s + p * mass p l (s+v) := by
  simp only [mass, E, atom, swap_eq two _ v s]
  rfl

lemma mem_cons (v : V) (l : List V) (s : V) :
    s ∈ reach (v :: l) ↔ s ∈ reach l ∨ s+v ∈ reach l := by
  simp [reach, swap_eq two _ v s]

lemma closed (l : List V) {x y : V} (hx : x ∈ reach l) (hy : y ∈ reach l) :
    x + y ∈ reach l := by
  induction l generalizing x y with
  | nil => simp [reach] at *
           simp [hx, hy]
  | cons v l ih =>
    rw [mem_cons two] at hx hy ⊢
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl (ih hx hy)
    · exact Or.inr (by rw [add_assoc]; exact ih hx hy)
    · exact Or.inr (by rw [add_right_comm]; exact ih hx hy)
    · have h := ih hx hy
      rw [← add_assoc, add_right_comm x v y, cancel two] at h
      exact Or.inl h

lemma split_card (v : V) (l : List V) (hv : v ∉ reach l) :
    (reach (v :: l)).card = (reach l).card * 2 := by
  have hd : Disjoint (reach l) ((reach l).image (· + v)) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have hc := closed two l hy hx
    rw [← add_assoc, two, zero_add] at hc
    exact hv hc
  rw [reach, card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective v),
    Nat.mul_two]

lemma same_reach (v : V) (l : List V) (hv : v ∈ reach l) :
    reach (v :: l) = reach l := by
  ext x
  rw [mem_cons two]
  refine or_iff_left_of_imp ?_
  intro h
  simpa only [cancel two] using closed two l h hv

omit two [DecidableEq V] in
lemma E_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List V)
    {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ E p l f := by
  induction l generalizing f with
  | nil => exact hf 0
  | cons v l ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (ih hf))
      (mul_nonneg hp (ih (fun x => hf (x+v))))

omit two in
lemma mnn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List V) (s : V) :
    0 ≤ mass p l s := by
  apply E_nonneg hp hp'
  intro x
  unfold atom
  split <;> simp

lemma positive {p : ℝ} (hp : 0 < p) (hp' : p < 1) (l : List V) (s : V) :
    0 < mass p l s ↔ s ∈ reach l := by
  induction l generalizing s with
  | nil => by_cases h : s = 0 <;> simp [mass, E, atom, reach, eq_comm, h]
  | cons v l ih =>
    rw [mass_cons two, mem_cons two, ← ih, ← ih]
    have ha := mnn hp.le hp'.le l s
    have hb := mnn hp.le hp'.le l (s+v)
    have hc := sub_pos.mpr hp'
    constructor
    · intro h
      by_contra! hn
      rw [hn.1.antisymm ha, hn.2.antisymm hb] at h
      simp at h
    · rintro (h|h)
      · exact add_pos_of_pos_of_nonneg (mul_pos hc h) (mul_nonneg hp.le hb)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le ha) (mul_pos hp h)

omit two [DecidableEq V] in
lemma E_add (p : ℝ) (l : List V) (f g : V → ℝ) :
    E p l (fun x => f x + g x) = E p l f + E p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons v l ih =>
    simp only [E, ih]
    ring

omit two in
lemma reach_zero (l : List V) : 0 ∈ reach l := by
  induction l with
  | nil => simp [reach]
  | cons v l ih => exact mem_union_left _ ih

omit two in
lemma subreach (v : V) (l : List V) : reach l ⊆ reach (v :: l) :=
  subset_union_left

/-- Forcing a fair bit adds a period to a test. -/
def pair (v : V) (f : V → ℝ) (x : V) := f x + f (x+v)

omit two [DecidableEq V] in
lemma step_bound {a b q : ℝ} (ha0 : 0 < a) (hb' : b ≤ 1/2) (hab : a = b*q)
    (k : ℕ) (l : List V) (v : V) (f : V → ℝ)
    (h : q^(k+1) * E b l f ≤ E a l f)
    (h' : q^k * E b l (pair v f) ≤ E a l (pair v f)) :
    q^(k+1) * E b (v :: l) f + 2*(b-a) * E a l f ≤ E a (v :: l) f := by
  unfold pair at h'
  rw [E_add, E_add] at h'
  rw [E, E, pow_succ]
  rw [pow_succ] at h
  have ha := ha0.le
  subst a
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*b by linarith),
    mul_le_mul_of_nonneg_left h' ha]

/-- Each extra period doubles the set of known periods. All periods used
here lie in the ambient span R, so at most k doublings remain. -/
lemma thin {a b q : ℝ} (ha : 0 < a) (hab : a = b*q) (hb : 0 < b)
    (hb' : b ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    (R : Finset V) (hc : ∀ x ∈ R, ∀ y ∈ R, x+y ∈ R)
    (l : List V) (hl : ∀ v ∈ l, v ∈ R) (k : ℕ)
    (H : Finset V) (hH : H ⊆ R) (hk : H.card * 2^k = R.card)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hp : ∀ v ∈ H, ∀ x, f (x+v) = f x) :
    q^k * E b l f ≤ E a l f := by
  induction l generalizing k H f with
  | nil =>
    simp only [E]
    exact mul_le_of_le_one_left (hf 0) (pow_le_one₀ hq.le hq'.le)
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    have ht : ∀ w ∈ l, w ∈ R := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    have h := ih ht k H hH hk f hf hp
    by_cases he : ∀ x, f (x+v) = f x
    · have e : (fun x => f (x+v)) = f := funext he
      rw [E, E, e]
      linarith only [h]
    have hd : Disjoint H (H.image (· + v)) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hu'
      apply he
      intro x
      rw [← hp w hw (x+v), add_assoc, add_comm v w, hp _ hu]
    let T := H ∪ H.image (· + v)
    have hT : T ⊆ R := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hH hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact hc w (hH hw) v hv
    have hcard : T.card = H.card * 2 := by
      unfold T
      rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective v),
        Nat.mul_two]
    cases k with
    | zero =>
      have hn : 0 < R.card := Finset.card_pos.mpr ⟨v,hv⟩
      have hle := card_le_card hT
      simp only [pow_zero, mul_one] at hk
      omega
    | succ k =>
      have htk : T.card * 2^k = R.card := by
        rw [hcard, mul_assoc, ← pow_succ', hk]
      have hp' : ∀ w ∈ T, ∀ x, pair v f (x+w) = pair v f x := by
        intro w hw x
        unfold pair
        rcases mem_union.mp hw with hw|hw
        · rw [hp w hw, add_right_comm x w v, hp w hw]
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        rw [← add_assoc, cancel two, add_right_comm x u v, hp u hu, hp u hu, add_comm]
      have h' := ih ht k T hT htk (pair v f) (fun x => add_nonneg (hf x) (hf (x+v))) hp'
      have hab' : a < b := hab.trans_lt (mul_lt_of_lt_one_right hb hq')
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (by linarith : 0 ≤ 2*(b-a)) (E_nonneg ha.le (by linarith) l hf)))
        (step_bound ha hb' hab k l v f h h')

omit two in
lemma mem_reach {v : V} {l : List V} (hv : v ∈ l) : v ∈ reach l := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · exact mem_union_right _ (mem_image.mpr ⟨0, reach_zero l, zero_add _⟩)
    · exact subreach w l (ih h)

lemma vanish {p : ℝ} (hp : 0 < p) (hp' : p < 1) {l : List V} {s : V}
    (hs : s ∉ reach l) : mass p l s = 0 :=
  le_antisymm (not_lt.mp ((positive two hp hp' l s).not.mpr hs)) (mnn hp.le hp'.le l s)

lemma rank_split {l : List V} {v : V} {k : ℕ}
    (hk : (reach (v :: l)).card = 2^k) (hv : v ∉ reach l) :
    ∃ j, k = j+1 ∧ (reach l).card = 2^j := by
  rw [split_card two v l hv] at hk
  cases k with
  | zero => rw [pow_zero] at hk; omega
  | succ j =>
    rw [pow_succ] at hk
    exact ⟨j, rfl, by omega⟩

/-- For a redundant nonzero column, the residual term from the zero branch
is strictly positive at every reachable output. -/
lemma dependent_strict {a b q : ℝ} (ha : 0 < a) (hab : a = b*q) (hb : 0 < b)
    (hb' : b ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    {k : ℕ} {l : List V} {v s : V} (hk : (reach l).card = 2^k)
    (hv : v ∈ reach l) (hv0 : v ≠ 0) (hs : s ∈ reach l) :
    q^k * mass b (v :: l) s < mass a (v :: l) s := by
  have h0 := reach_zero l
  have hH : ({v,0} : Finset V) ⊆ reach l := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hv
    · exact h0
  have hcard : ({v,0} : Finset V).card = 2 := by simp [hv0]
  cases k with
  | zero =>
    have h := card_le_card hH
    rw [pow_zero] at hk
    omega
  | succ k =>
    have hc : ∀ x ∈ reach l, ∀ y ∈ reach l, x+y ∈ reach l :=
      fun _ hx _ hy => closed two l hx hy
    have hl : ∀ w ∈ l, w ∈ reach l := fun _ hw => mem_reach hw
    have hf : ∀ x, 0 ≤ atom s x := by intro x; unfold atom; split <;> simp
    have h := thin two ha hab hb hb' hq hq' (reach l) hc l hl (k+1) {0}
      (singleton_subset_iff.mpr h0) (by simp [hk]) (atom s) hf (by simp)
    have h' := thin two ha hab hb hb' hq hq' (reach l) hc l hl k {v,0} hH
      (by rw [hcard, ← pow_succ', hk]) (pair v (atom s))
      (fun x => add_nonneg (hf x) (hf (x+v))) (by
        intro w hw x
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl|rfl
        · simp only [pair, cancel two, add_comm (atom s (x+w)) (atom s x)]
        · simp)
    have hlt := hab.trans_lt (mul_lt_of_lt_one_right hb hq')
    have hp := (positive two ha (by linarith) l s).mpr hs
    exact lt_of_lt_of_le (lt_add_of_pos_right _
      (mul_pos (by linarith : 0 < 2*(b-a)) hp)) (step_bound ha hb' hab k l v (atom s) h h')

/-- With an independent leading column, the leading bit is determined. -/
lemma peel {v s : V} {l : List V} (hv : v ∉ reach l) (hs : s ∈ reach (v :: l)) :
    ∃ t ∈ reach l, ∃ z : Bool, s = (if z then t+v else t) ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        mass p (v :: l) s = (if z then p else 1-p) * mass p l t := by
  rcases (mem_cons two v l s).mp hs with h|h
  · have hn : s+v ∉ reach l := by
      intro he
      have hc := closed two l h he
      rw [← add_assoc, two, zero_add] at hc
      exact hv hc
    refine ⟨s,h,false,rfl,fun p hp hp' => ?_⟩
    rw [mass_cons two, vanish two hp hp' hn, mul_zero, add_zero]
    rfl
  · have hn : s ∉ reach l := by
      intro he
      have hc := closed two l he h
      rw [← add_assoc, two, zero_add] at hc
      exact hv hc
    refine ⟨s+v,h,true,(cancel two s v).symm,fun p hp hp' => ?_⟩
    rw [mass_cons two, vanish two hp hp' hn, mul_zero, zero_add]
    rfl

/-- Strict lower likelihood bound in the lower half of the parameter interval. -/
theorem strict_lower {a b q : ℝ} (ha : 0 < a) (hab : a = b*q) (hb : 0 < b)
    (hb' : b ≤ 1/2) (hq : 0 < q) (hq' : q < 1)
    {k : ℕ} {l : List V} (hk : (reach l).card = 2^k)
    (hn : 0 ∉ l) (hl : k < l.length) {s : V} (hs : s ∈ reach l) :
    q^k * mass b l s < mass a l s := by
  have hlt := hab.trans_lt (mul_lt_of_lt_one_right hb hq')
  induction l generalizing k s with
  | nil => simp at hl
  | cons v l ih =>
    simp only [List.mem_cons, not_or] at hn
    by_cases hv : v ∈ reach l
    · rw [same_reach two v l hv] at hk hs
      exact dependent_strict two ha hab hb hb' hq hq' hk hv (Ne.symm hn.1) hs
    obtain ⟨j,rfl,hj⟩ := rank_split two hk hv
    obtain ⟨t,ht,z,_,hm⟩ := peel two hv hs
    rw [hm a ha (by linarith),hm b hb (by linarith),pow_succ]
    have h := ih hj hn.2 (by simpa using hl) ht
    have hp : 0 < mass a l t := (positive two ha (by linarith) l t).mpr ht
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := mul_lt_mul_of_pos_left h (show 0 < q*(1-b) by
        exact mul_pos hq (by linarith))
      have h2 := mul_lt_mul_of_pos_right (show q*(1-b) < 1-a by linarith) hp
      linarith only [h1,h2]
    · simp only [↓reduceIte]
      have h1 := mul_lt_mul_of_pos_left h ha
      rw [hab] at h1 ⊢
      linarith only [h1]

#print axioms strict_lower

/-- For complementary parameters even the least likely output at a dominates
the most likely output at b after scaling. Equality identifies the all-ones
input and precludes every redundant nonzero column. -/
theorem complement_bound {a b q : ℝ} (ha : 0 < a) (hab : a = b*q) (hb : 0 < b)
    (hsum : a+b = 1) (hq : 0 < q) (hq' : q < 1)
    {k : ℕ} {l : List V} (hk : (reach l).card = 2^k) (hn : 0 ∉ l)
    {x y : V} (hx : x ∈ reach l) (hy : y ∈ reach l) :
    q^k * mass b l y ≤ mass a l x ∧
    (q^k * mass b l y = mass a l x → l.length = k ∧ x = l.sum) := by
  have hlt := hab.trans_lt (mul_lt_of_lt_one_right hb hq')
  have ha' : a < 1 := by linarith
  have hb' : b < 1 := by linarith
  induction l generalizing k x y with
  | nil =>
    simp only [reach, mem_singleton] at hx hy
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ j => simp only [reach,card_singleton,pow_succ] at hk; omega
    simp [hx,hy,hk0,mass,E,atom]
  | cons v l ih =>
    simp only [List.mem_cons,not_or] at hn
    by_cases hv : v ∈ reach l
    · rw [same_reach two v l hv] at hk hx hy
      have h := ih hk hn.2 hx (closed two l hy hv)
      have h' := ih hk hn.2 (closed two l hx hv) hy
      have h1 := mul_le_mul_of_nonneg_left h.1 hb.le
      have h2 := mul_le_mul_of_nonneg_left h'.1 ha.le
      rw [mass_cons two,mass_cons two,show 1-b = a by linarith,show 1-a = b by linarith]
      refine ⟨by linarith only [h1,h2], fun he => ?_⟩
      have he1 := h.2 (mul_left_cancel₀ hb.ne' (by linarith only [he,h1,h2]))
      have he2 := h'.2 (mul_left_cancel₀ ha.ne' (by linarith only [he,h1,h2]))
      exact (hn.1 (add_left_cancel (show x+0 = x+v by rw [add_zero,he2.2,he1.2]))).elim
    obtain ⟨j,rfl,hj⟩ := rank_split two hk hv
    obtain ⟨u,hu,z,hx',hm⟩ := peel two hv hx
    obtain ⟨t,ht,w,_,hm'⟩ := peel two hv hy
    have h := ih hj hn.2 hu ht
    have hp := (positive two ha ha' l u).mpr hu
    have hwb : (if w then b else 1-b) ≤ b := by split <;> linarith
    have h0 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hwb (mnn hb.le hb'.le l t))
      (pow_nonneg hq.le (j+1))
    have h1 : q^(j+1) * (b * mass b l t) = a * (q^j * mass b l t) := by
      rw [hab,pow_succ]; ring
    rw [hm' b hb hb',hm a ha ha']
    have hh := h0.trans (h1.le.trans (mul_le_mul_of_nonneg_left h.1 ha.le))
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hh' := hh.trans_lt (mul_lt_mul_of_pos_right (show a < 1-a by linarith) hp)
      exact ⟨hh'.le,fun he => (hh'.ne he).elim⟩
    · simp only [↓reduceIte] at hx' ⊢
      refine ⟨hh,fun he => ?_⟩
      have he' := h.2 (mul_left_cancel₀ ha.ne' (le_antisymm
        (mul_le_mul_of_nonneg_left h.1 ha.le) (he.ge.trans (h0.trans h1.le))))
      simp [hx',he'.1,he'.2,add_comm]

/-- The normalized comparison includes parameters straddling one half.
Factor the ratio at 1-b and compare the complementary pair separately. -/
theorem strict_normalized {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsum : a+b ≤ 1) {k : ℕ} {l : List V} (hk : (reach l).card = 2^k)
    (hn : 0 ∉ l) (hl : k < l.length) {s : V} (hs : s ∈ reach l) :
    (a/b)^k * mass b l s < mass a l s := by
  have hb := ha.trans hab
  have hr : ∀ x y : ℝ, 0 < y → x = y*(x/y) := by
    intro x y hy
    rw [mul_div_cancel₀ _ hy.ne']
  by_cases h : b ≤ 1/2
  · exact strict_lower two ha (hr a b hb) hb h (div_pos ha hb)
      ((div_lt_one hb).mpr hab) hk hn hl hs
  let c := 1-b
  have hc : 0 < c := by unfold c; linarith
  have hcb : c < b := by unfold c; linarith
  have h' := complement_bound two hc (hr c b hb) hb (by unfold c; ring)
    (div_pos hc hb) ((div_lt_one hb).mpr hcb) hk hn hs hs
  have he : (c/b)^k * mass b l s < mass c l s :=
    h'.1.lt_of_ne (fun he => (Nat.ne_of_lt hl) (h'.2 he).1.symm)
  rcases (show a ≤ c by unfold c; linarith).eq_or_lt with hac|hac
  · rw [hac]; exact he
  have hf := strict_lower two ha (hr a c hc) hc (by unfold c; linarith)
    (div_pos ha hc) ((div_lt_one hc).mpr hac) hk hn hl hs
  have he' := mul_lt_mul_of_pos_left he (pow_pos (div_pos ha hc) k)
  rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hc.ne'] at he'
  exact he'.trans hf

#print axioms strict_normalized

omit two [DecidableEq V] in
lemma weighted {I : Type*} [Fintype I] (p : ℝ) (l : List V)
    (g : I → V → ℝ) (c : I → ℝ) :
    E p l (fun x => ∑ i, g i x * c i) = ∑ i, E p l (g i) * c i := by
  induction l generalizing g with
  | nil => rfl
  | cons v l ih =>
    rw [E,ih,ih (fun i x => g i (x+v)),mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [E]; ring)

omit [DecidableEq V] in
lemma flip (p : ℝ) (l : List V) (f : V → ℝ) :
    E (1-p) l f = E p l (fun x => f (x+l.sum)) := by
  induction l generalizing f with
  | nil => simp [E]
  | cons v l ih =>
    rw [E,ih,ih,E,List.sum_cons]
    rw [add_comm v l.sum]
    simp only [← add_assoc]
    have e : ∀ x : V, x + v + l.sum = x + l.sum + v := fun x => add_right_comm _ _ _
    simp only [e, cancel two]
    ring

omit two in
lemma expand [Fintype V] (p : ℝ) (l : List V) (f : V → ℝ) :
    E p l f = ∑ s, mass p l s * f s := by
  unfold mass
  rw [← weighted]
  simp [atom, ite_mul]

/-- A nonnegative test with the all-ones probabilities of truncation rules
out a sketch with more than k nonzero columns. -/
theorem obstruction [Fintype V] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsum : a+b ≤ 1) {k : ℕ} {l : List V} (hk : (reach l).card = 2^k)
    (hall : reach l = univ) (hn : 0 ∉ l)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hfa : E a l f = a^k) (hfb : E b l f = b^k) :
    l.length ≤ k := by
  by_contra! hl
  have hb := ha.trans hab
  have hne : ∃ x, 0 < f x := by
    by_contra! h
    have hz : ∀ x, f x = 0 := fun x => (h x).antisymm (hf x)
    rw [expand] at hfb
    simp only [hz,mul_zero,sum_const_zero] at hfb
    exact (pow_pos hb k).ne hfb
  obtain ⟨x,hx⟩ := hne
  have h : ∀ s, (a/b)^k * mass b l s < mass a l s :=
    fun s => strict_normalized two ha hab hsum hk hn hl (by rw [hall]; exact mem_univ s)
  have he : (a/b)^k * E b l f < E a l f := by
    rw [expand,expand,mul_sum]
    apply Finset.sum_lt_sum
    · intro s _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h s).le (hf s)
    · exact ⟨x,mem_univ _,by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (h x) hx⟩
  rw [hfb,hfa,div_pow,div_mul_cancel₀ _ (pow_pos hb k).ne'] at he
  exact lt_irrefl _ he

omit two in
lemma card_bound (l : List V) : (reach l).card ≤ 2^l.length := by
  induction l with
  | nil => simp [reach]
  | cons v l ih =>
    rw [reach, List.length_cons, pow_succ]
    have h' := card_union_le (reach l) ((reach l).image (· + v))
    have h'' := card_image_le (s := reach l) (f := (· + v))
    omega

lemma basis_tail {v : V} {l : List V}
    (h : (reach (v :: l)).card = 2^(v :: l).length) :
    v ∉ reach l ∧ (reach l).card = 2^l.length := by
  rw [List.length_cons,pow_succ] at h
  by_cases hv : v ∈ reach l
  · rw [same_reach two v l hv] at h
    have h1 := card_bound l
    have h2 : 0 < (reach l).card := card_pos.mpr ⟨_,reach_zero l⟩
    omega
  rw [split_card two v l hv] at h
  exact ⟨hv,by omega⟩

omit two in
lemma E_congr (p : ℝ) (l : List V) {f g : V → ℝ} (h : ∀ x ∈ reach l, f x = g x) :
    E p l f = E p l g := by
  induction l generalizing f g with
  | nil => exact h _ (reach_zero _)
  | cons v l ih =>
    rw [E,E,ih (f := f) (g := g) (fun x hx => h x (subreach v l hx))]
    congr 1
    exact congrArg (p * ·) (ih (fun x hx => h _ (mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩))))

lemma all_ones {t : List V} (ht : (reach t).card = 2^t.length)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : mass p t t.sum = p^t.length := by
  induction t with
  | nil => simp [mass,E,atom]
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := basis_tail two ht
    have hs : l.sum ∈ reach l := by
      clear ih hv hl ht
      induction l with
      | nil => simp [reach]
      | cons w l ih =>
        rw [List.sum_cons,add_comm]
        exact mem_union_right _ (mem_image.mpr ⟨_,ih,rfl⟩)
    have hn : l.sum + v ∉ reach l := by
      intro h
      have hc := closed two l hs h
      rw [← add_assoc,two,zero_add] at hc
      exact hv hc
    rw [List.sum_cons,add_comm v l.sum,mass_cons two,vanish two hp hp' hn,
      cancel two,ih hl,mul_zero,zero_add,List.length_cons,pow_succ']

/-- A list with 2^length distinct subset sums reveals every input bit. -/
lemma recode {t l : List V} (ht : (reach t).card = 2^t.length)
    (hl : l.length = t.length) :
    ∃ g : V → V, ∀ (p : ℝ) (f : V → ℝ), E p l f = E p t (fun x => f (g x)) := by
  induction t generalizing l with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hl
    subst l
    exact ⟨id,fun _ _ => rfl⟩
  | cons v t ih =>
    obtain ⟨hv,h⟩ := basis_tail two ht
    cases l with
    | nil => simp at hl
    | cons w l =>
      obtain ⟨g,hg⟩ := ih h (by simpa using hl)
      refine ⟨fun x => if x ∈ reach t then g x else g (x+v)+w,fun p f => ?_⟩
      rw [E,E,hg,hg]
      congr 1
      · apply congrArg ((1-p) * ·)
        apply E_congr
        intro x hx
        simp [hx]
      · apply congrArg (p * ·)
        apply E_congr
        intro x hx
        have hn : x+v ∉ reach t := by
          intro hx'
          have hc := closed two t hx hx'
          rw [← add_assoc,two,zero_add] at hc
          exact hv hc
        simp [hn,cancel two]

variable [Fintype V]

/-- A single stochastic kernel simulates the target under both laws. -/
def Dominates (a b : ℝ) (source target : List V) : Prop :=
  ∃ K : V → V → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
    ∀ p : ℝ, p = a ∨ p = b → ∀ y, mass p target y = E p source (fun x => K x y)

/-- Full rank, with zero columns omitted. -/
def Valid (n : ℕ) (l : List V) : Prop :=
  l.length ≤ n ∧ 0 ∉ l ∧ reach l = univ

def Best (a b : ℝ) (n : ℕ) (l : List V) : Prop :=
  Valid n l ∧ ∀ m, Valid n m → Dominates a b l m

/-- Any sketch simulating truncation has at most k nonzero columns. -/
theorem necessary {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hne : a ≠ b)
    {k n : ℕ} (hc : Fintype.card V = 2^k)
    {t l : List V} (ht : Valid n t) (hlen : t.length = k)
    (hl : Valid n l) (hd : Dominates a b l t) : l.length ≤ k := by
  have hk : (reach l).card = 2^k := by rw [hl.2.2,card_univ,hc]
  have ht' : (reach t).card = 2^t.length := by rw [ht.2.2,card_univ,hc,hlen]
  obtain ⟨K,hK,_,hs⟩ := hd
  have htest : ∀ p : ℝ, p = a ∨ p = b → 0 < p → p < 1 →
      E p l (fun x => K x t.sum) = p^k := by
    intro p h hp hp'
    rw [← hs p h, all_ones two ht' hp hp', hlen]
  have hflip : ∀ p : ℝ, p = a ∨ p = b → 0 < p → p < 1 →
      E (1-p) l (fun x => K (x+l.sum) 0) = (1-p)^k := by
    intro p h hp hp'
    have h1 := all_ones two ht' (sub_pos.mpr hp') (show 1-p < 1 by linarith)
    unfold mass at h1
    rw [flip two,hlen] at h1
    have he : (fun x => atom t.sum (x+t.sum)) = atom 0 := by
      funext x
      simp only [atom, swap_eq two _ t.sum t.sum,two t.sum]
    rw [he] at h1
    rw [flip two]
    simp only [cancel two]
    exact (hs p h 0).symm.trans h1
  by_cases h : a+b ≤ 1
  · rcases hne.lt_or_gt with hlt|hlt
    · exact obstruction two ha hlt h hk hl.2.2 hl.2.1 _ (fun x => hK x t.sum)
        (htest a (.inl rfl) ha ha') (htest b (.inr rfl) hb hb')
    · exact obstruction two hb hlt (by linarith) hk hl.2.2 hl.2.1 _ (fun x => hK x t.sum)
        (htest b (.inr rfl) hb hb') (htest a (.inl rfl) ha ha')
  · rcases hne.lt_or_gt with hlt|hlt
    · exact obstruction two (sub_pos.mpr hb') (sub_lt_sub_left hlt 1) (by linarith)
        hk hl.2.2 hl.2.1 (fun x => K (x+l.sum) 0) (fun x => hK _ _)
        (hflip b (.inr rfl) hb hb') (hflip a (.inl rfl) ha ha')
    · exact obstruction two (sub_pos.mpr ha') (sub_lt_sub_left hlt 1) (by linarith)
        hk hl.2.2 hl.2.1 (fun x => K (x+l.sum) 0) (fun x => hK _ _)
        (hflip a (.inl rfl) ha ha') (hflip b (.inr rfl) hb hb')

/-- Interior existence theorem for finite binary linear sketches. The list t
is any basis, representing truncation up to an invertible output map. -/
theorem interior_existence {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hne : a ≠ b)
    {k n : ℕ} (hc : Fintype.card V = 2^k)
    {t : List V} (ht : Valid n t) (hlen : t.length = k) :
    (∃ l : List V, Best a b n l) ↔ Best a b n t := by
  refine ⟨?_,fun h => ⟨t,h⟩⟩
  rintro ⟨l,hl,hbest⟩
  have hle := necessary two ha ha' hb hb' hne hc ht hlen hl (hbest t ht)
  have hlo : 2^k ≤ (2:ℕ)^l.length := by
    have h := card_bound l
    rwa [hl.2.2,card_univ,hc] at h
  have he : l.length = t.length := by
    rw [hlen]
    exact le_antisymm hle ((pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).le_iff_le.mp hlo)
  obtain ⟨g,hg⟩ := recode two (t := t) (by rw [ht.2.2,card_univ,hc,hlen]) he
  refine ⟨ht,fun m hm => ?_⟩
  obtain ⟨K,hK,hrow,hs⟩ := hbest m hm
  exact ⟨fun x => K (g x),fun x => hK _,fun x => hrow _,
    fun p hp y => (hs p hp y).trans (hg p (fun x => K x y))⟩

#print axioms necessary
#print axioms interior_existence
omit two

abbrev Cube (k : ℕ) := Fin k → ZMod 2

lemma cube_binary (k : ℕ) : Binary (Cube k) := by
  intro x
  funext i
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) (x i)

def unitCol {k : ℕ} (i : Fin k) : Cube k := fun j => if i = j then 1 else 0

/-- The k coordinate columns. The remaining n-k inputs are unused. -/
def truncation (k : ℕ) : List (Cube k) := List.ofFn unitCol

lemma truncation_valid {k n : ℕ} (hkn : k ≤ n) : Valid n (truncation k) := by
  refine ⟨by simpa [truncation] using hkn,?_,?_⟩
  · intro h
    unfold truncation at h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    have h1 := congrFun hi i
    simp [unitCol] at h1
  · apply eq_univ_of_forall
    intro x
    let c : Fin k → Cube k := fun i => if x i = 0 then 0 else unitCol i
    have h : ∀ s : Finset (Fin k), ∑ i ∈ s, c i ∈ reach (truncation k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [sum_empty]; exact reach_zero _
      | @insert i s hi ih =>
        rw [sum_insert hi]
        apply closed (cube_binary k) _ _ ih
        unfold c
        split
        · exact reach_zero _
        · apply mem_reach
          unfold truncation
          exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have he : ∑ i, c i = x := by
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (x j) with hj|hj <;>
          simp [c,unitCol,hj]
      · intro i _ hij
        unfold c
        split <;> simp [unitCol,hij]
      · simp
    rw [← he]
    exact h univ

/-- For distinct interior noise parameters, a best rank-k binary linear
sketch on n bits exists exactly when coordinate truncation is best. -/
theorem finite_interior {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hne : a ≠ b)
    {k n : ℕ} (hkn : k ≤ n) :
    (∃ l : List (Cube k), Best a b n l) ↔ Best a b n (truncation k) :=
  interior_existence (cube_binary k) ha ha' hb hb' hne
    (k := k) (by simp [Cube,ZMod.card])
    (truncation_valid hkn) (by simp [truncation])

#print axioms finite_interior

/-! ## Exactly n columns, including unused inputs -/

def trim (l : List V) : List V := l.filter (· ≠ 0)

def padded (n : ℕ) (l : List V) := l ++ List.replicate (n-l.length) 0

omit [Fintype V] in
lemma trim_padded {l : List V} (hn : 0 ∉ l) (n : ℕ) : trim (padded n l) = l := by
  simp [trim,padded,List.filter_append]
  intro a ha ha0
  exact hn (ha0 ▸ ha)

include two in
omit [Fintype V] in
lemma trim_reach (l : List V) : reach (trim l) = reach l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    unfold trim at *
    by_cases hv : v = 0
    · subst v
      rw [List.filter_cons_of_neg (by simp),same_reach two 0 l (reach_zero l),ih]
    · rw [List.filter_cons_of_pos (by simp [hv]),reach,reach,ih]

omit [Fintype V] in
lemma trim_E (l : List V) (p : ℝ) (f : V → ℝ) : E p (trim l) f = E p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    unfold trim at *
    by_cases hv : v = 0
    · subst v
      rw [List.filter_cons_of_neg (by simp),ih,E]
      simp only [add_zero]
      ring
    · rw [List.filter_cons_of_pos (by simp [hv]),E,E,ih,ih]

/-- Best among all lists of exactly n columns spanning the output space. -/
def BestFull (a b : ℝ) (n : ℕ) (l : List V) : Prop :=
  l.length = n ∧ reach l = univ ∧
    ∀ m : List V, m.length = n → reach m = univ → Dominates a b l m

lemma trim_dom (a b : ℝ) (l m : List V) :
    Dominates a b (trim l) (trim m) ↔ Dominates a b l m := by
  simp only [Dominates,mass,trim_E]

include two in
lemma best_trim {a b : ℝ} {n : ℕ} {l : List V} (hl : l.length = n) :
    BestFull a b n l ↔ Best a b n (trim l) := by
  have hvalid : ∀ m : List V, m.length = n → reach m = univ → Valid n (trim m) := by
    intro m hm hr
    exact ⟨(List.length_filter_le _ _).trans hm.le,by simp [trim],(trim_reach two m).trans hr⟩
  constructor
  · rintro ⟨_,hR,h⟩
    refine ⟨hvalid l hl hR,fun m hm => ?_⟩
    have he : (padded n m).length = n := by
      simp [padded,Nat.add_sub_of_le hm.1]
    have hr : reach (padded n m) = univ := by
      rw [← trim_reach two,trim_padded hm.2.1,hm.2.2]
    have hd := (trim_dom a b l _).mpr (h _ he hr)
    rwa [trim_padded hm.2.1] at hd
  · rintro ⟨hv,h⟩
    refine ⟨hl,(trim_reach two l).symm.trans hv.2.2,fun m hm hr => ?_⟩
    exact (trim_dom a b l m).mp (h _ (hvalid m hm hr))

/-- A best full-rank k by n binary linear sketch exists if and only if
the first k coordinates dominate every full-rank sketch. -/
theorem finite_interior_full {a b : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hne : a ≠ b)
    {k n : ℕ} (hkn : k ≤ n) :
    (∃ l : List (Cube k), BestFull a b n l) ↔ BestFull a b n (padded n (truncation k)) := by
  refine ⟨?_, fun h => ⟨_,h⟩⟩
  rintro ⟨l,hl⟩
  have h := (finite_interior ha ha' hb hb' hne hkn).mp
    ⟨trim l,(best_trim (cube_binary k) hl.1).mp hl⟩
  have he : (padded n (truncation k)).length = n := by
    simp [padded,truncation,Nat.add_sub_of_le hkn]
  rw [best_trim (cube_binary k) he,trim_padded h.1.2.1]
  exact h

#print axioms finite_interior_full

end
end SketchExistence
