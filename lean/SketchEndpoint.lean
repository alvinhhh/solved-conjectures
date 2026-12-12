import SketchExistence
import Mathlib.Data.Finset.Max

/-!
# Greatest binary sketches on the closed parameter square

We work with the common sketch of the noise in Cung, Girish and Telatar,
arXiv:2611.03979v1, §§1.3 and 3. The deterministic case of Theorem 3 in
binary-linear-sketches/PROOF.md extends to either endpoint by tracking the
actual deterministic output of each matrix. We search *all* full length lists,
including zero columns, and treat unit collision probability separately.
-/

namespace SketchExistence
noncomputable section
open Finset

variable {V : Type*} [AddCommGroup V]

/-- At noise zero no column is selected. At noise one every column is selected. -/
def endpointOutput (d : ℝ) (l : List V) : V := if d = 0 then 0 else l.sum

lemma E_endpoint {d : ℝ} (hd : d = 0 ∨ d = 1) (l : List V) (f : V → ℝ) :
    E d l f = f (endpointOutput d l) := by
  rcases hd with rfl | rfl
  · induction l generalizing f with
    | nil => simp [E, endpointOutput]
    | cons v l ih => simp [E, ih, endpointOutput]
  · induction l generalizing f with
    | nil => simp [E, endpointOutput]
    | cons v l ih => simp [E, ih, endpointOutput, add_comm]

lemma E_constant (p : ℝ) (l : List V) (c : ℝ) : E p l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [E, ih]; ring

variable [DecidableEq V] [Fintype V]

lemma mass_total (p : ℝ) (l : List V) : ∑ x, mass p l x = 1 := by
  simpa using (expand p l (fun _ => 1)).symm.trans (E_constant p l 1)

/-- Expectation of a kernel column taking one value at s and another elsewhere. -/
lemma E_two_rows (p : ℝ) (l : List V) (s : V) (a b : ℝ) :
    E p l (fun x => if x = s then a else b) =
      mass p l s * a + (1 - mass p l s) * b := by
  have h : (fun x => if x = s then a else b) =
      fun x => (if x = s then a - b else 0) + b := by
    funext x
    split <;> simp
  rw [h, E_add, E_constant, expand]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Mass under b of the output forced by d. -/
def collision (d b : ℝ) (l : List V) := mass b l (endpointOutput d l)

/-- Subtract the part of the target law already supplied by the forced row.
When its weight is one the residual is identically zero, and an arbitrary
probability row (here the point mass at t) works on every other input. -/
lemma residual_row {b c : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (m : List V) (t : V)
    (hc : c ≤ mass b m t) :
    ∃ R : V → ℝ, (∀ y, 0 ≤ R y) ∧ (∑ y, R y = 1) ∧
      ∀ y, mass b m y = c * atom y t + (1-c) * R y := by
  let r : V → ℝ := fun y => mass b m y - c * atom y t
  have hr : ∀ y, 0 ≤ r y := by
    intro y
    by_cases h : t = y
    · subst y
      simpa [r, atom] using sub_nonneg.mpr hc
    · simpa [r, atom, h] using mnn hb hb' m y
  have ht : ∑ y, atom y t = 1 := by simp [atom]
  have hs : ∑ y, r y = 1-c := by
    unfold r
    rw [sum_sub_distrib, mass_total, ← mul_sum, ht, mul_one]
  have hn : 0 ≤ 1-c := hs ▸ sum_nonneg (fun y _ => hr y)
  rcases hn.eq_or_lt with hz | hp
  · have he := (sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ univ) => hr y)).mp
      (hs.trans hz.symm)
    refine ⟨fun y => atom y t, ?_, ht, fun y => ?_⟩
    · intro y
      simp only [atom]
      split <;> simp
    rw [← hz, zero_mul, add_zero]
    exact sub_eq_zero.mp (he y (mem_univ y))
  · refine ⟨fun y => r y / (1-c), fun y => div_nonneg (hr y) hp.le, ?_, fun y => ?_⟩
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, mul_inv_cancel₀ hp.ne']
    rw [mul_div_cancel₀ _ hp.ne']
    unfold r
    ring

/-- A single channel works for both hypotheses exactly when the forced
source output has no more mass under b than the forced target output. -/
theorem endpoint_dominates_iff {d b : ℝ} (hd : d = 0 ∨ d = 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (l m : List V) :
    Dominates d b l m ↔ collision d b l ≤ collision d b m := by
  let s := endpointOutput d l
  let t := endpointOutput d m
  change Dominates d b l m ↔ mass b l s ≤ mass b m t
  constructor
  · rintro ⟨K, hK, _, h⟩
    have hst : K s t = 1 := by
      have h₀ := h d (.inl rfl) t
      rw [mass, E_endpoint hd, E_endpoint hd] at h₀
      simpa [atom, s, t] using h₀.symm
    rw [h b (.inr rfl) t, expand]
    calc
      mass b l s = mass b l s * K s t := by rw [hst, mul_one]
      _ ≤ _ := single_le_sum (f := fun x => mass b l x * K x t)
        (fun x _ => mul_nonneg (mnn hb hb' l x) (hK x t)) (mem_univ s)
  · intro hc
    obtain ⟨R, hR, hsum, hmix⟩ := residual_row hb hb' m t hc
    refine ⟨fun x y => if x = s then atom y t else R y, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      split
      · unfold atom
        split <;> simp
      exact hR y
    · intro x
      by_cases hx : x = s
      · simp [hx, atom]
      · simpa [hx] using hsum
    · intro p hp y
      rcases hp with rfl | rfl
      · simp [mass, E_endpoint hd, s, t]
      · rw [E_two_rows]
        exact hmix y

lemma bestFull_swap (a b : ℝ) (n : ℕ) (l : List V) :
    BestFull a b n l ↔ BestFull b a n l := by
  simp only [BestFull, Dominates, or_comm]

/-- Enumeration by all functions from the input positions to output columns. -/
def fullLists (k n : ℕ) : Finset (List (Cube k)) :=
  (univ.image (List.ofFn : (Fin n → Cube k) → List (Cube k))).filter
    (fun l => reach l = univ)

variable {k n : ℕ}

lemma mem_fullLists (l : List (Cube k)) :
    l ∈ fullLists k n ↔ l.length = n ∧ reach l = univ := by
  rw [fullLists, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hr⟩
    exact ⟨List.length_ofFn, hr⟩
  · rintro ⟨rfl, hr⟩
    exact ⟨⟨l.get, mem_univ _, List.ofFn_get l⟩, hr⟩

lemma padded_truncation_mem (hkn : k ≤ n) :
    padded n (truncation k) ∈ fullLists k n := by
  have ht := truncation_valid hkn
  rw [mem_fullLists]
  refine ⟨by simp [padded, truncation, Nat.add_sub_of_le hkn], ?_⟩
  rw [← trim_reach (cube_binary k), trim_padded ht.2.1, ht.2.2]

/-- No constraint on the number of nonzero columns is needed for attainment. -/
theorem collision_attained (d b : ℝ) (hkn : k ≤ n) :
    ∃ l ∈ fullLists k n, ∀ m ∈ fullLists k n, collision d b l ≤ collision d b m :=
  (fullLists k n).exists_min_image (collision d b) ⟨_, padded_truncation_mem hkn⟩

/-- Choose any tied minimum in the finite enumeration. -/
def endpointMinimizer (d b : ℝ) (hkn : k ≤ n) : List (Cube k) :=
  (collision_attained d b hkn).choose

/-- This also characterizes all ties. -/
theorem endpoint_best_iff {d b : ℝ} (hd : d = 0 ∨ d = 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (l : List (Cube k)) :
    BestFull d b n l ↔ l ∈ fullLists k n ∧
      ∀ m ∈ fullLists k n, collision d b l ≤ collision d b m := by
  simp only [BestFull, endpoint_dominates_iff hd hb hb', mem_fullLists, and_imp, and_assoc]

/-- In both hypothesis orders, the selected matrix has exactly n columns,
spans the cube, minimizes collision over all such lists and is greatest. -/
theorem endpoint_minimizer {d b : ℝ} (hd : d = 0 ∨ d = 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hkn : k ≤ n) :
    let l := endpointMinimizer d b hkn
    l.length = n ∧ reach l = univ ∧
    (∀ m : List (Cube k), m.length = n → reach m = univ →
      mass b l (endpointOutput d l) ≤ mass b m (endpointOutput d m)) ∧
    BestFull d b n l ∧ BestFull b d n l := by
  let l := endpointMinimizer d b hkn
  have h := (collision_attained d b hkn).choose_spec
  have hg : BestFull d b n l := (endpoint_best_iff hd hb hb' l).mpr h
  exact ⟨hg.1, hg.2.1, fun m hm hr => h.2 m ((mem_fullLists _).mpr ⟨hm,hr⟩),
    hg, (bestFull_swap d b n l).mp hg⟩

/-- Greatest-element criterion for every finite size, including k = 0.
Only the two interval conditions, distinctness and k ≤ n are required. -/
theorem finite_existence_full {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hne : p ≠ q) (hkn : k ≤ n) :
    (∃ l : List (Cube k), BestFull p q n l) ↔
      BestFull p q n (padded n (truncation k)) ∨ p = 0 ∨ p = 1 ∨ q = 0 ∨ q = 1 := by
  by_cases hd : p = 0 ∨ p = 1
  · have h := (endpoint_minimizer hd hq hq' hkn).2.2.2.1
    exact iff_of_true ⟨_, h⟩ (.inr (hd.imp_right Or.inl))
  by_cases he : q = 0 ∨ q = 1
  · have h := (endpoint_minimizer he hp hp' hkn).2.2.2.2
    exact iff_of_true ⟨_, h⟩ (.inr (.inr (.inr he)))
  rw [not_or] at hd he
  simpa only [hd.1, hd.2, he.1, he.2, or_false] using
    finite_interior_full (hp.lt_of_ne (Ne.symm hd.1)) (hp'.lt_of_ne hd.2)
      (hq.lt_of_ne (Ne.symm he.1)) (hq'.lt_of_ne he.2) hne hkn


/-! ## Uniform law

Use a column basis and simulate the remaining columns with the nonuniform
parameter. This preserves the uniform law on the output cube.
-/

section Uniform
variable (two : Binary V)

include two in
omit [Fintype V] in
lemma split_basis (l : List V) :
    ∃ t r : List V, l.Perm (t ++ r) ∧ reach t = reach l ∧
      (reach t).card = 2^t.length := by
  induction l with
  | nil => exact ⟨[], [], .nil, rfl, by simp [reach]⟩
  | cons v l ih =>
    obtain ⟨t, r, hperm, hr, ht⟩ := ih
    by_cases hv : v ∈ reach l
    · exact ⟨t, v :: r, (hperm.cons v).trans List.perm_middle.symm,
        hr.trans (same_reach two v l hv).symm, ht⟩
    refine ⟨v :: t, r, hperm.cons v, by rw [reach, reach, hr], ?_⟩
    rw [split_card two v t (by rwa [hr]), ht, List.length_cons, pow_succ]

omit [DecidableEq V] [Fintype V] in
lemma E_permute (p : ℝ) {l m : List V} (h : l.Perm m) (f : V → ℝ) :
    E p l f = E p m f := by
  induction h generalizing f with
  | nil => rfl
  | cons v _ ih => rw [E, E, ih, ih]
  | swap v w l =>
    simp only [E, add_right_comm _ v w]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

omit [DecidableEq V] [Fintype V] in
lemma E_append_cols (p : ℝ) (t r : List V) (f : V → ℝ) :
    E p (t ++ r) f = E p t (fun x => E p r (fun z => f (z+x))) := by
  induction t generalizing f with
  | nil => simp [E]
  | cons v t ih =>
    rw [List.cons_append, E, E, ih, ih]
    simp only [add_assoc]

include two in
omit [Fintype V] in
lemma fair_basis_mass {t : List V} (ht : (reach t).card = 2^t.length)
    {s : V} (hs : s ∈ reach t) : mass (1/2) t s = (1/2:ℝ)^t.length := by
  induction t generalizing s with
  | nil =>
    simp only [reach, mem_singleton] at hs
    simp [hs, mass, E, atom]
  | cons v t ih =>
    obtain ⟨hv, hr⟩ := basis_tail two ht
    obtain ⟨u, hu, z, _, h⟩ := peel two hv hs
    rw [h (1/2) (by linarith) (by linarith), ih hr hu, List.length_cons, pow_succ']
    have he : (1:ℝ) - 1/2 = 1/2 := by ring
    rw [he, ite_self]

include two in
lemma translated_total (p : ℝ) (r : List V) (x : V) :
    ∑ y, mass p r (y+x) = 1 := by
  refine Eq.trans ?_ (mass_total p r)
  exact sum_bij (fun y _ => y+x) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun y _ => ⟨y+x, mem_univ _, cancel two y x⟩) (fun _ _ => rfl)

include two in
lemma fair_add_noise {t : List V} (ht : (reach t).card = 2^t.length)
    (hr : reach t = univ) (b : ℝ) (r : List V) (y : V) :
    E (1/2) t (fun x => mass b r (y+x)) = (1/2:ℝ)^t.length := by
  have hu : ∀ x : V, mass (1/2) t x = (1/2:ℝ)^t.length :=
    fun x => fair_basis_mass two ht (by rw [hr]; exact mem_univ x)
  rw [expand]
  simp only [hu, add_comm y, ← mul_sum, translated_total two, mul_one]

include two in
omit [Fintype V] in
lemma mass_append_cols (p : ℝ) (t r : List V) (y : V) :
    mass p (t ++ r) y = E p t (fun x => mass p r (y+x)) := by
  unfold mass
  rw [E_append_cols]
  simp only [atom, swap_eq two _ _ y]
  rfl

end Uniform

/-- Truncation is greatest when either law is uniform. This also allows
the other parameter to be deterministic. -/
theorem uniform_best_full {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hkn : k ≤ n) :
    BestFull (1/2) b n (padded n (truncation k)) ∧
    BestFull b (1/2) n (padded n (truncation k)) := by
  suffices h : BestFull (1/2) b n (padded n (truncation k)) from
    ⟨h, (bestFull_swap _ _ _ _).mp h⟩
  have two := cube_binary k
  have ht := truncation_valid hkn
  have hc : Fintype.card (Cube k) = 2^k := by simp [Cube, ZMod.card]
  have hp := (mem_fullLists _).mp (padded_truncation_mem hkn)
  refine ⟨hp.1, hp.2, fun m _ hm => ?_⟩
  obtain ⟨t, r, perm, hr, ht'⟩ := split_basis two m
  rw [hm] at hr
  have hlen : t.length = k := by
    apply (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
    dsimp only
    rw [← ht', hr, card_univ, hc]
  obtain ⟨g, hg⟩ := recode two (t := truncation k) (l := t)
    (by rw [ht.2.2, card_univ, hc]; simp [truncation]) (by simp [truncation, hlen])
  refine ⟨fun x y => mass b r (y + g x), fun x y => mnn hb hb' _ _,
    fun x => translated_total two b r (g x), fun p h y => ?_⟩
  have hpm : mass p m y = mass p (t ++ r) y := E_permute p perm (atom y)
  rw [hpm, mass_append_cols two, ← trim_E (padded n (truncation k)), trim_padded ht.2.1]
  have he := hg p (fun x => mass b r (y+x))
  refine Eq.trans ?_ he
  rcases h with rfl | rfl
  · rw [fair_add_noise two ht' hr, fair_add_noise two ht' hr]
  · rfl

/-! ## When the endpoint minimizer can be truncation -/

/-- With no outputs the experiment is constant. -/
theorem zero_rank_best_full (p q : ℝ) (n : ℕ) :
    BestFull p q n (padded n (truncation 0)) := by
  have ht := (mem_fullLists _).mp (padded_truncation_mem (Nat.zero_le n))
  refine ⟨ht.1, ht.2, fun m _ _ => ⟨fun _ y => atom y (0 : Cube 0), ?_, ?_, ?_⟩⟩
  · intro x y
    simp only [atom]
    split <;> simp
  · intro x
    simp only [atom, sum_ite_eq, mem_univ, ite_true]
  · intro a _ y
    rw [E_constant, mass]
    refine (E_congr a m (f := atom y) (g := fun _ => atom y 0) ?_).trans (E_constant a m (atom y 0))
    intro x _
    have hx : x = 0 := funext fun i => Fin.elim0 i
    rw [hx]

/-- In the absence of compression, recoding alone suffices. -/
theorem full_rank_best_full (p q : ℝ) (k : ℕ) :
    BestFull p q k (padded k (truncation k)) := by
  have ht := (mem_fullLists _).mp (padded_truncation_mem (le_refl k))
  refine ⟨ht.1, ht.2, fun m hm _ => ?_⟩
  obtain ⟨g,hg⟩ := recode (cube_binary k) (t := padded k (truncation k)) (l := m)
    (by rw [ht.2, card_univ, ht.1]; simp [Cube, ZMod.card]) (hm.trans ht.1.symm)
  refine ⟨fun x y => atom y (g x), ?_, fun x => by simp [atom], fun a _ y => hg a (atom y)⟩
  intro x y
  simp only [atom]
  split <;> simp

section Bounds
variable (two : Binary V)
include two
omit [Fintype V] in
lemma heavy_bit_floor {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    {l : List V} (hk : (reach l).card = 2^k) {s : V} (hs : s ∈ reach l) :
    (1-b)^k ≤ mass b l s := by
  have h₀ : 0 ≤ b := by linarith
  have h₁ := sub_nonneg.mpr hb'
  induction l generalizing k s with
  | nil =>
    simp only [reach, mem_singleton] at hs
    have hh : (1-b)^k ≤ 1 := pow_le_one₀ h₁ (by linarith)
    simpa [mass, E, atom, hs] using hh
  | cons v l ih =>
    rw [mass_cons two]
    by_cases hv : v ∈ reach l
    · rw [same_reach two v l hv] at hk hs
      have h := mul_le_mul_of_nonneg_left (ih hk hs) h₁
      have h' := mul_le_mul_of_nonneg_left (ih hk (closed two l hs hv)) h₀
      linarith only [h,h']
    obtain ⟨j, rfl, hj⟩ := rank_split two hk hv
    rw [pow_succ']
    rcases (mem_cons two v l s).mp hs with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ih hj h) h₁)
        (mul_nonneg h₀ (mnn h₀ hb' _ _))
    · exact le_add_of_nonneg_of_le (mul_nonneg h₁ (mnn h₀ hb' _ _))
        (mul_le_mul (by linarith : 1-b ≤ b) (ih hj h) (pow_nonneg h₁ _) h₀)

omit [Fintype V] in
lemma basis_zero_mass (b : ℝ) {t : List V} (ht : (reach t).card = 2^t.length) :
    mass b t 0 = (1-b)^t.length := by
  induction t with
  | nil => simp [mass, E, atom]
  | cons v t ih =>
    obtain ⟨hv,hr⟩ := basis_tail two ht
    have hz : mass b t v = 0 := by
      refine (E_congr b t (f := atom v) (g := fun _ => 0) ?_).trans (E_constant b t 0)
      intro x hx
      simp [atom, show x ≠ v from fun h => hv (h ▸ hx)]
    rw [mass_cons two, zero_add, hz, ih hr, mul_zero, add_zero, List.length_cons, pow_succ']

omit [Fintype V] in
lemma collision_one (b : ℝ) (l : List V) : collision 1 b l = mass (1-b) l 0 := by
  unfold collision mass
  rw [flip two]
  simp only [endpointOutput, one_ne_zero, ↓reduceIte, atom, swap_eq two _ _ 0, zero_add]
  rfl

end Bounds

omit [Fintype V] in
lemma collision_zero (b : ℝ) (l : List V) : collision 0 b l = mass b l 0 := by
  simp [collision, endpointOutput]

lemma truncation_zero_mass (b : ℝ) (hkn : k ≤ n) :
    mass b (padded n (truncation k)) 0 = (1-b)^k := by
  have ht := truncation_valid hkn
  have hr : (reach (truncation k)).card = 2^(truncation k).length := by
    rw [ht.2.2, card_univ]
    simp [Cube, ZMod.card, truncation]
  unfold mass
  rw [← trim_E, trim_padded ht.2.1]
  simpa [truncation, mass] using basis_zero_mass (cube_binary k) b hr

/-- Reusing a single basis column strictly reduces the probability of zero
for a light Bernoulli bit. -/
lemma repeat_improves {b : ℝ} (hb : 0 < b) (hb' : b < 1/2)
    (hk : 0 < k) (hkn : k < n) :
    ∃ m ∈ fullLists k n, mass b m 0 < mass b (padded n (truncation k)) 0 := by
  have two := cube_binary k
  have ht := truncation_valid hkn.le
  have he : (truncation k).length = k := by simp [truncation]
  have hr : (reach (truncation k)).card = 2^(truncation k).length := by
    rw [ht.2.2, card_univ, he]
    simp [Cube, ZMod.card]
  have H : ∀ t : List (Cube k), t.length = k → 0 ∉ t → reach t = univ →
      (reach t).card = 2^t.length →
      ∃ m ∈ fullLists k n, mass b m 0 < mass b (padded n t) 0 := by
    intro l hlen hn hall hc
    cases l with
    | nil =>
      simp at hlen
      omega
    | cons v t =>
      obtain ⟨hv, _⟩ := basis_tail two hc
      have hb1 : b < 1 := by linarith
      have hz := vanish two hb hb1 hv
      have hpos := (positive two hb hb1 t 0).mpr (reach_zero t)
      have hlt : mass b (v :: t) v < mass b (v :: t) 0 := by
        rw [mass_cons two, mass_cons two, zero_add, two, hz]
        linarith only [mul_lt_mul_of_pos_right (show b < 1-b by linarith) hpos]
      have hn' : 0 ∉ v :: v :: t := by
        simp only [List.mem_cons, not_or] at hn ⊢
        exact ⟨hn.1, hn⟩
      refine ⟨padded n (v :: v :: t), (mem_fullLists _).mpr ⟨?_, ?_⟩, ?_⟩
      · have hl : (v :: v :: t).length ≤ n := by rw [List.length_cons, hlen]; omega
        unfold padded
        rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hl]
      · rw [← trim_reach two, trim_padded hn', same_reach two _ _ (mem_reach List.mem_cons_self),
          hall]
      · unfold mass
        rw [← trim_E, trim_padded hn', ← trim_E (padded n (v :: t)), trim_padded hn]
        change mass b (v :: v :: t) 0 < mass b (v :: t) 0
        rw [mass_cons two, zero_add]
        linarith only [mul_lt_mul_of_pos_left hlt hb]
  exact H _ he ht.2.1 ht.2.2 hr

/-- Exact truncation criterion along the edge d = 0. -/
theorem zero_best_full_iff {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hkn : k ≤ n) :
    BestFull 0 b n (padded n (truncation k)) ↔
      k = 0 ∨ k = n ∨ b = 0 ∨ 1/2 ≤ b := by
  have hd : (0:ℝ) = 0 ∨ (0:ℝ) = 1 := .inl rfl
  constructor
  · intro h
    by_contra! hneg
    obtain ⟨m, hm, hlt⟩ := repeat_improves (hb.lt_of_ne (Ne.symm hneg.2.2.1))
      hneg.2.2.2 (Nat.pos_of_ne_zero hneg.1) (hkn.lt_of_ne hneg.2.1)
    have hmin := ((endpoint_best_iff hd hb hb' _).mp h).2 m hm
    simp only [collision_zero] at hmin
    exact hlt.not_ge hmin
  · rintro (rfl | rfl | rfl | h)
    · exact zero_rank_best_full _ _ _
    · exact full_rank_best_full _ _ _
    · rw [endpoint_best_iff hd hb hb']
      refine ⟨padded_truncation_mem hkn, fun m _ => ?_⟩
      simp [collision_zero, mass, E_endpoint hd, endpointOutput, atom]
    · rw [endpoint_best_iff hd hb hb']
      refine ⟨padded_truncation_mem hkn, fun m hm => ?_⟩
      rw [collision_zero, collision_zero, truncation_zero_mass b hkn]
      exact heavy_bit_floor (cube_binary k) h hb'
        (by rw [((mem_fullLists m).mp hm).2, card_univ]; simp [Cube, ZMod.card])
        (reach_zero m)

/-- The edge d = 1 follows by complementing all input bits. -/
theorem one_best_full_iff {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hkn : k ≤ n) :
    BestFull 1 b n (padded n (truncation k)) ↔
      k = 0 ∨ k = n ∨ b = 1 ∨ b ≤ 1/2 := by
  have h₀ : (0:ℝ) = 0 ∨ (0:ℝ) = 1 := .inl rfl
  have h₁ : (1:ℝ) = 0 ∨ (1:ℝ) = 1 := .inr rfl
  have hb₀ := sub_nonneg.mpr hb'
  have hb₁ : 1-b ≤ 1 := by linarith
  have he : BestFull 1 b n (padded n (truncation k)) ↔
      BestFull 0 (1-b) n (padded n (truncation k)) := by
    simp only [endpoint_best_iff h₁ hb hb', endpoint_best_iff h₀ hb₀ hb₁,
      collision_one (cube_binary k), collision_zero]
  rw [he, zero_best_full_iff hb₀ hb₁ hkn, sub_eq_zero, show (1 = b ↔ b = 1) from eq_comm,
    show (1/2 ≤ 1-b ↔ b ≤ 1/2) by constructor <;> intro h <;> linarith]

theorem both_endpoints_best_full (hkn : k ≤ n) :
    BestFull 0 1 n (padded n (truncation k)) ∧ BestFull 1 0 n (padded n (truncation k)) := by
  have h := (zero_best_full_iff zero_le_one le_rfl hkn).mpr
    (.inr (.inr (.inr (by linarith))))
  exact ⟨h, (bestFull_swap _ _ _ _).mp h⟩

#print axioms endpoint_dominates_iff
#print axioms collision_attained
#print axioms endpoint_best_iff
#print axioms endpoint_minimizer
#print axioms finite_existence_full
#print axioms uniform_best_full
#print axioms zero_rank_best_full
#print axioms full_rank_best_full
#print axioms zero_best_full_iff
#print axioms one_best_full_iff
#print axioms both_endpoints_best_full

end
end SketchExistence
