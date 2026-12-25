import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A party-list price game with no pure Nash equilibrium

Amounts are hundredths of the monetary unit. The two projects sharing
78 voters are named in order of consideration at the proposed equilibrium.
A deviation may reverse them. The two other projects have 9 and 55 voters.
-/

namespace PartyPrices
open scoped Classical

structure Priority where
  x : ℕ
  y : ℕ
  i : ℕ
  e : ℕ

def Priority.swap (t : Priority) : Priority := ⟨t.y, t.x, t.i, t.e⟩

structure Result where
  x : Prop
  y : Prop
  i : Prop
  e : Prop

def Result.swap (w : Result) : Result := ⟨w.y, w.x, w.i, w.e⟩

noncomputable def paid (s : Prop) (c : ℝ) : ℝ := if s then c else 0

def before (u v : ℝ) (r s : ℕ) : Prop := u < v ∨ (u = v ∧ r < s)

def PriorI (t : Priority) (p q : ℝ) : Prop := before (p / 9) (q / 55) t.i t.e

def First (t : Priority) (a b : ℝ) : Prop := a < b ∨ (a = b ∧ t.x < t.y)

/-- The four timed events in chronological order within the first party.
A rejected first purchase also precludes the dearer second purchase.
The second event may therefore always be placed at the cumulative time. -/
structure Run (t : Priority) (a b p q : ℝ) (w : Result) : Prop where
  cap : paid w.x a + paid w.y b + paid w.i p + paid w.e q ≤ 10000
  x : w.x ↔ a + paid (w.i ∧ before (p / 9) (a / 78) t.i t.x) p +
    paid (w.e ∧ before (q / 55) (a / 78) t.e t.x) q ≤ 10000
  y : w.y ↔ b + paid w.x a + paid (w.i ∧ before (p / 9) ((a+b) / 78) t.i t.y) p +
    paid (w.e ∧ before (q / 55) ((a+b) / 78) t.e t.y) q ≤ 10000
  i : w.i ↔ p + paid (w.x ∧ before (a / 78) (p / 9) t.x t.i) a +
    paid (w.y ∧ before ((a+b) / 78) (p / 9) t.y t.i) b +
    paid (w.e ∧ ¬PriorI t p q) q ≤ 10000
  e : w.e ↔ q + paid (w.x ∧ before (a / 78) (q / 55) t.x t.e) a +
    paid (w.y ∧ before ((a+b) / 78) (q / 55) t.y t.e) b +
    paid (w.i ∧ PriorI t p q) p ≤ 10000

def Outcome (t : Priority) (a b p q : ℝ) (w : Result) : Prop :=
  if First t a b then Run t a b p q w else Run t.swap b a p q w.swap

/-- Label the two equal-cost projects by their initial priority in the
event list. All four deviations range over the entire nonnegative half-line,
and the priority of a project stays attached to its identity. -/
structure Equilibrium (t : Priority) (a b p q : ℝ) (w : Result) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  init : First t a b
  run : Run t a b p q w
  x : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t z b p q u ∧ paid u.x (z-4000) ≤ paid w.x (a-4000)
  y : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a z p q u ∧ paid u.y (z-4000) ≤ paid w.y (b-4000)
  i : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a b z q u ∧ paid u.i (z-895) ≤ paid w.i (p-895)
  e : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a b p z u ∧ paid u.e (z-5500) ≤ paid w.e (q-5500)

variable {s d : Prop} {a b p q z : ℝ} {w : Result} {t : Priority}

private theorem off (h : ¬s) (x : ℝ) : paid s x = 0 := ite_eq_right h
private theorem onP (h : s) (x : ℝ) : paid s x = x := ite_eq_left h

private theorem upper (h : 0 ≤ a) (c : Prop) : paid c a ≤ a := by
  unfold paid
  split <;> simp_all

private theorem lower (h : 0 ≤ a) (c : Prop) : 0 ≤ paid c a := by
  unfold paid
  split <;> simp_all

private theorem bound {r k : ℕ} {u v : ℝ} (h : before u v r k) : u ≤ v :=
  h.elim le_of_lt (fun e => e.1.le)

private theorem noPay (x : ℝ) (h : ¬d) : paid (s ∧ d) x = 0 :=
  off (fun a => h a.2) x

private theorem clock {c x : ℝ} {r k : ℕ} (hc : 0 < c) (hx : 0 ≤ x) :
    paid (s ∧ before (a / c) x r k) a ≤ c*x := by
  by_cases hh : s ∧ before (a / c) x r k
  · rw [onP hh, mul_comm]
    exact (div_le_iff₀ hc).mp (bound hh.2)
  · rw [off hh]
    exact mul_nonneg hc.le hx

private theorem ir {v : ℝ} (h : paid d (v-v) ≤ paid s (z-v)) (hs : s) : v ≤ z := by
  rw [onP hs, sub_self] at h
  have hz : paid d 0 = 0 := by simp [paid]
  linarith

private theorem sorted (h : First t a b) : a ≤ b := h.elim le_of_lt (fun e => e.1.le)

/-- Even a losing large-party bid must be above this floor. -/
theorem large_floor (h : Equilibrium t a b p q w) : 3870 < q := by
  by_cases he : w.e
  · obtain ⟨_, _, hu⟩ := h.e 5500 (by norm_num)
    linarith [ir hu he]
  have hr := lt_of_not_ge (mt h.run.e.mpr he)
  have hx := upper h.a0 (w.x ∧ before (a/78) (q/55) t.x t.e)
  have hi : paid (w.i ∧ PriorI t p q) p ≤ 9*(q/55) :=
    clock (by norm_num) (div_nonneg h.q0 (by norm_num))
  have hy : paid (w.y ∧ before ((a+b)/78) (q/55) t.y t.e) b +
      paid (w.x ∧ before (a/78) (q/55) t.x t.e) a ≤ 78*(q/55) := by
    by_cases H : before ((a+b)/78) (q/55) t.y t.e
    · linarith [bound H, upper h.b0 (w.y ∧ before ((a+b)/78) (q/55) t.y t.e)]
    · rw [noPay b H, zero_add]
      exact clock (by norm_num) (div_nonneg h.q0 (by norm_num))
  linarith

theorem first_funded (h : Run t a b p q w) (ha : 0 ≤ a) (hu : a ≤ 5000)
    (hq : 3870 < q) : w.x := by
  apply h.x.mpr
  have hx : ¬before (q/55) (a/78) t.e t.x := fun e => by linarith [bound e]
  rw [noPay q hx]
  have hi : paid (w.i ∧ before (p/9) (a/78) t.i t.x) p ≤ 9*(a/78) :=
    clock (by norm_num) (div_nonneg ha (by norm_num))
  linarith

private theorem startX (h : Equilibrium t a b p q w) (hz : 0 ≤ z) (hu : z ≤ 5000)
    (hb : z < b) : z - 4000 ≤ paid w.x (a-4000) := by
  obtain ⟨u, ho, hr⟩ := h.x z hz
  rw [Outcome, ite_eq_left (show First t z b from Or.inl hb)] at ho
  rwa [onP (first_funded ho hz hu (large_floor h))] at hr

private theorem startY (h : Equilibrium t a b p q w) (hz : 0 ≤ z) (hu : z ≤ 5000)
    (ha : z < a) : z - 4000 ≤ paid w.y (b-4000) := by
  obtain ⟨u, ho, hr⟩ := h.y z hz
  have hn : ¬ First t a z := fun s => (not_le_of_gt ha) (sorted s)
  rw [Outcome, ite_eq_right hn] at ho
  have hw : u.y := first_funded ho hz hu (large_floor h)
  rwa [onP hw] at hr

private theorem both (h : Equilibrium t a b p q w) (ha : 4000 < a) : w.x ∧ w.y := by
  have hm : 4000 < min 5000 a := lt_min (by norm_num) ha
  have h1 := min_le_left (5000 : ℝ) a
  have h2 := min_le_right (5000 : ℝ) a
  let z := (4000 + min 5000 a)/2
  have hz : 4000 < z := by unfold z; linarith
  have hu : z ≤ 5000 := by unfold z; linarith
  have hl : z < a := by unfold z; linarith
  have hx := startX h (by linarith : 0 ≤ z) hu (hl.trans_le (sorted h.init))
  have hy := startY h (by linarith : 0 ≤ z) hu hl
  constructor
  · by_contra he
    rw [off he] at hx
    linarith
  · by_contra he
    rw [off he] at hy
    linarith

private theorem capXY (h : Equilibrium t a b p q w) (ha : 4000 < a) :
    a+b+paid w.i p ≤ 10000 := by
  have hc := h.run.cap
  rw [onP (both h ha).1, onP (both h ha).2] at hc
  linarith [lower h.q0 w.e]

/-- Both members of the two-project party would have to quote the same price. -/
theorem tied_prices (h : Equilibrium t a b p q w) : a = b ∧ 4000 ≤ a ∧ a ≤ 5000 := by
  have hab := sorted h.init
  have hs : a ≤ 5000 := by
    by_contra! ht
    linarith [capXY h (by linarith), lower h.p0 w.i]
  have hw := first_funded h.run h.a0 hs (large_floor h)
  obtain ⟨_, _, hr⟩ := h.x 4000 (by norm_num)
  have hl := ir hr hw
  refine ⟨hab.antisymm ?_, hl, hs⟩
  by_contra! he
  have hlt : a < 5000 := by
    by_contra! hn
    linarith [capXY h (by linarith), lower h.p0 w.i]
  have hm := lt_min hlt he
  have h1 := min_le_left (5000 : ℝ) b
  have h2 := min_le_right (5000 : ℝ) b
  have hx := startX h (z := (a + min 5000 b)/2) (by linarith) (by linarith) (by linarith)
  rw [onP hw] at hx
  linarith

private theorem withoutY (h : Run t a b p q w) (he : ¬w.e) (ha : 0 ≤ a)
    (ht : q/55 < (a+b)/78) :
    10000 < q + a + paid (w.i ∧ PriorI t p q) p := by
  have hm := lt_of_not_ge (mt h.e.mpr he)
  have hn : ¬before ((a+b)/78) (q/55) t.y t.e := fun e => (not_le_of_gt ht) (bound e)
  rw [noPay b hn] at hm
  linarith [upper ha (w.x ∧ before (a/78) (q/55) t.x t.e)]

private theorem noE (h : Run t a b p q w) (hx : w.x) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hu : 10000 < q+a) : ¬w.e := by
  intro he
  have hc := h.cap
  rw [onP hx, onP he] at hc
  linarith [lower hb w.y, lower hp w.i]

private theorem smallWins (h : Run t a b p q w) (ha : 0 ≤ a) (hu : p+a ≤ 10000)
    (hb : p/9 < (a+b)/78) (he : ¬w.e ∨ PriorI t p q) : w.i := by
  apply h.i.mpr
  have hn : ¬before ((a+b)/78) (p/9) t.y t.i := fun e => (not_le_of_gt hb) (bound e)
  have hn' : ¬(w.e ∧ ¬PriorI t p q) := fun e => he.elim (fun n => n e.1) e.2
  rw [noPay b hn, off hn']
  linarith [upper ha (w.x ∧ before (a/78) (p/9) t.x t.i)]

private theorem forceI (h : Equilibrium t a a p q w) : w.i := by
  obtain ⟨_, hl, hu⟩ := tied_prices h
  by_contra he
  obtain ⟨u, ho, hr⟩ := h.i 896 (by norm_num)
  rw [Outcome, ite_eq_left h.init] at ho
  have hx := first_funded ho h.a0 hu (large_floor h)
  have hi : u.i := by
    apply smallWins ho h.a0 (by linarith) (by linarith)
    rcases le_or_gt 5500 q with hq | hq
    · exact Or.inr (Or.inl (by linarith))
    have hq' : ¬w.e := by
      intro H
      obtain ⟨_, _, hg⟩ := h.e 5500 (by norm_num)
      linarith [ir hg H]
    have hs := withoutY h.run hq' h.a0 (by linarith)
    rw [off (show ¬(w.i ∧ PriorI t p q) from fun c => he c.1)] at hs
    exact Or.inl (noE ho hx h.a0 (by norm_num) (by linarith))
  rw [onP hi, off he] at hr
  norm_num at hr

theorem singletons (h : Equilibrium t a a p q w) : w.i ∧ 895 ≤ p ∧ ¬w.e := by
  obtain ⟨_, hl, hu⟩ := tied_prices h
  have hi := forceI h
  obtain ⟨_, _, hg⟩ := h.i 895 (by norm_num)
  have hp := ir hg hi
  refine ⟨hi, hp, ?_⟩
  intro he
  obtain ⟨_, _, hr⟩ := h.e 5500 (by norm_num)
  have hq := ir hr he
  have hc := h.run.cap
  rw [onP (first_funded h.run h.a0 hu (large_floor h)), onP hi, onP he] at hc
  linarith [lower h.a0 w.y]

private theorem threat (h : Equilibrium t a a p q w) (hp : 901 < p) : 4499 < a := by
  obtain ⟨_, hl, _⟩ := tied_prices h
  by_contra! hn
  obtain ⟨u, ho, hr⟩ := h.e 5501 (by norm_num)
  rw [Outcome, ite_eq_left h.init] at ho
  have he : u.e := by
    apply ho.e.mpr
    have hy : ¬before ((a+a)/78) (5501/55) t.y t.e := fun c => by linarith [bound c]
    have hi : ¬PriorI t p 5501 := fun c => by
      have hb : p/9 ≤ 5501/55 := bound c
      linarith
    rw [noPay a hy, noPay p hi]
    linarith [upper h.a0 (u.x ∧ before (a/78) (5501/55) t.x t.e)]
  rw [onP he, off (singletons h).2.2] at hr
  norm_num at hr

private theorem lateE (h : Equilibrium t a a p q w) (hpi : ¬ PriorI t p q)
    (hy : q/55 < (a+a)/78) : 10000 < q+a := by
  have he := withoutY h.run (singletons h).2.2 h.a0 hy
  rw [noPay p hpi] at he
  linarith

/-- In the high-price region the small project can ask for 10.2. -/
theorem outside_box (h : Equilibrium t a a p q w) : p ≤ 901 ∧ a ≤ 4531 := by
  obtain ⟨_, hl, hu⟩ := tied_prices h
  obtain ⟨hi, hp, _⟩ := singletons h
  by_contra hn
  have ha : 4499 < a := by
    by_cases h' : 901 < p
    · exact threat h h'
    · by_contra! hc
      exact hn ⟨by linarith, by linarith⟩
  have hc := capXY h (by linarith)
  rw [onP hi] at hc
  have hq : 10000 < q+a := by
    by_contra! hh
    have hep : PriorI t p q := by
      by_contra h'
      exact (not_lt_of_ge hh) (lateE h h' (by linarith))
    have ht : p/9 ≤ q/55 := bound hep
    exact hn ⟨by linarith, by linarith⟩
  obtain ⟨u, ho, hr⟩ := h.i 1020 (by norm_num)
  rw [Outcome, ite_eq_left h.init] at ho
  have hx := first_funded ho h.a0 hu (large_floor h)
  have he := noE ho hx h.a0 (by norm_num) hq
  have hs := smallWins ho h.a0 (by linarith) (by linarith) (Or.inl he)
  rw [onP hs, onP hi] at hr
  linarith

/-- In the remaining box the second project can add 0.1 to its bid.
Even when E is tied with I, the order between them cannot change. -/
theorem inside_box (h : Equilibrium t a a p q w) (hp : p ≤ 901) (hv : a ≤ 4531) :
    False := by
  obtain ⟨_, hl, hu⟩ := tied_prices h
  obtain ⟨_, hm, he⟩ := singletons h
  have hsum : 10000 < q+a+p := by
    by_contra! hh
    linarith [withoutY h.run he h.a0 (by linarith), upper h.p0 (w.i ∧ PriorI t p q)]
  obtain ⟨u, ho, hr⟩ := h.y (a+10) (by linarith)
  rw [Outcome, ite_eq_left (show First t a (a+10) from Or.inl (by linarith))] at ho
  have hx := first_funded ho h.a0 hu (large_floor h)
  have he' : ¬u.e := by
    by_cases hb : 10000 < q+a
    · exact noE ho hx (by linarith) h.p0 hb
    have hpi : PriorI t p q := by
      by_contra hn
      apply hb
      apply lateE h hn
      by_contra! ht
      exact hn (Or.inl (by linarith))
    have hi := smallWins ho h.a0 (by linarith) (by linarith) (Or.inr hpi)
    intro he''
    have hc := ho.cap
    rw [onP hx, onP hi, onP he''] at hc
    linarith [lower (by linarith : 0 ≤ a+10) u.y]
  have hy : u.y := by
    apply ho.y.mpr
    rw [onP hx, off (show ¬(u.e ∧ before (q/55) ((a+(a+10))/78) t.e t.y)
        from fun c => he' c.1)]
    linarith [upper h.p0 (u.i ∧ before (p/9) ((a+(a+10))/78) t.i t.y)]
  rw [onP hy] at hr
  linarith [upper (by linarith : 0 ≤ a-4000) w.y]

/-- The impossibility for labels ordered by the initial two bids. -/
theorem no_equilibrium (t : Priority) (a b p q : ℝ) (w : Result) :
    ¬Equilibrium t a b p q w := by
  intro h
  obtain ⟨rfl, _, _⟩ := tied_prices h
  exact inside_box h (outside_box h).1 (outside_box h).2

/-- Pure Nash equilibrium with the original project identities. The existential
response allows any compatible outcome without a profitable deviation. -/
structure Nash (t : Priority) (a b p q : ℝ) (w : Result) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  run : Outcome t a b p q w
  x : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t z b p q u ∧ paid u.x (z-4000) ≤ paid w.x (a-4000)
  y : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a z p q u ∧ paid u.y (z-4000) ≤ paid w.y (b-4000)
  i : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a b z q u ∧ paid u.i (z-895) ≤ paid w.i (p-895)
  e : ∀ z : ℝ, 0 ≤ z → ∃ u, Outcome t a b p z u ∧ paid u.e (z-5500) ≤ paid w.e (q-5500)

private theorem first_swap (ht : t.x ≠ t.y) : First t.swap b a ↔ ¬First t a b := by
  unfold First
  change b < a ∨ (b = a ∧ t.y < t.x) ↔ ¬ (a < b ∨ (a = b ∧ t.x < t.y))
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne', not_lt_of_ge h.le]
  · subst b
    rcases lt_or_gt_of_ne ht with h' | h'
    · simp [h', not_lt_of_ge h'.le]
    · simp [h', not_lt_of_ge h'.le]
  · simp [h, h.ne', not_lt_of_ge h.le]

theorem Outcome.swap_labels (ht : t.x ≠ t.y) (h : Outcome t a b p q w) :
    Outcome t.swap b a p q w.swap := by
  unfold Outcome at *
  by_cases hf : First t a b
  · rw [ite_eq_left hf] at h
    rw [ite_eq_right (show ¬First t.swap b a from fun r => (first_swap ht).mp r hf)]
    exact h
  · rw [ite_eq_right hf] at h
    rw [ite_eq_left ((first_swap ht).mpr hf)]
    exact h

/-- For every strict tie order and every nonnegative real price vector, even
allowing losing reports below cost, no outcome is a pure Nash equilibrium. -/
theorem no_nash (t : Priority) (ht : t.x ≠ t.y) (a b p q : ℝ) (w : Result) :
    ¬Nash t a b p q w := by
  intro h
  have hr := h.run
  unfold Outcome at hr
  by_cases hf : First t a b
  · rw [ite_eq_left hf] at hr
    exact no_equilibrium t a b p q w
      ⟨h.a0, h.b0, h.p0, h.q0, hf, hr, h.x, h.y, h.i, h.e⟩
  rw [ite_eq_right hf] at hr
  apply no_equilibrium t.swap b a p q w.swap
  refine ⟨h.b0, h.a0, h.p0, h.q0, (first_swap ht).mpr hf, hr, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, hg⟩ := h.y z hz
    exact ⟨u.swap, hu.swap_labels ht, hg⟩
  · intro z hz
    obtain ⟨u, hu, hg⟩ := h.x z hz
    exact ⟨u.swap, hu.swap_labels ht, hg⟩
  · intro z hz
    obtain ⟨u, hu, hg⟩ := h.i z hz
    exact ⟨u.swap, hu.swap_labels ht, hg⟩
  · intro z hz
    obtain ⟨u, hu, hg⟩ := h.e z hz
    exact ⟨u.swap, hu.swap_labels ht, hg⟩

end PartyPrices

#print axioms PartyPrices.Priority
#print axioms PartyPrices.Priority.swap
#print axioms PartyPrices.Result
#print axioms PartyPrices.Result.swap
#print axioms PartyPrices.paid
#print axioms PartyPrices.before
#print axioms PartyPrices.PriorI
#print axioms PartyPrices.First
#print axioms PartyPrices.Run
#print axioms PartyPrices.Outcome
#print axioms PartyPrices.Equilibrium
#print axioms PartyPrices.large_floor
#print axioms PartyPrices.first_funded
#print axioms PartyPrices.tied_prices
#print axioms PartyPrices.singletons
#print axioms PartyPrices.outside_box
#print axioms PartyPrices.inside_box
#print axioms PartyPrices.no_equilibrium
#print axioms PartyPrices.Nash
#print axioms PartyPrices.Outcome.swap_labels
#print axioms PartyPrices.no_nash
