import GatedMass
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace GateCycle

theorem enters_cycle {I : Type} [Fintype I] (f : I → I) (s : I) :
    ∃ k : ℕ, k < Fintype.card I ∧ ∃ m : ℕ, 0 < m ∧ f^[m] (f^[k] s) = f^[k] s := by
  let orbit (i : Fin (Fintype.card I + 1)) := f^[i.val] s
  obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt orbit (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _)
  have repeatPair : ∃ i j : Fin (Fintype.card I + 1), i.val < j.val ∧ orbit i = orbit j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  obtain ⟨i, j, hij, hsame⟩ := repeatPair
  refine ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt),
    j.val - i.val, Nat.sub_pos_of_lt hij, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact hsame.symm

end GateCycle

namespace GateCycle

/-- Each event contributes one step and separates two event-free intervals. -/
theorem segments_bound {T L : ℕ} (E : Finset ℕ) (hE : E ⊆ Finset.range T)
    (hgap : ∀ p q : ℕ, p ≤ q → q ≤ T →
      (∀ t : ℕ, p ≤ t → t < q → t ∉ E) → q - p ≤ L) :
    T ≤ E.card + (E.card + 1) * L := by
  generalize hcard : E.card = k
  induction k generalizing T E with
  | zero =>
    have hempty : E = ∅ := Finset.card_eq_zero.mp hcard
    simpa using hgap 0 T (Nat.zero_le T) le_rfl (by simp [hempty])
  | succ k ih =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hm : m ∈ E := E.max'_mem hne
    have hmT : m < T := Finset.mem_range.mp (hE hm)
    -- The last event splits off the gap [m + 1, T).
    have hlast : T - (m + 1) ≤ L := by
      apply hgap (m + 1) T hmT le_rfl
      intro t ht _ htE
      have htm : t ≤ m := E.le_max' t htE
      omega
    have hsub : E.erase m ⊆ Finset.range m := by
      intro t ht
      obtain ⟨htm, htE⟩ := Finset.mem_erase.mp ht
      exact Finset.mem_range.mpr (lt_of_le_of_ne (E.le_max' t htE) htm)
    have hsize : (E.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      omega
    -- Erasing m preserves every gap contained in [0, m).
    have hprefix : m ≤ k + (k + 1) * L := by
      apply ih (E.erase m) hsub _ hsize
      intro p q hpq hqm hfree
      apply hgap p q hpq (hqm.trans hmT.le)
      intro t hpt htq htE
      exact hfree t hpt htq (Finset.mem_erase.mpr ⟨(htq.trans_le hqm).ne, htE⟩)
    rw [Nat.succ_mul (k + 1) L]
    omega

end GateCycle

namespace GateCycle

private theorem decay {p q : ℕ} {N : ℝ} (G : ℕ → ℝ)
    (hpos : ∀ t : ℕ, p ≤ t → t < q → 0 < G t)
    (hcontract : ∀ t : ℕ, p ≤ t → t < q → G (t+1) ≤ (1 - 1/N) * G t)
    {a : ℕ} (ha : p ≤ a) (k : ℕ) (hk : a + k ≤ q) :
    G (a + k) ≤ Real.exp (-((k : ℝ) / N)) * G a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : a + k < q := by omega
    have hlo : p ≤ a + k := ha.trans (Nat.le_add_right _ _)
    have hstep : 1 - 1 / N ≤ Real.exp (-(1 / N)) := by
      rw [sub_eq_add_neg, add_comm]
      exact Real.add_one_le_exp _
    calc
      G (a + (k + 1)) ≤ (1 - 1 / N) * G (a + k) :=
        hcontract (a + k) hlo hlt
      _ ≤ Real.exp (-(1 / N)) * G (a + k) :=
        mul_le_mul_of_nonneg_right hstep (hpos _ hlo hlt).le
      _ ≤ Real.exp (-(1 / N)) * (Real.exp (-((k : ℝ) / N)) * G a) :=
        mul_le_mul_of_nonneg_left (ih hlt.le) (Real.exp_pos _).le
      _ = Real.exp (-(((k + 1 : ℕ) : ℝ) / N)) * G a := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ, add_div, neg_add, add_comm]

private theorem separated {p q L : ℕ} {N : ℝ} (G : ℕ → ℝ)
    (hN : 1 ≤ N) (hL : N * Real.log N < (L : ℝ))
    (hpos : ∀ t : ℕ, p ≤ t → t < q → 0 < G t)
    (hcontract : ∀ t : ℕ, p ≤ t → t < q → G (t+1) ≤ (1 - 1/N) * G t)
    {a b : ℕ} (ha : p ≤ a) (hb : b < q) (hgap : a + L ≤ b) :
    G b < G a / N := by
  have hab : a ≤ b := by omega
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hlog : Real.log N < ((b - a : ℕ) : ℝ) / N := by
    apply (lt_div_iff₀ hn).2
    rw [mul_comm]
    exact hL.trans_le (Nat.cast_le.mpr (by omega : L ≤ b - a))
  have hdecay := decay G hpos hcontract ha (b - a) (by omega)
  rw [Nat.add_sub_of_le hab] at hdecay
  calc
    G b ≤ Real.exp (-(((b - a : ℕ) : ℝ) / N)) * G a := hdecay
    _ < Real.exp (-Real.log N) * G a :=
      mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hlog))
        (hpos a ha (hab.trans_lt hb))
    _ = G a / N := by rw [Real.exp_neg, Real.exp_log hn, div_eq_mul_inv, mul_comm]

theorem shrink_bound {W : Type} [Fintype W] {p q L : ℕ} {N : ℝ}
    (G : ℕ → ℝ) (held : ℕ → W → Prop) (hpq : p ≤ q) (hN : 1 ≤ N)
    (hL : N * Real.log N < (L : ℝ))
    (hpos : ∀ t : ℕ, p ≤ t → t < q → 0 < G t)
    (hcontract : ∀ t : ℕ, p ≤ t → t < q → G (t+1) ≤ (1 - 1/N) * G t)
    (hw : ∀ t : ℕ, p ≤ t → t < q → ∃ w : W, held t w ∧
      ∀ u : ℕ, t ≤ u → u ≤ q → held u w → G t / N ≤ G u) :
    q - p ≤ Fintype.card W * L := by
  by_contra h
  have hq : p + Fintype.card W * L < q := by omega
  let time (i : Fin (Fintype.card W + 1)) := p + i.val * L
  have low (i : Fin (Fintype.card W + 1)) : p ≤ time i := Nat.le_add_right _ _
  have high (i : Fin (Fintype.card W + 1)) : time i < q := by
    have hi := Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)
    unfold time
    omega
  have witness (i : Fin (Fintype.card W + 1)) := hw (time i) (low i) (high i)
  let w (i : Fin (Fintype.card W + 1)) := Classical.choose (witness i)
  have distinct (i j : Fin (Fintype.card W + 1)) (hij : i < j) : w i ≠ w j := by
    intro heq
    have hgap : time i + L ≤ time j := by
      have hs := Nat.mul_le_mul_right L (show i.val + 1 ≤ j.val from hij)
      rw [Nat.add_mul, Nat.one_mul] at hs
      unfold time
      omega
    have hj : held (time j) (w i) := by
      rw [heq]
      exact (Classical.choose_spec (witness j)).1
    have hge := (Classical.choose_spec (witness i)).2 (time j) (by omega) (high j).le hj
    exact (separated G hN hL hpos hcontract (low i) (high j) hgap).not_ge hge
  have hinj : Function.Injective w := by
    intro i j heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (distinct i j hij heq).elim
    · exact hij
    · exact (distinct j i hij heq.symm).elim
  have hc := Fintype.card_le_of_injective w hinj
  rw [Fintype.card_fin] at hc
  exact Nat.not_succ_le_self _ hc


end GateCycle

namespace GateCycle

/-- A sequence of deterministic policies with a candidate value function for each policy.
The finite sets of periodic states are certified directly by positive iterates below. -/
structure Run (I A : Type) where
  x : Trace I A
  policy : ℕ → I → A
  core : ℕ → Finset I

namespace Run
variable {I A : Type} (r : Run I A)

def move (t : ℕ) (s : I) : I := r.x.dst (r.policy t s)

def changed (t : ℕ) : Prop :=
  ∃ s ∈ r.core (t+1), r.policy (t+1) s ≠ r.policy t s

/-- Every updated action has nonnegative old gain, a maximizing action is
selected at each step, and cycle mass includes every action on the new policy's cycles.
Actions on persistent cycles have zero gain. -/
structure Admissible [DecidableEq A] (T : ℕ) : Prop where
  discount : ∀ a, 0 ≤ r.x.disc a ∧ r.x.disc a < 1
  source : ∀ t ≤ T, ∀ s, r.x.src (r.policy t s) = s
  bellman : ∀ t ≤ T, ∀ s, r.x.gain t (r.policy t s) = 0
  improve : ∀ t < T, ∀ s, 0 ≤ r.x.gain t (r.policy (t+1) s)
  positive : ∀ t < T, 0 < r.x.delta t
  ceiling : ∀ t < T, ∀ a, r.x.gain t a ≤ r.x.delta t
  attain : ∀ t < T, ∃ s, r.x.gain t (r.policy (t+1) s) = r.x.delta t
  periodic : ∀ t ≤ T, ∀ s, s ∈ r.core t ↔ ∃ m : ℕ, 0 < m ∧ (r.move t)^[m] s = s
  charged : ∀ t < T, r.x.cycles t = (r.core (t+1)).image (r.policy (t+1))

variable {r} [DecidableEq A] {T t : ℕ}

theorem gain_expand (h : r.Admissible T) {u : ℕ} (hu : u ≤ T) (t : ℕ) (s : I) :
    r.x.gain t (r.policy u s) =
      r.x.value u s - r.x.value t s -
      r.x.disc (r.policy u s) * (r.x.value u (r.move u s) - r.x.value t (r.move u s)) := by
  have he := h.bellman u hu s
  unfold Trace.gain at he ⊢
  rw [h.source u hu s] at he ⊢
  unfold move
  linarith only [he]

theorem core_forward (h : r.Admissible T) (ht : t ≤ T) {s : I} (hs : s ∈ r.core t) :
    r.move t s ∈ r.core t := by
  obtain ⟨m, hm, he⟩ := (h.periodic t ht s).mp hs
  refine (h.periodic t ht _).mpr ⟨m, hm, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', he]

theorem core_image [DecidableEq I] (h : r.Admissible T) (ht : t ≤ T) :
    (r.core t).image (r.move t) = r.core t := by
  ext s
  constructor
  · intro hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    exact core_forward h ht hz
  · intro hs
    obtain ⟨m, hm, he⟩ := (h.periodic t ht s).mp hs
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl _ hm)
    | succ k =>
      have hi : ∀ i : ℕ, (r.move t)^[i] s ∈ r.core t := by
        intro i
        induction i with
        | zero => exact hs
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact core_forward h ht ih
      rw [Function.iterate_succ_apply'] at he
      exact Finset.mem_image.mpr ⟨_, hi k, he⟩

theorem policy_injective (h : r.Admissible T) (ht : t ≤ T) :
    Function.Injective (r.policy t) := by
  intro a b hab
  exact (h.source t ht a).symm.trans ((congrArg r.x.src hab).trans (h.source t ht b))

variable [Fintype I]

theorem step_mono (h : r.Admissible T) (ht : t < T) (s : I) :
    r.x.value t s ≤ r.x.value (t+1) s := by
  let g := fun i => r.x.value t i - r.x.value (t+1) i
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ g ⟨s, Finset.mem_univ _⟩
  have hs := hi s (Finset.mem_univ _)
  suffices h0 : g i ≤ 0 from sub_nonpos.mp (hs.trans h0)
  by_contra hneg
  have hpos := lt_of_not_ge hneg
  have h1 := h.improve t ht i
  rw [gain_expand h ht] at h1
  have hd := h.discount (r.policy (t+1) i)
  have h2 := (mul_le_mul_of_nonneg_left (hi (r.move (t+1) i) (Finset.mem_univ _)) hd.1).trans_lt
    (mul_lt_of_lt_one_left hpos hd.2)
  dsimp only [g] at h2
  linarith only [h1, h2]

theorem value_mono (h : r.Admissible T) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) (s : I) :
    r.x.value i s ≤ r.x.value j s := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (step_mono h hj s)

theorem step_progress (h : r.Admissible T) (ht : t < T) :
    r.x.delta t ≤ ∑ s, (r.x.value (t+1) s - r.x.value t s) := by
  obtain ⟨i, hi⟩ := h.attain t ht
  rw [gain_expand h ht] at hi
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => r.x.value (t+1) s - r.x.value t s)
    (fun s _ => sub_nonneg.mpr (step_mono h ht s)) (Finset.mem_univ i))
  rw [← hi]
  exact sub_le_self _ (mul_nonneg (h.discount _).1 (sub_nonneg.mpr (step_mono h ht _)))

theorem trace_valid (h : r.Admissible T) : r.x.Valid T := by
  classical
  refine ⟨fun a => (h.discount a).2.le, fun _ _ hij hj => value_mono h hij hj,
    h.positive, h.ceiling, ?_, ?_, ?_⟩
  · intro u hu a ha
    rw [h.charged u hu] at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact h.bellman _ hu i
  · intro u hu f
    have h1 := (policy_injective h (t := u+1) hu).injOn (s := ↑(r.core (u+1)))
    have h2 : Set.InjOn (r.move (u+1)) ↑(r.core (u+1)) :=
      Finset.card_image_iff.mp (congrArg Finset.card (core_image h (t := u+1) hu))
    rw [h.charged u hu, Finset.sum_image h1, Finset.sum_image h1]
    simp only [h.source (u+1) hu]
    exact (congrArg (fun v : Finset I => ∑ i ∈ v, f i) (core_image h (t := u+1) hu)).symm.trans
      (Finset.sum_image h2)
  · intro u hu a ha b hb he
    rw [h.charged u hu] at ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have h2 : Set.InjOn (r.move (u+1)) ↑(r.core (u+1)) :=
      Finset.card_image_iff.mp (congrArg Finset.card (core_image h (t := u+1) hu))
    exact congrArg (r.policy (u+1)) (h2 hi hj he)

end Run
end GateCycle

namespace GateCycle.Run

variable {I A : Type} {r : Run I A} {T p q t u : ℕ}

/-- No state on a cycle of the next policy switches its action. -/
def Quiet (r : Run I A) (p q : ℕ) : Prop :=
  ∀ t : ℕ, p ≤ t → t < q → ¬ r.changed t

variable [DecidableEq A]

omit [DecidableEq A] in
private theorem core_same (hno : ¬ r.changed t) {s : I} (hs : s ∈ r.core (t+1)) :
    r.policy (t+1) s = r.policy t s := by
  by_contra hn
  exact hno ⟨s, hs, hn⟩

theorem core_back (h : r.Admissible T) (ht : t < T) (hno : ¬ r.changed t)
    {s : I} (hs : s ∈ r.core (t+1)) : s ∈ r.core t := by
  have hi : ∀ k : ℕ, ∀ z ∈ r.core (t+1), (r.move t)^[k] z = (r.move (t+1))^[k] z := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro z hz
      have he : r.move t z = r.move (t+1) z :=
        congrArg r.x.dst (core_same hno hz).symm
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, he]
      exact ih _ (core_forward h ht hz)
  obtain ⟨m, hm, he⟩ := (h.periodic (t+1) ht s).mp hs
  exact (h.periodic t ht.le s).mpr ⟨m, hm, (hi m s hs).trans he⟩

variable [Fintype I]

theorem core_value (h : r.Admissible T) (ht : t < T) (hno : ¬ r.changed t)
    {s : I} (hs : s ∈ r.core (t+1)) : r.x.value t s = r.x.value (t+1) s := by
  apply (step_mono h ht s).antisymm
  let g := fun i => r.x.value (t+1) i - r.x.value t i
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (r.core (t+1)) g ⟨s,hs⟩
  suffices h0 : g i ≤ 0 from sub_nonpos.mp ((hmax s hs).trans h0)
  by_contra hneg
  have hpos := lt_of_not_ge hneg
  have he : r.x.gain t (r.policy (t+1) i) = 0 := by
    rw [core_same hno hi]
    exact h.bellman t ht.le i
  rw [gain_expand h ht] at he
  have hd := h.discount (r.policy (t+1) i)
  have hlt := (mul_le_mul_of_nonneg_left (hmax _ (core_forward h ht hi)) hd.1).trans_lt
    (mul_lt_of_lt_one_left hpos hd.2)
  dsimp only [g] at hlt
  linarith only [he, hlt]

theorem retained_value (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hpt : p ≤ t) (htu : t ≤ u) (hu : u ≤ q) {s : I} (hs : s ∈ r.core u) :
    s ∈ r.core t ∧ r.x.value t s = r.x.value u s := by
  induction u, htu using Nat.le_induction with
  | base => exact ⟨hs, rfl⟩
  | succ u htu ih =>
    have hno := hn u (hpt.trans htu) hu
    have huT : u < T := (show u < q from hu).trans_le hq
    obtain ⟨hc, he⟩ := ih (Nat.le_of_succ_le hu) (core_back h huT hno hs)
    exact ⟨hc, he.trans (core_value h huT hno hs)⟩

end GateCycle.Run

namespace GateCycle.Run

variable {I A : Type} {r : Run I A} {T p q t : ℕ}

def gap (r : Run I A) (q t : ℕ) (s : I) : ℝ := r.x.value q s - r.x.value t s

def total (r : Run I A) [Fintype I] (q t : ℕ) : ℝ := ∑ s, r.gap q t s

theorem orbit_bound {f : I → I} {d : I → ℝ} {C : ℝ}
    (step : ∀ s, d s ≤ d (f s) + C) (s : I) (k : ℕ) :
    d s ≤ d (f^[k] s) + (k : ℝ) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    linarith only [ih, step (f^[k] s)]

variable [DecidableEq A] [Fintype I]

theorem gap_nonneg (h : r.Admissible T) (hq : q ≤ T) (ht : t ≤ q) (s : I) :
    0 ≤ r.gap q t s := sub_nonneg.mpr (value_mono h ht hq s)

theorem gap_le_total (h : r.Admissible T) (hq : q ≤ T) (ht : t ≤ q) (s : I) :
    r.gap q t s ≤ r.total q t :=
  Finset.single_le_sum (f := r.gap q t) (fun i _ => gap_nonneg h hq ht i) (Finset.mem_univ s)

theorem total_step (h : r.Admissible T) (hq : q ≤ T) (ht : t < q) :
    r.total q (t+1) ≤ r.total q t - r.x.delta t := by
  have hs := step_progress h (ht.trans_le hq)
  simp only [total, gap, Finset.sum_sub_distrib] at hs ⊢
  linarith only [hs]

theorem total_pos (h : r.Admissible T) (hq : q ≤ T) (ht : t < q) :
    0 < r.total q t := by
  have h0 : 0 ≤ r.total q (t+1) := Finset.sum_nonneg (fun s _ => gap_nonneg h hq ht s)
  linarith only [h0, total_step h hq ht, h.positive _ (ht.trans_le hq)]

theorem quiet_upper (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) (s : I) :
    r.gap q t s ≤ (Fintype.card I : ℝ) * r.x.delta t := by
  have hT := ht.trans_le hq
  have step : ∀ i, r.gap q t i ≤ r.gap q t (r.move q i) + r.x.delta t := by
    intro i
    have hu := h.ceiling t hT (r.policy q i)
    rw [gain_expand h hq] at hu
    have hd := mul_le_of_le_one_left (gap_nonneg h hq ht.le (r.move q i))
      (h.discount (r.policy q i)).2.le
    unfold gap at hd ⊢
    linarith only [hu, hd]
  obtain ⟨k, hk, hm⟩ := enters_cycle (r.move q) s
  have hs := (h.periodic q hq _).mpr hm
  have he := (retained_value h hq hn hp ht.le le_rfl hs).2
  have hz : r.gap q t ((r.move q)^[k] s) = 0 := sub_eq_zero.mpr he.symm
  have hb := orbit_bound step s k
  rw [hz, zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (h.positive t hT).le)

theorem quiet_total (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    r.total q t ≤ (Fintype.card I : ℝ)^2 * r.x.delta t := by
  calc
    _ ≤ ∑ _s : I, (Fintype.card I : ℝ) * r.x.delta t :=
      Finset.sum_le_sum (fun i _ => quiet_upper h hq hn hp ht i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]

theorem quiet_contraction [Nonempty I] (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    r.total q (t+1) ≤ (1 - 1/(Fintype.card I : ℝ)^2) * r.total q t := by
  have hnpos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : r.total q t / (Fintype.card I : ℝ)^2 ≤ r.x.delta t :=
    (div_le_iff₀ (pow_pos hnpos 2)).mpr (by
      rw [mul_comm]
      exact quiet_total h hq hn hp ht)
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  exact (total_step h hq ht).trans (sub_le_sub_left hd _)

end GateCycle.Run

namespace GateCycle.Run

variable {I A : Type} {r : Run I A} {T p q t : ℕ}

/-- A witness is either a periodic state or an action of the current policy. -/
def held (r : Run I A) (t : ℕ) : I ⊕ A → Prop
  | .inl s => s ∈ r.core t
  | .inr a => ∃ i, r.policy t i = a

variable [DecidableEq A] [Fintype I]

theorem action_gap (h : r.Admissible T) (hq : q ≤ T) (ht : t ≤ q) (i : I) :
    -r.x.gain q (r.policy t i) ≤ r.gap q t i := by
  have h0 := mul_nonneg (h.discount (r.policy t i)).1
    (gap_nonneg h hq ht (r.move t i))
  rw [gain_expand h (ht.trans hq)]
  unfold gap at h0 ⊢
  linarith only [h0]

theorem path_step (h : r.Admissible T) (hq : q ≤ T) (ht : t ≤ q) (i : I) :
    r.gap q t i ≤ r.gap q t (r.move t i) + -r.x.gain q (r.policy t i) := by
  have h0 := mul_le_of_le_one_left (gap_nonneg h hq ht (r.move t i))
    (h.discount (r.policy t i)).2.le
  rw [gain_expand h (ht.trans hq)]
  unfold gap at h0 ⊢
  linarith only [h0]

variable [Nonempty I]

/-- At least one witness accounts for a squared-cardinality fraction of the gap. -/
theorem quiet_witness (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    ∃ w : I ⊕ A, r.held t w ∧ ∀ u, t ≤ u → u ≤ q → r.held u w →
      r.total q t / (Fintype.card I : ℝ)^2 ≤ r.total q u := by
  let n : ℝ := Fintype.card I
  let c := r.total q t / n^2
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 < c := div_pos (total_pos h hq ht) (pow_pos hn0 2)
  by_contra hnone
  have small_cycle : ∀ z ∈ r.core t, r.gap q t z < c := by
    intro z hz
    by_contra! hlarge
    apply hnone
    refine ⟨Sum.inl z, hz, ?_⟩
    intro u htu hu hw
    have he := (retained_value h hq hn hp htu hu (s := z) hw).2
    have he' : r.gap q t z = r.gap q u z := by unfold gap; rw [he]
    exact hlarge.trans (he'.le.trans (gap_le_total h hq hu z))
  have small_action : ∀ i, -r.x.gain q (r.policy t i) < c := by
    intro i
    by_contra! hlarge
    apply hnone
    refine ⟨Sum.inr (r.policy t i), ⟨i, rfl⟩, ?_⟩
    intro u _ hu hw
    obtain ⟨j, he⟩ := (show ∃ j, r.policy u j = r.policy t i from hw)
    rw [← he] at hlarge
    exact hlarge.trans ((action_gap h hq hu j).trans (gap_le_total h hq hu j))
  have hs : ∀ i, r.gap q t i ≤ r.gap q t (r.move t i) + c := fun i =>
    (path_step h hq ht.le i).trans (add_le_add le_rfl (small_action i).le)
  have each : ∀ i, r.gap q t i < n * c := by
    intro i
    obtain ⟨k, hk, hm⟩ := enters_cycle (r.move t) i
    have hz := small_cycle _ ((h.periodic t (ht.le.trans hq) _).mpr hm)
    have hcst : (k : ℝ) + 1 ≤ n := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr hk
    calc
      _ ≤ r.gap q t ((r.move t)^[k] i) + (k : ℝ) * c := orbit_bound hs i k
      _ < ((k : ℝ) + 1) * c := by linarith only [hz]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcst hc.le
  have hsum : r.total q t < ∑ _i : I, n * c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => each i)
  have heq : (∑ _i : I, n * c) = r.total q t := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (n * c) = r.total q t
    rw [← mul_assoc, ← sq, mul_comm]
    exact div_mul_cancel₀ _ (pow_pos hn0 2).ne'
  exact hsum.ne heq.symm

theorem quiet_length [Fintype A] (h : r.Admissible T) (hpq : p ≤ q) (hq : q ≤ T)
    (hn : r.Quiet p q) {L : ℕ}
    (hL : (Fintype.card I : ℝ)^2 * Real.log ((Fintype.card I : ℝ)^2) < (L : ℝ)) :
    q - p ≤ (Fintype.card I + Fintype.card A) * L := by
  have hn1 : (1 : ℝ) ≤ Fintype.card I := by
    have hcard : 1 ≤ Fintype.card I := Fintype.card_pos
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  have hN : (1 : ℝ) ≤ (Fintype.card I : ℝ)^2 := one_le_pow₀ hn1
  have hlen := shrink_bound (r.total q) r.held hpq hN hL
    (fun _ _ ht => total_pos h hq ht) (fun _ hp ht => quiet_contraction h hq hn hp ht)
    (fun _ hp ht => quiet_witness h hq hn hp ht)
  rwa [Fintype.card_sum] at hlen

end GateCycle.Run

namespace GateCycle.Run
open scoped Classical

variable {I A : Type} {r : Run I A} {T t : ℕ} {θ : ℝ}

def eventSet (r : Run I A) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter r.changed

def gated (r : Run I A) (θ : ℝ) (T : ℕ) : Prop :=
  ∀ t < T, r.changed t → θ * r.x.delta t ≤ r.x.mass t

/-- The executed step either passes the aggregate gate or changes at most one state. -/
def branches (r : Run I A) (θ : ℝ) (T : ℕ) : Prop :=
  ∀ t < T, (r.changed t → θ * r.x.delta t ≤ r.x.mass t) ∨
    (∃ i, ∀ j, r.policy (t+1) j ≠ r.policy t j → j = i)

variable [DecidableEq A]

theorem fallback_gate (h : r.Admissible T) (ht : t < T) (hθ : θ ≤ 1)
    (hone : ∃ i, ∀ j, r.policy (t+1) j ≠ r.policy t j → j = i)
    (hc : r.changed t) : θ * r.x.delta t ≤ r.x.mass t := by
  obtain ⟨i, hi⟩ := hone
  obtain ⟨j, hj⟩ := h.attain t ht
  have hjc : r.policy (t+1) j ≠ r.policy t j := by
    intro he
    rw [he, h.bellman t ht.le j] at hj
    exact (h.positive t ht).ne hj
  obtain ⟨z, hz, hzc⟩ := hc
  have he : z = j := (hi z hzc).trans (hi j hjc).symm
  subst z
  have hm : r.policy (t+1) j ∈ r.x.cycles t := by
    rw [h.charged t ht]
    exact Finset.mem_image_of_mem _ hz
  have h0 : ∀ a ∈ r.x.cycles t, 0 ≤ r.x.gain t a := by
    intro a ha
    rw [h.charged t ht] at ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    exact h.improve t ht s
  calc
    _ ≤ r.x.delta t := mul_le_of_le_one_left (h.positive t ht).le hθ
    _ = r.x.gain t (r.policy (t+1) j) := hj.symm
    _ ≤ _ := Finset.single_le_sum (f := r.x.gain t) h0 hm

theorem branches_gated (h : r.Admissible T) (hθ : θ ≤ 1) (hbr : r.branches θ T) :
    r.gated θ T := by
  intro u hu
  rcases hbr u hu with hgate | hone
  · exact hgate
  · exact fallback_gate h hu hθ hone

variable [Fintype I] [Fintype A] [Nonempty I]

/-- Count only the steps on which at least one new cycle is formed. -/
theorem charged_bound (h : r.Admissible T) (hθ : 0 < θ) (gate : r.gated θ T) :
    ((r.eventSet T).card : ℝ) ≤ ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ := by
  have hv := trace_valid h
  apply (le_div_iff₀ hθ).mpr
  calc
    _ = ∑ _t ∈ r.eventSet T, θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ r.eventSet T, r.x.mass u / r.x.delta u := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huT, he⟩ := Finset.mem_filter.mp hu
      have hlt := Finset.mem_range.mp huT
      exact (le_div_iff₀ (h.positive u hlt)).mpr (gate u hlt he)
    _ ≤ ∑ u ∈ Finset.range T, r.x.mass u / r.x.delta u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro u hu _
      have hlt := Finset.mem_range.mp hu
      exact div_nonneg (Trace.cycle_nonneg hv hlt (Nat.le_succ u)) (h.positive u hlt).le
    _ ≤ _ := Trace.total_cycle_gain hv

theorem count_segments (h : r.Admissible T) {L : ℕ}
    (hL : (Fintype.card I : ℝ)^2 * Real.log ((Fintype.card I : ℝ)^2) < (L : ℝ)) :
    T ≤ (r.eventSet T).card + ((r.eventSet T).card + 1) *
      ((Fintype.card I + Fintype.card A) * L) := by
  apply segments_bound (r.eventSet T) (Finset.filter_subset _ _)
  intro p q hpq hq he
  apply quiet_length h hpq hq _ hL
  intro u hpu hu hc
  exact he u hpu hu (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans_le hq), hc⟩)

/-- Finite bound for every prefix of the policy iteration, for arbitrary action discounts.
The parameter L may be any natural number strictly exceeding n² log(n²). -/
theorem iteration_bound (h : r.Admissible T) (hθ : 0 < θ) (hgate : r.gated θ T)
    {L : ℕ} (hL : (Fintype.card I : ℝ)^2 * Real.log ((Fintype.card I : ℝ)^2) < (L : ℝ)) :
    ∃ K : ℕ, (K : ℝ) ≤ ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ ∧
      T ≤ K + (K + 1) * ((Fintype.card I + Fintype.card A) * L) :=
  ⟨_, charged_bound h hθ hgate, count_segments h hL⟩

theorem branch_bound (h : r.Admissible T) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbr : r.branches θ T) {L : ℕ}
    (hL : (Fintype.card I : ℝ)^2 * Real.log ((Fintype.card I : ℝ)^2) < (L : ℝ)) :
    ∃ K : ℕ, (K : ℝ) ≤ ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ ∧
      T ≤ K + (K + 1) * ((Fintype.card I + Fintype.card A) * L) :=
  iteration_bound h hθ (branches_gated h hθ' hbr) hL

end GateCycle.Run

end

#print axioms GateCycle.enters_cycle
#print axioms GateCycle.segments_bound
#print axioms GateCycle.shrink_bound
#print axioms GateCycle.Run
#print axioms GateCycle.Run.move
#print axioms GateCycle.Run.changed
#print axioms GateCycle.Run.Admissible
#print axioms GateCycle.Run.gain_expand
#print axioms GateCycle.Run.core_forward
#print axioms GateCycle.Run.core_image
#print axioms GateCycle.Run.policy_injective
#print axioms GateCycle.Run.step_mono
#print axioms GateCycle.Run.value_mono
#print axioms GateCycle.Run.step_progress
#print axioms GateCycle.Run.trace_valid
#print axioms GateCycle.Run.Quiet
#print axioms GateCycle.Run.core_back
#print axioms GateCycle.Run.core_value
#print axioms GateCycle.Run.retained_value
#print axioms GateCycle.Run.gap
#print axioms GateCycle.Run.total
#print axioms GateCycle.Run.orbit_bound
#print axioms GateCycle.Run.gap_nonneg
#print axioms GateCycle.Run.gap_le_total
#print axioms GateCycle.Run.total_step
#print axioms GateCycle.Run.total_pos
#print axioms GateCycle.Run.quiet_upper
#print axioms GateCycle.Run.quiet_total
#print axioms GateCycle.Run.quiet_contraction
#print axioms GateCycle.Run.held
#print axioms GateCycle.Run.action_gap
#print axioms GateCycle.Run.path_step
#print axioms GateCycle.Run.quiet_witness
#print axioms GateCycle.Run.quiet_length
#print axioms GateCycle.Run.eventSet
#print axioms GateCycle.Run.gated
#print axioms GateCycle.Run.branches
#print axioms GateCycle.Run.fallback_gate
#print axioms GateCycle.Run.branches_gated
#print axioms GateCycle.Run.charged_bound
#print axioms GateCycle.Run.count_segments
#print axioms GateCycle.Run.iteration_bound
#print axioms GateCycle.Run.branch_bound
