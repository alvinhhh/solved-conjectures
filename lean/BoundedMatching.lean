import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The neighborhoods appear in reverse chronological order in a history.
A load function has access to the revealed prefix only. Offline labels are natural
numbers. The offline set and the time horizon may be parameters of the policy. -/

namespace DegreeGap
open Finset

abbrev Block := Finset ℕ
abbrev History := List Block
abbrev Load := History → ℕ → ℝ

def mass (x : Load) (h : History) (S : Block) : ℝ := ∑ i ∈ S, x h i

def gain (x : Load) (h : History) (U : Block) : ℝ :=
  mass x (U :: h) U - mass x h U

structure Feasible (x : Load) : Prop where
  start : ∀ i, x [] i = 0
  lo : ∀ h i, 0 ≤ x h i
  hi : ∀ h i, x h i ≤ 1
  mono : ∀ h U i, x h i ≤ x (U :: h) i
  stay : ∀ h U i, i ∉ U → x (U :: h) i = x h i
  budget : ∀ h U, gain x h U ≤ 1

def Legal (d : ℕ) (V : Block) (h : History) : Prop :=
  ∀ U ∈ h, U ⊆ V ∧ U.card ≤ d

/-- An offline matching of the prefix whose matched labels are exactly W. -/
inductive Matching : History → Block → Prop where
  | nil : Matching [] ∅
  | skip {h W} (U : Block) : Matching h W → Matching (U :: h) W
  | edge {h W U i} : Matching h W → i ∈ U → i ∉ W → Matching (U :: h) (insert i W)

def Competitive (d : ℕ) (x : Load) (c : ℝ) : Prop :=
  ∀ V h W, Legal d V h → Matching h W → c * W.card ≤ mass x h V

/-- A continuation matching the arrivals bijectively with the remaining set.
Each retired label ceases to occur in future neighborhoods. -/
inductive Play (d : ℕ) : History → Block → History → Prop where
  | done (h) : Play d h ∅ h
  | step {h : History} {S U : Block} {i : ℕ} {H : History} : U.card ≤ d → i ∈ U → U ⊆ S →
      Play d (U :: h) (S.erase i) H → Play d h S H

variable {d : ℕ} {V W U S : Block} {x : Load} {h H : History}

theorem Play.length (p : Play d h S H) : H.length = h.length + S.card := by
  induction p with
  | done => simp
  | @step h S U i H _ hi hUS _ ih =>
    have hcard := card_erase_add_one (hUS hi)
    simp only [List.length_cons] at ih
    omega

theorem Play.legal (p : Play d h S H) (hS : S ⊆ V) (lh : Legal d V h) :
    Legal d V H := by
  induction p with
  | done => exact lh
  | @step h S U i H hd _ hUS _ ih =>
    apply ih ((erase_subset i S).trans hS)
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hm
    · exact ⟨hUS.trans hS, hd⟩
    · exact lh A hm

theorem Play.matched (p : Play d h S H) (hm : Matching h W) (hw : Disjoint S W) :
    Matching H (S ∪ W) := by
  induction p generalizing W with
  | done => simpa using hm
  | @step h S U i H _ hi hUS _ ih =>
    have his := hUS hi
    have hw' : Disjoint (S.erase i) (insert i W) := by
      rw [disjoint_left]
      intro j hj hj'
      rcases mem_insert.mp hj' with rfl | hjw
      · exact (mem_erase.mp hj).1 rfl
      · exact disjoint_left.mp hw (mem_erase.mp hj).2 hjw
    have hr := ih (.edge hm hi (disjoint_left.mp hw his)) hw'
    rw [union_insert, ← insert_union, insert_erase his] at hr
    exact hr

theorem Play.outside (p : Play d h S H) (hx : Feasible x) (i : ℕ) (hi : i ∉ S) :
    x H i = x h i := by
  induction p with
  | done => rfl
  | @step h S U j H _ _ hUS _ ih =>
    exact (ih (fun e => hi ((mem_erase.mp e).2))).trans
      (hx.stay h U i (fun e => hi (hUS e)))

theorem mass_start (hx : Feasible x) (S : Block) : mass x [] S = 0 := by
  simp [mass, hx.start]

theorem mass_le (hx : Feasible x) (h : History) (S : Block) :
    mass x h S ≤ S.card := by
  simpa [mass] using (sum_le_sum (s := S) (fun i _ => hx.hi h i))

theorem mass_union (x : Load) (h : History) (hu : Disjoint U S) :
    mass x h (U ∪ S) = mass x h U + mass x h S :=
  sum_union hu

theorem mass_stay (xo : ∀ i ∉ S, x H i = x h i) (hs : S ⊆ V) :
    mass x H V - mass x h V = mass x H S - mass x h S := by
  have split (k : History) : mass x k (V \ S) + mass x k S = mass x k V := by
    rw [← mass_union x k sdiff_disjoint, sdiff_union_of_subset hs]
  have same : mass x H (V \ S) = mass x h (V \ S) :=
    sum_congr rfl (fun i hi => xo i (mem_sdiff.mp hi).2)
  linarith [split h, split H]

theorem gain_total (hx : Feasible x) (h : History) (hU : U ⊆ V) :
    mass x (U :: h) V - mass x h V = gain x h U :=
  mass_stay (hx.stay h U) hU

noncomputable def ratio (d : ℕ) : ℝ := ((d : ℝ) - 1) / d
noncomputable def benchmark (d : ℕ) : ℝ := 1 - ratio d ^ d

theorem ratio_mul (hd : 2 ≤ d) : ratio d * (d : ℝ) = d - 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_mul_cancel₀ _ hd0.ne'

theorem ratio_bounds (hd : 2 ≤ d) : 1 / 2 ≤ ratio d ∧ ratio d < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold ratio
  exact ⟨(le_div_iff₀ hd0).mpr (by linarith), (div_lt_iff₀ hd0).mpr (by linarith)⟩

theorem ratio_pos (hd : 2 ≤ d) : 0 < ratio d := by linarith [(ratio_bounds hd).1]

end DegreeGap

namespace DegreeGap
open Finset

variable {x : Load} {d m : ℕ} {h k H : History} {S U T : Block}

/-- One complete layer of m groups starting from S. The real number q records
a guaranteed shortfall in the number of assignments made in this layer. -/
structure Layer (d : ℕ) (x : Load) (h : History) (S : Block) (m : ℕ) (q : ℝ)
    (k : History) (T : Block) : Prop where
  sub : T ⊆ S
  size : T.card = (d-1)*m
  outside : ∀ i ∉ S, x k i = x h i
  extend : ∀ R : Block, Disjoint S R → ∀ H, Play d k (T ∪ R) H → Play d h (S ∪ R) H
  total : mass x k S - mass x h S ≤ m - q
  retained : ratio d * mass x k S ≤ mass x k T

private theorem retirement (hd : 2 ≤ d) (x : Load) (h : History)
    (hsize : U.card = d) :
    ∃ i ∈ U, ratio d * mass x h U ≤ mass x h (U.erase i) := by
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := U.exists_min_image (x h) hne
  refine ⟨i, hi, ?_⟩
  have avg : (d : ℝ) * x h i ≤ mass x h U := by
    simpa [mass, hsize] using (sum_le_sum (s := U) hmin)
  have split : mass x h (U.erase i) + x h i = mass x h U :=
    sum_erase_add _ _ hi
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ dp
  linarith only [avg, congrArg (fun z : ℝ => z * mass x h U) (ratio_mul hd),
    congrArg (fun z : ℝ => (d : ℝ) * z) split]

private theorem prepend (hd : 2 ≤ d) (hx : Feasible x)
    (hUS : U ⊆ S) (hsize : U.card = d) {q : ℝ}
    (hq : gain x h U ≤ 1 - q)
    (tail : Layer d x (U :: h) (S \ U) m 0 k T) :
    ∃ A, Layer d x h S (m+1) q k A := by
  obtain ⟨i, hi, hn⟩ := retirement hd x (U :: h) hsize
  have htU : Disjoint T U := disjoint_left.mpr
    (fun _ he => (mem_sdiff.mp (tail.sub he)).2)
  have htE : Disjoint T (U.erase i) :=
    htU.mono_right (erase_subset i U)
  have unchanged (j : ℕ) (hju : j ∈ U) : x k j = x (U :: h) j :=
    tail.outside j (fun e => (mem_sdiff.mp e).2 hju)
  have keep (V : Block) (hv : V ⊆ U) : mass x k V = mass x (U :: h) V :=
    sum_congr rfl (fun j he => unchanged j (hv he))
  have split (l : History) : mass x l (S \ U) + mass x l U = mass x l S := by
    rw [← mass_union x l sdiff_disjoint, sdiff_union_of_subset hUS]
  have same : mass x (U :: h) (S \ U) = mass x h (S \ U) :=
    sum_congr rfl (fun j he => hx.stay h U j (mem_sdiff.mp he).2)
  refine ⟨T ∪ U.erase i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset (tail.sub.trans sdiff_subset) ((erase_subset i U).trans hUS)
  · rw [card_union_of_disjoint htE, tail.size, card_erase_of_mem hi, hsize, Nat.mul_succ]
  · intro j hj
    exact (tail.outside j (fun e => hj (mem_sdiff.mp e).1)).trans
      (hx.stay h U j (fun e => hj (hUS e)))
  · intro R hSR l pl
    apply Play.step (i := i) hsize.le hi (hUS.trans subset_union_left)
    have hiR : i ∉ R := disjoint_left.mp hSR (hUS hi)
    have hdis : Disjoint (S \ U) (U.erase i ∪ R) := by
      apply disjoint_left.mpr
      intro j hj hj'
      rcases mem_union.mp hj' with hj' | hj'
      · exact (mem_sdiff.mp hj).2 (mem_erase.mp hj').2
      · exact disjoint_left.mp hSR (mem_sdiff.mp hj).1 hj'
    have heq : S.erase i = (S \ U) ∪ U.erase i := by
      ext j
      simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hne, hj⟩
        by_cases hu : j ∈ U
        · exact Or.inr ⟨hne, hu⟩
        · exact Or.inl ⟨hj, hu⟩
      · rintro (⟨hj, hu⟩ | ⟨hne, hj⟩)
        · exact ⟨fun he => hu (he.symm ▸ hi), hj⟩
        · exact ⟨hne, hUS hj⟩
    have heq' : (S ∪ R).erase i = (S \ U) ∪ (U.erase i ∪ R) := by
      rw [← union_assoc, ← heq]
      ext j
      simp only [mem_erase, mem_union]
      constructor
      · rintro ⟨hne, hj | hj⟩
        · exact Or.inl ⟨hne, hj⟩
        · exact Or.inr hj
      · rintro (⟨hne, hj⟩ | hj)
        · exact ⟨hne, Or.inl hj⟩
        · exact ⟨fun e => hiR (e ▸ hj), Or.inr hj⟩
    rw [heq']
    apply tail.extend _ hdis
    rw [← union_assoc]
    exact pl
  · unfold gain at hq
    push_cast
    linarith only [tail.total, split k, split h, same, keep U (Subset.refl _), hq]
  · rw [mass_union x k htE, ← split k, mul_add, keep U (Subset.refl _),
      keep _ (erase_subset i U)]
    exact add_le_add tail.retained hn

theorem form_layer (hd : 2 ≤ d) (hx : Feasible x) (h : History)
    (hs : S.card = d * m) : ∃ k T, Layer d x h S m 0 k T := by
  induction m generalizing S h with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    refine ⟨h, ∅, Subset.refl _, by simp, fun _ _ => rfl, fun _ _ _ hp => hp, ?_, ?_⟩
    · simp
    · simp [mass]
  | succ m ih =>
    rw [Nat.mul_succ] at hs
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
    obtain ⟨k, T, ht⟩ := ih (U :: h) (S := S \ U)
      (by rw [card_sdiff_of_subset hu]; omega)
    exact ⟨k, prepend hd hx hu hc (by simpa using hx.budget h U) ht⟩

theorem prescribed_layer (hd : 2 ≤ d) (hx : Feasible x)
    (hs : S.card = d * m) (hu : U ⊆ S) (hc : U.card = d)
    {q : ℝ} (hq : gain x h U ≤ 1 - q) :
    ∃ k T, Layer d x h S m q k T := by
  cases m with
  | zero =>
    have hle := card_le_card hu
    simp only [Nat.mul_zero] at hs
    omega
  | succ m =>
    rw [Nat.mul_succ] at hs
    obtain ⟨k, T, ht⟩ := form_layer hd hx (U :: h) (S := S \ U) (m := m)
      (by rw [card_sdiff_of_subset hu]; omega)
    exact ⟨k, prepend hd hx hu hc hq ht⟩

theorem Layer.finish {q : ℝ} (l : Layer d x h S m q k T)
    (p : Play d k T H) : Play d h S H := by
  simpa using l.extend ∅ (by simp) H (by simpa using p)

theorem finish_singles (hd : 2 ≤ d) (h : History) (S : Block) :
    ∃ H, Play d h S H := by
  induction S using Finset.induction_on generalizing h with
  | empty => exact ⟨h, .done _⟩
  | @insert i S hi ih =>
    obtain ⟨H, hp⟩ := ih ({i} :: h)
    refine ⟨H, .step (U := {i}) (i := i) (by simp; omega) (by simp) (by simp) ?_⟩
    simpa [hi] using hp

end DegreeGap

namespace DegreeGap
open Finset
noncomputable section

variable {d m t b N : ℕ} {x : Load} {h k H : History} {S T : Block} {q : ℝ}

/-- A bound for the expected remaining gain from s active vertices of mass z. -/
def future (d t : ℕ) (s z : ℝ) := s - ratio d ^ t * (z + t * (s / d))

private theorem loss_coeff (hd : 2 ≤ d) (t : ℕ) :
    1 / (d : ℝ) ≤ 1 - ratio d ^ (t+1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : ratio d ^ t ≤ 1 := pow_le_one₀ (ratio_pos hd).le (ratio_bounds hd).2.le
  have hp : ratio d ^ (t+1) ≤ ratio d := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right h1 (ratio_pos hd).le
  have hi : 1 / (d : ℝ) = 1 - ratio d :=
    (div_eq_iff hd0.ne').mpr (by linarith [ratio_mul hd])
  linarith

private theorem step_identity (hd : 2 ≤ d) (t m : ℕ) (s s' z q : ℝ)
    (hs : s = d * (m : ℝ)) (hs' : s' = ratio d * s) :
    (1 - ratio d ^ (t+1)) * (m - q) +
        (s' - ratio d ^ t * (ratio d * z + t * (s' / d))) =
      future d (t+1) s z - (1 - ratio d ^ (t+1)) * q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsm : s / d = (m : ℝ) := (div_eq_iff hd0.ne').mpr (by rw [hs, mul_comm])
  have ha : s' = s - m := by
    rw [hs', hs, ← mul_assoc, ratio_mul hd]
    ring
  have hb : s' / d = ratio d * (m : ℝ) := by rw [hs', mul_div_assoc, hsm]
  unfold future
  rw [hsm, hb, ha, pow_succ]
  push_cast
  ring

private theorem Layer.combine (hd : 2 ≤ d) (hs : S.card = d * m)
    (l : Layer d x h S m q k T) :
    mass x k S - mass x h S + future d t T.card (mass x k T) ≤
      future d (t+1) S.card (mass x h S) - (1 - ratio d ^ (t+1)) * q := by
  have hs' : (S.card : ℝ) = d * (m : ℝ) := by exact_mod_cast hs
  have ht : (T.card : ℝ) = ratio d * S.card := by
    rw [hs', ← mul_assoc, ratio_mul hd, l.size, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  have hr := mul_le_mul_of_nonneg_left l.retained (pow_nonneg (ratio_pos hd).le t)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : 0 ≤ 1 - ratio d ^ (t+1) := (by positivity : (0:ℝ) ≤ 1 / d).trans
    (loss_coeff hd t)
  have hg := mul_le_mul_of_nonneg_left l.total hc
  rw [← step_identity hd t m S.card T.card (mass x h S) q hs' ht]
  unfold future
  rw [pow_succ] at hg ⊢
  linarith only [hr, hg]

theorem Layer.bound (hd : 2 ≤ d) (hx : Feasible x) (hs : S.card = d * m)
    (l : Layer d x h S m q k T) (p : Play d k T H)
    (next : mass x H T - mass x k T ≤ future d t T.card (mass x k T)) :
    mass x H S - mass x h S ≤
      future d (t+1) S.card (mass x h S) - (1 - ratio d ^ (t+1)) * q := by
  have transfer := mass_stay (p.outside hx) l.sub
  linarith only [transfer, next, l.combine (t := t) hd hs]

private theorem layer_size (hs : S.card = d ^ (t+1) * b) :
    S.card = d * (d ^ t * b) := by rw [hs, pow_succ', mul_assoc]

private theorem next_size (l : Layer d x h S (d ^ t * b) q k T) :
    T.card = d ^ t * ((d-1) * b) := by rw [l.size]; ring

theorem continuation (hd : 2 ≤ d) (hx : Feasible x) (h : History)
    (hs : S.card = d ^ t * b) :
    ∃ H, Play d h S H ∧ mass x H S - mass x h S ≤ future d t S.card (mass x h S) := by
  induction t generalizing h S b with
  | zero =>
    obtain ⟨H, hp⟩ := finish_singles hd h S
    refine ⟨H, hp, ?_⟩
    simp only [future, pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
    linarith only [mass_le hx H S]
  | succ t ih =>
    obtain ⟨k, T, l⟩ := form_layer hd hx h (layer_size hs)
    obtain ⟨H, p, hnext⟩ := ih k (next_size l)
    refine ⟨H, l.finish p, ?_⟩
    simpa using l.bound hd hx (layer_size hs) p hnext

def amplitude (N : ℕ) : ℝ := 1 / (((N : ℝ) + 1) * 2 ^ N)

theorem amplitude_pos (N : ℕ) : 0 < amplitude N := by unfold amplitude; positivity

theorem amplitude_le_one (N : ℕ) : amplitude N ≤ 1 := by
  have hw : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hd : 1 ≤ ((N : ℝ) + 1) * 2 ^ N :=
    one_le_mul_of_one_le_of_one_le (by simp) hw
  exact (div_le_self (by norm_num) hd)

/-- This is the only additional property required of an integral policy. -/
def Collision (x : Load) (d N : ℕ) : Prop :=
  ∀ (h : History) (A : Block), A.card ≤ N → (d : ℝ) ≤ mass x h A →
    ∃ U ⊆ A, U.card = d ∧ gain x h U ≤ 1 - amplitude N

theorem forced_layer (hd : 2 ≤ d) (hx : Feasible x) (coll : Collision x d N)
    (hs : S.card = d ^ (t+1) * b) (hn : S.card ≤ N) (hz : (d : ℝ) ≤ mass x h S) :
    ∃ H, Play d h S H ∧ mass x H S - mass x h S ≤
      future d (t+1) S.card (mass x h S) - amplitude N / d := by
  obtain ⟨U, hu, hc, hq⟩ := coll h S hn hz
  obtain ⟨k, T, l⟩ := prescribed_layer hd hx (layer_size hs) hu hc hq
  obtain ⟨H, hp, hb⟩ := continuation hd hx k (next_size l)
  refine ⟨H, l.finish hp, (l.bound hd hx (layer_size hs) hp hb).trans ?_⟩
  have hl := mul_le_mul_of_nonneg_right (loss_coeff hd t) (amplitude_pos N).le
  rw [div_mul_eq_mul_div, one_mul] at hl
  linarith only [hl]

def count (d : ℕ) := d ^ d * 4

theorem count_pos (hd : 2 ≤ d) : 0 < count d := by
  have : 0 < d := by omega
  unfold count
  positivity

private theorem start_formula (d : ℕ) (hd : 2 ≤ d) (s : ℝ) :
    future d d s 0 = benchmark d * s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold future benchmark
  rw [← mul_div_assoc, mul_comm (d : ℝ) s, mul_div_cancel_right₀ _ hd0.ne']
  ring

theorem basic_upper (hd : 2 ≤ d) (hx : Feasible x)
    (hs : S.card = count d) :
    ∃ H, Play d [] S H ∧ mass x H S ≤ benchmark d * S.card := by
  obtain ⟨H, hp, hb⟩ := continuation hd hx [] (t := d) (b := 4) hs
  rw [mass_start hx, sub_zero, start_formula d hd] at hb
  exact ⟨H, hp, hb⟩

private theorem strict_two (hd : 2 ≤ d) (hx : Feasible x) (coll : Collision x d N)
    (hs : S.card = d ^ (t+1+1) * b) (hn : S.card = N)
    (hm : 4 * d ≤ d ^ (t+1) * b) (hz : mass x h S = 0) :
    ∃ H, Play d h S H ∧ mass x H S ≤ future d (t+1+1) S.card 0 - amplitude N / d := by
  obtain ⟨k, T, l⟩ := form_layer hd hx h (layer_size hs)
  have hsmall := card_le_card l.sub
  have side : T.card ≤ N := by omega
  by_cases hlarge : (d : ℝ) ≤ mass x k T
  · obtain ⟨H, p, hb⟩ := forced_layer hd hx coll (next_size l) side hlarge
    have hsaved := l.combine (t := t+1) hd (layer_size hs)
    rw [mul_zero, sub_zero] at hsaved
    have tr := mass_stay (p.outside hx) l.sub
    rw [hz] at hsaved
    exact ⟨H, l.finish p, by linarith only [tr, hsaved, hb]⟩
  · have hm' : (4:ℝ)*d ≤ ↑(d ^ (t+1) * b) := by exact_mod_cast hm
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hn0 : 0 ≤ mass x k S := sum_nonneg fun i _ => hx.lo k i
    have hab : (1/2:ℝ) * mass x k S ≤ mass x k T :=
      (mul_le_mul_of_nonneg_right (ratio_bounds hd).1 hn0).trans l.retained
    have l' : Layer d x h S (d ^ (t+1) * b) (amplitude N) k T :=
      { l with total := by linarith only [hab, hm', hd', hlarge, hz, amplitude_le_one N] }
    obtain ⟨H, p, hb⟩ := continuation hd hx k (next_size l)
    have htot := l'.bound hd hx (layer_size hs) p hb
    rw [hz, sub_zero] at htot
    have hl := mul_le_mul_of_nonneg_right (loss_coeff hd (t+1)) (amplitude_pos N).le
    rw [div_mul_eq_mul_div, one_mul] at hl
    exact ⟨H, l.finish p, by linarith only [htot, hl]⟩

theorem strict_upper (hd : 2 ≤ d) (hx : Feasible x) (coll : Collision x d (count d))
    (hs : S.card = count d) :
    ∃ H, Play d [] S H ∧ mass x H S ≤ benchmark d * S.card - amplitude (count d) / d := by
  have hpow : d = d-2+1+1 := by omega
  have hs' : S.card = d ^ (d-2+1+1) * 4 := by
    simpa only [← hpow] using (show S.card = d ^ d * 4 from hs)
  have hm : 4*d ≤ d^(d-2+1)*4 := by
    have ha : 1 ≤ d ^ (d-2) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ, Nat.mul_comm 4 d]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right d ha)
  obtain ⟨H, p, hb⟩ := strict_two hd hx coll hs' hs hm (mass_start hx S)
  rw [← hpow, start_formula d hd] at hb
  exact ⟨H, p, hb⟩

end
end DegreeGap

/-! A distribution on used sets for each prefix and a joint law across each single
arrival. Couplings may vary arbitrarily with the prefix. In particular, no
independence of successive decisions, or of different labels, is required. -/

namespace DegreeGap
open Finset
noncomputable section

def Allowed (U B C : Block) : Prop :=
  B ⊆ C ∧ C \ B ⊆ U ∧ (C \ B).card ≤ 1

structure RandomPolicy (V : Block) where
  state : History → Block → ℝ
  move : History → Block → Block → Block → ℝ
  initial : ∀ B ∈ V.powerset, state [] B = if B = ∅ then 1 else 0
  nonneg : ∀ h B, B ∈ V.powerset → 0 ≤ state h B
  total : ∀ h, ∑ B ∈ V.powerset, state h B = 1
  joint : ∀ h U B C, B ∈ V.powerset → C ∈ V.powerset → 0 ≤ move h U B C
  row : ∀ h U B, B ∈ V.powerset → ∑ C ∈ V.powerset, move h U B C = state h B
  col : ∀ h U C, C ∈ V.powerset → ∑ B ∈ V.powerset, move h U B C = state (U :: h) C
  valid : ∀ h U B C, B ∈ V.powerset → C ∈ V.powerset →
    0 < move h U B C → Allowed U B C

namespace RandomPolicy
variable {V U B C : Block} (P : RandomPolicy V)

def avg (h : History) (f : Block → ℝ) := ∑ B ∈ V.powerset, P.state h B * f B

def load : Load := fun h i => P.avg h (fun B => if i ∈ B then 1 else 0)

private theorem avg_step (h : History) (U : Block) (f g : Block → ℝ)
    (bound : ∀ B C, Allowed U B C → f C ≤ g B) : P.avg (U :: h) f ≤ P.avg h g := by
  calc
    _ = ∑ C ∈ V.powerset, ∑ B ∈ V.powerset, P.move h U B C * f C := by
      apply sum_congr rfl
      intro C hc
      rw [← sum_mul, P.col h U C hc]
    _ = ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, P.move h U B C * f C := sum_comm
    _ ≤ ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, P.move h U B C * g B := by
      apply sum_le_sum
      intro B hb
      apply sum_le_sum
      intro C hc
      rcases (P.joint h U B C hb hc).eq_or_lt with he | hp
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (bound B C (P.valid h U B C hb hc hp)) hp.le
    _ = _ := by
      apply sum_congr rfl
      intro B hb
      rw [← sum_mul, P.row h U B hb]

theorem mass_eq (h : History) (A : Block) :
    mass P.load h A = P.avg h (fun B => ((A ∩ B).card : ℝ)) := by
  unfold mass load avg
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← mul_sum]
  have he : A.filter (· ∈ B) = A ∩ B := by ext; simp
  rw [← sum_filter, he]
  simp

private theorem card_change (h : Allowed U B C) :
    ((U ∩ C).card : ℝ) ≤ (U ∩ B).card + (1 : ℝ) := by
  have he : U ∩ C ⊆ (U ∩ B) ∪ (C \ B) := by
    intro i hi
    obtain ⟨hu, hc⟩ := mem_inter.mp hi
    by_cases hb : i ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hu, hb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, hb⟩)
  have hr := (card_le_card he).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left h.2.2 (U ∩ B).card))
  exact_mod_cast hr

private theorem used_mono (h : History) (W : Block) (i : ℕ) :
    P.load h i ≤ P.load (W :: h) i := by
  let g : Block → ℝ := fun B => if i ∈ B then 1 else 0
  have hg := P.avg_step h W (fun C => -g C) (fun B => -g B) (by
    intro B C hm
    by_cases hi : i ∈ B
    · simp [g, hi, hm.1 hi]
    · simp [g, hi]; split <;> norm_num)
  simp only [avg, mul_neg, sum_neg_distrib, neg_le_neg_iff] at hg
  exact hg

theorem feasible : Feasible P.load := by
  constructor
  · intro i
    unfold load avg
    refine sum_eq_zero (fun B hb => ?_)
    rw [P.initial B hb]
    split
    · subst B
      simp
    · simp
  · intro h i
    apply sum_nonneg
    intro B hb
    exact mul_nonneg (P.nonneg h B hb) (by by_cases e : i ∈ B <;> simp [e])
  · intro h i
    change (∑ B ∈ V.powerset, P.state h B * (if i ∈ B then 1 else 0)) ≤ 1
    apply le_trans _ (P.total h).le
    apply sum_le_sum
    intro B hb
    exact mul_le_of_le_one_right (P.nonneg h B hb) (by split <;> norm_num)
  · exact P.used_mono
  · intro h W i hi
    apply le_antisymm
    · apply P.avg_step
      intro B C hm
      have heq : i ∈ C ↔ i ∈ B :=
        ⟨fun hc => by
          by_contra hn
          exact hi (hm.2.1 (mem_sdiff.mpr ⟨hc, hn⟩)), fun hb => hm.1 hb⟩
      simp only [heq, le_refl]
    · exact P.used_mono h W i
  · intro h W
    unfold gain
    rw [P.mass_eq, P.mass_eq, sub_le_iff_le_add']
    have hb := P.avg_step h W (fun C => ((W ∩ C).card : ℝ))
      (fun B => ((W ∩ B).card : ℝ) + 1) (fun _ _ hm => card_change hm)
    simpa only [avg, mul_add, mul_one, sum_add_distrib, P.total] using hb

private theorem missed (h : History) (W : Block) (hw : W ∈ V.powerset) (hu : U ⊆ W) :
    gain P.load h U ≤ 1 - P.state h W := by
  have hb := P.avg_step h U (fun C => ((U ∩ C).card : ℝ))
    (fun B => ((U ∩ B).card : ℝ) + 1 - (if B = W then 1 else 0)) (by
      intro B C hm
      by_cases he : B = W
      · subst B
        rw [ite_eq_left rfl, add_sub_cancel_right, inter_eq_left.mpr hu]
        exact_mod_cast card_le_card (inter_subset_left : U ∩ C ⊆ U)
      · rw [ite_eq_right he, sub_zero]
        exact card_change hm)
  simp only [avg, mul_sub, mul_add, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_add_distrib, P.total, sum_ite_eq', ite_eq_left hw] at hb
  unfold gain
  rw [P.mass_eq, P.mass_eq]
  unfold avg
  linarith only [hb]

theorem collision {d : ℕ} (hd : 2 ≤ d) : Collision P.load d V.card := by
  intro h A _ hz
  obtain ⟨W, hw, hcard, hbig⟩ : ∃ W ∈ V.powerset, d ≤ (A ∩ W).card ∧
      amplitude V.card ≤ P.state h W := by
    by_contra hno
    have hi : ∀ B ∈ V.powerset, P.state h B * ((A ∩ B).card : ℝ) ≤
        P.state h B * (d - 1 : ℝ) + amplitude V.card * V.card := by
      intro B hb
      by_cases hsmall : (A ∩ B).card < d
      · have he : ((A ∩ B).card : ℝ) + 1 ≤ d := by exact_mod_cast hsmall
        have hr := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr he) (P.nonneg h B hb)
        exact hr.trans (le_add_of_nonneg_right
          (mul_nonneg (amplitude_pos _).le (Nat.cast_nonneg _)))
      · have hlow : P.state h B < amplitude V.card :=
          lt_of_not_ge (fun hh => hno ⟨B,hb,le_of_not_gt hsmall,hh⟩)
        have hsub : ((A ∩ B).card : ℝ) ≤ V.card := by
          exact_mod_cast card_le_card (inter_subset_right.trans (mem_powerset.mp hb))
        have h1 : 0 ≤ P.state h B * (d - 1 : ℝ) := by
          have hd1 : 1 ≤ d := by omega
          exact mul_nonneg (P.nonneg h B hb) (sub_nonneg.mpr (by exact_mod_cast hd1))
        exact (mul_le_mul hlow.le hsub (Nat.cast_nonneg _) (amplitude_pos _).le).trans
          (le_add_of_nonneg_left h1)
    have hall := sum_le_sum hi
    rw [sum_add_distrib, ← sum_mul, P.total, one_mul, sum_const, nsmul_eq_mul, card_powerset]
      at hall
    rw [P.mass_eq] at hz
    unfold avg at hz
    have hlt : ((2 ^ V.card : ℕ) : ℝ) * (amplitude V.card * V.card) < 1 := by
      unfold amplitude
      push_cast
      have hp : 0 < (2:ℝ) ^ V.card := by positivity
      field_simp
      linarith
    linarith only [hz, hall, hlt]
  obtain ⟨U, hu, hc⟩ := exists_subset_card_eq hcard
  exact ⟨U, hu.trans inter_subset_left, hc,
    (P.missed h W hw (hu.trans inter_subset_right)).trans (by linarith only [hbig])⟩

end RandomPolicy
end
end DegreeGap

/-! Supporting lines for the piecewise affine dual value.
The index k is counted backwards from the segment touching one. -/

namespace DegreeGap
open Finset
noncomputable section

def line (d k : ℕ) (x : ℝ) := ratio d ^ k * (x + k / (d : ℝ))

private theorem peak_exists (d : ℕ) (x : ℝ) :
    ∃ k ∈ range (d + 1), ∀ j ∈ range (d + 1), line d j x ≤ line d k x :=
  exists_max_image _ (fun j => line d j x) (by simp)

def height (d : ℕ) (x : ℝ) := line d (Classical.choose (peak_exists d x)) x
def price (d : ℕ) (x : ℝ) := height d x - ratio d ^ d

variable {d k : ℕ} {x y : ℝ}

private theorem dominates (hk : k ≤ d) (x : ℝ) : line d k x ≤ height d x :=
  (Classical.choose_spec (peak_exists d x)).2 _ (mem_range.mpr (by omega))

private theorem increment (hd : 2 ≤ d) (k : ℕ) (x : ℝ) :
    (d : ℝ) * (line d k x - line d (k+1) x) + ratio d ^ (k+1) = line d k x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold line
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  generalize ratio d ^ k = r
  unfold ratio
  field_simp
  ring

private theorem line_zero (hd : 2 ≤ d) (hk : k < d) :
    line d k 0 ≤ line d (k+1) 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk' : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk
  have hs : line d k 0 ≤ ratio d ^ (k+1) := by
    rw [line, pow_succ, zero_add]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos hd).le _)
    exact (div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ d - 1) hd0.le)
  apply le_of_mul_le_mul_left _ hd0
  linarith only [hs, increment hd k 0]

private theorem line_one (hd : 2 ≤ d) (k : ℕ) :
    line d (k+1) 1 ≤ line d k 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : ratio d ^ (k+1) ≤ line d k 1 := by
    rw [line, pow_succ]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos hd).le _)
    exact (ratio_bounds hd).2.le.trans (le_add_of_nonneg_right (by positivity))
  apply le_of_mul_le_mul_left _ hd0
  linarith only [hs, increment hd k 1]

private theorem peak (hd : 2 ≤ d) (hx : 0 ≤ x) :
    ∃ k < d, height d x = line d k x := by
  let j := Classical.choose (peak_exists d x)
  have hj : j ≤ d := Nat.lt_succ_iff.mp
    (mem_range.mp (Classical.choose_spec (peak_exists d x)).1)
  rcases hj.eq_or_lt with he | hl
  · refine ⟨d-1, by omega, le_antisymm ?_ (dominates (by omega) x)⟩
    change line d j x ≤ _
    rw [he]
    have heq : line d (d-1) 0 = line d d 0 := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hp : ratio d ^ d = ratio d ^ (d-1) * ratio d := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [line, line, zero_add, zero_add, div_self hd0.ne', mul_one, hp,
        Nat.cast_sub (by omega), Nat.cast_one]
      rfl
    have hs : ratio d ^ d ≤ ratio d ^ (d-1) := by
      have hp := mul_le_of_le_one_right (pow_nonneg (ratio_pos hd).le (d-1))
        (ratio_bounds hd).2.le
      rwa [← pow_succ, Nat.sub_add_cancel (by omega)] at hp
    unfold line at heq ⊢
    linarith only [heq, mul_le_mul_of_nonneg_right hs hx]
  · exact ⟨j, hl, rfl⟩

theorem price_zero (hd : 2 ≤ d) : price d 0 = 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hb : line d d 0 = ratio d ^ d := by simp [line, div_self hd0.ne']
  have hh : height d 0 = line d d 0 := by
    refine le_antisymm ?_ (dominates le_rfl _)
    obtain ⟨k, hk, he⟩ := peak hd (le_refl (0 : ℝ))
    rw [he]
    have step (j : ℕ) (hkj : k ≤ j) (hj : j ≤ d) : line d k 0 ≤ line d j 0 := by
      induction j, hkj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (line_zero hd (by omega))
    exact step d hk.le le_rfl
  rw [price, hh, hb, sub_self]

theorem price_one (hd : 2 ≤ d) : price d 1 = benchmark d := by
  have hb (k : ℕ) : line d k 1 ≤ 1 := by
    induction k with
    | zero => simp [line]
    | succ k ih => exact (line_one hd k).trans ih
  have hh : height d 1 = 1 := by
    refine le_antisymm (hb _) ?_
    simpa [line] using (dominates (Nat.zero_le d) 1)
  rw [price, hh, benchmark]

theorem price_mono (hd : 2 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    price d x ≤ price d y := by
  obtain ⟨k, hk, he⟩ := peak hd hx
  unfold price
  rw [he]
  suffices h : line d k x ≤ height d y by linarith
  apply le_trans _ (dominates hk.le y)
  exact mul_le_mul_of_nonneg_left (add_le_add_left hxy _) (pow_nonneg (ratio_pos hd).le _)

theorem price_lip (hd : 2 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    price d y - price d x ≤ y - x := by
  obtain ⟨k, hk, he⟩ := peak hd (hx.trans hxy)
  have hs : ratio d ^ k ≤ 1 := pow_le_one₀ (ratio_pos hd).le (ratio_bounds hd).2.le
  have hsl := mul_le_of_le_one_left (sub_nonneg.mpr hxy) hs
  have hd' := dominates hk.le x
  unfold price
  rw [he]
  unfold line at hd' ⊢
  linarith only [hd', hsl]

/-- One affine upper bound on all price increases at the chosen water level. -/
theorem price_support (hd : 2 ≤ d) {z : ℝ} (hz : 0 ≤ z) :
    ∃ r c : ℝ, 0 ≤ r ∧ 0 ≤ c ∧ d * c + r = price d z + ratio d ^ d ∧
      ∀ x : ℝ, price d (max x z) - price d x ≤ c + r * (max x z - x) := by
  obtain ⟨k, hk, he⟩ := peak hd hz
  have hdom := dominates (show k+1 ≤ d by omega) z
  rw [he] at hdom
  refine ⟨ratio d ^ (k+1), line d k z - line d (k+1) z,
    pow_nonneg (ratio_pos hd).le _, sub_nonneg.mpr hdom, ?_, ?_⟩
  · rw [price, he, sub_add_cancel, increment hd]
  · intro y
    rcases le_total y z with h | h
    · rw [max_eq_right h, price, price, he]
      have hdy := dominates (show k+1 ≤ d by omega) y
      unfold line at hdy ⊢
      linarith only [hdy]
    · rw [max_eq_left h, sub_self, sub_self, mul_zero, add_zero]
      exact sub_nonneg.mpr hdom

end
end DegreeGap

/-! Exact water filling from finitely many candidate levels. -/
namespace DegreeGap
open Finset
noncomputable section

abbrev Amounts := ℕ → ℝ

def quote (x : Amounts) (B : Block) : ℝ :=
  if B = ∅ then 1 else (1 + ∑ i ∈ B, x i) / B.card

def level (x : Amounts) (U : Block) : ℝ :=
  let choices := U.powerset.image (quote x)
  (insert (1 : ℝ) choices).min' (insert_nonempty 1 _)

def filled (x : Amounts) (U : Block) (i : ℕ) : ℝ :=
  if i ∈ U then max (x i) (level x U) else x i

def filledGain (x : Amounts) (U : Block) :=
  ∑ i ∈ U, (filled x U i - x i)

def balance : Load
  | [], _ => 0
  | U :: h, i => filled (balance h) U i

variable {x : Amounts} {U A B V : Block} {d : ℕ}

theorem level_le_one (x : Amounts) (U : Block) : level x U ≤ 1 :=
  min'_le _ _ (mem_insert_self _ _)

theorem level_nonneg (hx : ∀ i, 0 ≤ x i) (U : Block) : 0 ≤ level x U := by
  have hm : level x U ∈ insert (1:ℝ) (U.powerset.image (quote x)) := min'_mem _ _
  rcases mem_insert.mp hm with h | he
  · rw [h]; norm_num
  obtain ⟨B, _, heq⟩ := mem_image.mp he
  rw [← heq]
  unfold quote
  split
  · exact zero_le_one
  exact div_nonneg (add_nonneg zero_le_one (sum_nonneg (fun i _ => hx i))) (Nat.cast_nonneg _)

theorem filled_mono (x : Amounts) (U : Block) (i : ℕ) : x i ≤ filled x U i := by
  unfold filled
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem filled_budget (x : Amounts) (U : Block) : filledGain x U ≤ 1 := by
  let B := U.filter (fun i => x i < level x U)
  have hB : B ⊆ U := filter_subset _ _
  have heq : filledGain x U = ∑ i ∈ B, (level x U - x i) := by
    unfold filledGain
    calc
      _ = ∑ i ∈ B, (filled x U i - x i) := by
        symm
        apply sum_subset hB
        intro i hu hn
        have hi : level x U ≤ x i :=
          le_of_not_gt (fun hl => hn (mem_filter.mpr ⟨hu, hl⟩))
        simp [filled, hu, max_eq_left hi]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        simp only [filled, ite_eq_left (hB hi), max_eq_right (mem_filter.mp hi).2.le]
  rw [heq]
  rcases B.eq_empty_or_nonempty with hb | hb
  · simp [hb]
  have hle : level x U ≤ quote x B :=
    min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨B, mem_powerset.mpr hB, rfl⟩))
  have hpos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr hb
  rw [quote, ite_eq_right hb.ne_empty] at hle
  have hh := (le_div_iff₀ hpos).mp hle
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith only [hh]

theorem filled_full (x : Amounts) (U : Block) (hl : level x U < 1) :
    filledGain x U = 1 := by
  have hm : level x U ∈ insert (1:ℝ) (U.powerset.image (quote x)) := min'_mem _ _
  obtain ⟨B, hb, heq⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hl.ne)
  have hB := mem_powerset.mp hb
  have hne : B ≠ ∅ := by
    intro h
    subst B
    simp [quote] at heq
    linarith only [hl,heq]
  have hpos : (0:ℝ) < B.card := by
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  rw [quote, ite_eq_right hne] at heq
  have hh := (div_eq_iff hpos.ne').mp heq
  refine le_antisymm (filled_budget x U) ?_
  calc
    (1 : ℝ) = ∑ i ∈ B, (level x U - x i) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      linarith only [hh]
    _ ≤ ∑ i ∈ B, (filled x U i - x i) := by
      apply sum_le_sum
      intro i hi
      rw [filled, ite_eq_left (hB hi)]
      exact sub_le_sub (le_max_right _ _) le_rfl
    _ ≤ filledGain x U := sum_le_sum_of_subset_of_nonneg hB
      (fun i _ _ => sub_nonneg.mpr (filled_mono x U i))

theorem balance_gain (h : History) (U : Block) : gain balance h U = filledGain (balance h) U := by
  rw [gain, mass, mass, ← sum_sub_distrib]
  rfl

theorem balance_feasible : Feasible balance := by
  constructor
  · intro i
    rfl
  · intro h i
    induction h with
    | nil => exact le_rfl
    | cons U h ih => exact ih.trans (filled_mono (balance h) U i)
  · intro h i
    induction h with
    | nil => exact zero_le_one
    | cons U h ih =>
      change filled (balance h) U i ≤ 1
      unfold filled
      split
      · exact max_le ih (level_le_one _ _)
      · exact ih
  · intro h U i
    exact filled_mono (balance h) U i
  · intro h U i hi
    exact ite_eq_right hi
  · intro h U
    rw [balance_gain]
    exact filled_budget _ _

end
end DegreeGap

namespace DegreeGap
open Finset
noncomputable section

def dual (d : ℕ) : Load := fun h i => price d (balance h i)

variable {d : ℕ} {U V W : Block} {h : History}

private theorem dual_change (d : ℕ) (h : History) (hu : U ⊆ V) :
    mass (dual d) (U :: h) V - mass (dual d) h V = gain (dual d) h U := by
  apply mass_stay _ hu
  intro i hi
  simp only [dual, balance_feasible.stay h U i hi]

private theorem dual_mono (hd : 2 ≤ d) (h : History) (U V : Block) :
    mass (dual d) h V ≤ mass (dual d) (U :: h) V := by
  exact sum_le_sum fun i _ =>
    price_mono hd (balance_feasible.lo h i) (balance_feasible.mono h U i)

private theorem dual_lip (hd : 2 ≤ d) (h : History) (U : Block) :
    gain (dual d) h U ≤ gain balance h U := by
  unfold gain mass
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i _ =>
    price_lip hd (balance_feasible.lo h i) (balance_feasible.mono h U i)

/-- The current surplus covers every incident edge, using the offline price
at the end of the step even for neighbors whose old load was already high. -/
private theorem edge_credit (hd : 2 ≤ d) (h : History) (hs : U.card ≤ d)
    {i : ℕ} (hi : i ∈ U) :
    benchmark d ≤ gain balance h U - gain (dual d) h U + dual d (U :: h) i := by
  let z := level (balance h) U
  have hz : 0 ≤ z := level_nonneg (balance_feasible.lo h) U
  have hi' : z ≤ balance (U :: h) i := by
    change z ≤ filled (balance h) U i
    rw [filled, ite_eq_left hi]
    exact le_max_right _ _
  have hpi : price d z ≤ dual d (U :: h) i := price_mono hd hz hi'
  rcases (level_le_one (balance h) U).eq_or_lt with hl | hl
  · change z = 1 at hl
    rw [hl, price_one hd] at hpi
    linarith only [dual_lip hd h U, hpi]
  obtain ⟨r, c, _, hc, he, ha⟩ := price_support hd hz
  have hg : gain balance h U = 1 := (balance_gain h U).trans (filled_full _ _ hl)
  have hb : gain (dual d) h U ≤ U.card * c + r * gain balance h U := by
    unfold gain mass
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← nsmul_eq_mul, ← sum_const,
      ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    change price d (filled (balance h) U j) - price d (balance h j) ≤
      c + r * (filled (balance h) U j - balance h j)
    rw [filled, ite_eq_left hj]
    exact ha _
  rw [hg, mul_one] at hb
  have hs' : (U.card : ℝ) ≤ d := by exact_mod_cast hs
  unfold benchmark
  linarith only [hpi, he, hg, hb, mul_le_mul_of_nonneg_right hs' hc]

private theorem dual_invariant (hd : 2 ≤ d) (hm : Matching h W)
    (hl : Legal d V h) :
    benchmark d * W.card + mass (dual d) h V ≤ mass balance h V + mass (dual d) h W := by
  induction hm with
  | nil =>
    simp [mass, dual, balance, price_zero hd]
  | @skip h W U _ ih =>
    have hu := (hl U (List.mem_cons_self ..)).1
    have hprev := ih (fun B hb => hl B (List.mem_cons_of_mem U hb))
    linarith only [hprev, dual_change d h hu, gain_total balance_feasible h hu,
      dual_lip hd h U, dual_mono hd h U W]
  | @edge h W U i _ hi hni ih =>
    obtain ⟨hu, hs⟩ := hl U (List.mem_cons_self ..)
    have hprev := ih (fun B hb => hl B (List.mem_cons_of_mem U hb))
    have he : mass (dual d) (U :: h) (insert i W) =
        dual d (U :: h) i + mass (dual d) (U :: h) W := sum_insert hni
    rw [card_insert_of_notMem hni, he, Nat.cast_add, Nat.cast_one]
    linarith only [hprev, dual_change d h hu, gain_total balance_feasible h hu,
      edge_credit hd h hs hi, dual_mono hd h U W]

theorem fractional_guarantee (hd : 2 ≤ d) : Competitive d balance (benchmark d) := by
  intro V h W hl hm
  have hs : W ⊆ V := by
    induction hm with
    | nil => exact empty_subset _
    | @skip h W U _ ih => exact ih (fun B hb => hl B (List.mem_cons_of_mem U hb))
    | @edge h W U i _ hi _ ih =>
      exact insert_subset ((hl U (List.mem_cons_self ..)).1 hi)
        (ih (fun B hb => hl B (List.mem_cons_of_mem U hb)))
  have hmon : mass (dual d) h W ≤ mass (dual d) h V := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro i _ _
    have hg := price_mono hd le_rfl (balance_feasible.lo h i)
    rwa [price_zero hd] at hg
  linarith only [dual_invariant hd hm hl, hmon]

end
end DegreeGap

namespace DegreeGap
open Finset
noncomputable section

/-- A ratio guarantee may be implemented by a different policy for each
known offline set and input length. The policy must work for all streams of
that length and every offline comparison matching. -/
def Guarantee (d : ℕ) (V : Block) (n : ℕ) (x : Load) (c : ℝ) : Prop :=
  ∀ (h : History) W, h.length = n → Legal d V h → Matching h W → c * W.card ≤ mass x h V

def Fractional (d : ℕ) : Set ℝ := {c | ∀ (V : Block) (n : ℕ),
  ∃ x : Load, Feasible x ∧ Guarantee d V n x c}

def Integral (d : ℕ) : Set ℝ := {c | ∀ (V : Block) (n : ℕ),
  ∃ P : RandomPolicy V, Guarantee d V n P.load c}

def gap (d : ℕ) := amplitude (count d) / d / count d

variable {d : ℕ} {V : Block} {h : History}

private theorem play_complete (hp : Play d [] V h) :
    h.length = V.card ∧ Legal d V h ∧ Matching h V := by
  refine ⟨by simpa using hp.length, hp.legal (Subset.refl _) (by simp [Legal]), ?_⟩
  simpa using hp.matched .nil (by simp)

theorem integral_obstruction (hd : 2 ≤ d) (hv : V.card = count d) (P : RandomPolicy V) :
    ∃ h, h.length = V.card ∧ Legal d V h ∧ Matching h V ∧
      mass P.load h V ≤ (benchmark d - gap d) * V.card := by
  have hc := P.collision hd
  rw [hv] at hc
  obtain ⟨h, hp, hb⟩ := strict_upper hd P.feasible hc hv
  obtain ⟨hl, hl', hm⟩ := play_complete hp
  refine ⟨h, hl, hl', hm, ?_⟩
  have pos : (0 : ℝ) < count d := by exact_mod_cast count_pos hd
  rw [sub_mul, gap, hv, div_mul_cancel₀ _ pos.ne']
  rwa [hv] at hb

theorem fractional_optimum (hd : 2 ≤ d) : IsGreatest (Fractional d) (benchmark d) := by
  constructor
  · intro V n
    exact ⟨balance, balance_feasible, fun h W _ => fractional_guarantee hd V h W⟩
  · intro c hc
    let V := range (count d)
    have hv : V.card = count d := card_range _
    obtain ⟨x,hx,ha⟩ := hc V V.card
    obtain ⟨h,hp,hb⟩ := basic_upper hd hx hv
    obtain ⟨hl,hl',hm⟩ := play_complete hp
    have pos : (0 : ℝ) < V.card := by rw [hv]; exact_mod_cast count_pos hd
    exact le_of_mul_le_mul_right ((ha h V hl hl' hm).trans hb) pos

private def idle (V : Block) : RandomPolicy V where
  state _ B := if B = ∅ then 1 else 0
  move _ _ B C := if B = ∅ ∧ C = ∅ then 1 else 0
  initial := by intros; rfl
  nonneg := by intros; split <;> norm_num
  total := by intro h; simp
  joint := by intros; split <;> norm_num
  row := by
    intro h U B _
    by_cases he : B = ∅ <;> simp [he]
  col := by
    intro h U C _
    by_cases he : C = ∅ <;> simp [he]
  valid := by
    intro h U B C _ _ hm
    split at hm
    · rename_i he
      simp [Allowed, he.1, he.2]
    · simp at hm

private theorem integral_nonempty (d : ℕ) : (Integral d).Nonempty := by
  refine ⟨0, fun V n => ⟨idle V, ?_⟩⟩
  intro h W _ _ _
  rw [zero_mul]
  exact sum_nonneg (fun i _ => (idle V).feasible.lo h i)

theorem integral_bound (hd : 2 ≤ d) :
    sSup (Integral d) ≤ benchmark d - gap d := by
  apply csSup_le (integral_nonempty d)
  intro c hc
  let V := range (count d)
  have hv : V.card = count d := card_range _
  obtain ⟨P, ha⟩ := hc V V.card
  obtain ⟨h, hl, hl', hm, hb⟩ := integral_obstruction hd hv P
  have pos : (0 : ℝ) < V.card := by rw [hv]; exact_mod_cast count_pos hd
  exact le_of_mul_le_mul_right ((ha h V hl hl' hm).trans hb) pos

theorem uniform_fractional (hd : 2 ≤ d) :
    ∃ x, Feasible x ∧ Competitive d x (benchmark d) :=
  ⟨balance, balance_feasible, fractional_guarantee hd⟩

theorem gap_pos (hd : 2 ≤ d) : 0 < gap d := by
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pos : (0 : ℝ) < count d := by exact_mod_cast count_pos hd
  exact div_pos (div_pos (amplitude_pos _) dp) pos

theorem gap_formula (d : ℕ) :
    let N := 4 * d ^ d
    gap d = 1 / ((((N : ℝ) + 1) * 2 ^ N) * d * N) := by
  dsimp only [gap, amplitude, count]
  rw [Nat.mul_comm 4, div_div, div_div, mul_assoc _ (d : ℝ)]

/-- The strict separation conjectured in Section 6 of Bhangale, Chakraborty
and Harsha, for every finite bound d ≥ 2 on arriving degrees. -/
theorem degree_gap (d : ℕ) (hd : 2 ≤ d) :
    sSup (Integral d) < sSup (Fractional d) ∧
    sSup (Fractional d) = 1 - (((d : ℝ) - 1) / d) ^ d := by
  have hg := gap_pos hd
  have hf := (fractional_optimum hd).csSup_eq
  exact ⟨(integral_bound hd).trans_lt (by rw [hf]; linarith only [hg]), hf⟩

end
end DegreeGap
