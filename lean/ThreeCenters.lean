import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace ThreeCenters

def rad (i : ℕ) := 60 + i
def phase (p i : ℕ) := rad i + 2 * ((p + 4 - i % 4) % 4)
def special (j i : ℕ) := if i < j then rad j + 7 else if i = j then rad j else rad i + 6
def core (p i : ℕ) := phase p i + if p = 3 then 10 else 0
def helper (p d i : ℕ) := phase p (max i d)

theorem phase_next_iff {p i : ℕ} (hp : p < 4) :
    phase p (i + 1) < phase p i ↔ p ≠ i % 4 := by
  unfold phase rad
  omega

theorem first_phase_later {i k : ℕ} (hik : i < k) :
    phase (i % 4) i < phase (i % 4) k := by
  unfold phase rad
  omega

private theorem erased_card (i : ℕ) :
    ((Finset.range 4).erase (i % 4)).card = 3 := by
  have hm : i % 4 ∈ Finset.range 4 := Finset.mem_range.mpr (Nat.mod_lt i (by decide))
  rw [Finset.card_erase_of_mem hm, Finset.card_range]

theorem phase_next_count (i : ℕ) :
    ((Finset.range 4).filter fun p => phase p (i + 1) < phase p i).card = 3 := by
  have he : ((Finset.range 4).filter fun p => phase p (i + 1) < phase p i) =
      (Finset.range 4).erase (i % 4) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_erase, and_comm]
    by_cases hp : p < 4
    · rw [phase_next_iff hp]
    · simp [Finset.mem_range, hp]
  rw [he, erased_card]

theorem phase_later_count {i k : ℕ} (hik : i < k) :
    ((Finset.range 4).filter fun p => phase p k < phase p i).card ≤ 3 := by
  rw [← erased_card i]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_erase.mpr ⟨?_, hm⟩
  intro he
  subst p
  exact (first_phase_later hik).asymm hl

theorem helper_earlier {p d i : ℕ} (hi : i < d) :
    helper p d i = helper p d d := by
  simp [helper, max_eq_right hi.le]

theorem first_helper_later {d a i : ℕ} (hd : d ≤ a) (hi : a < i) :
    helper (a % 4) d a < helper (a % 4) d i := by
  simpa only [helper, max_eq_left hd, max_eq_left (hd.trans hi.le)] using first_phase_later hi

theorem special_prefers_iff {j i : ℕ} (hj : 0 < j) :
    special j i < special j (j - 1) ↔ i = j := by
  unfold special rad
  split_ifs <;> omega

private theorem phase_bound (p i : ℕ) : phase p i ≤ rad i + 6 := by
  unfold phase
  omega

theorem core_capture_iff {p j : ℕ} (hp : p < 4) :
    core p j ≤ rad j + 6 ↔ p = 0 ∨ p = 1 ∨ p = 2 := by
  have hb := phase_bound p j
  unfold core
  split
  · unfold phase
    omega
  · omega

theorem predecessor_misses_core (j : ℕ) :
    rad j + 6 < core 3 (j - 1) := by
  unfold core phase rad
  split_ifs <;> omega

theorem helper_capture {d j : ℕ} (p : ℕ) (hd : d ≤ j) :
    helper p d j ≤ rad j + 6 := by
  simpa only [helper, max_eq_left hd] using phase_bound p j

theorem special_capture {i j : ℕ} (hi : i ≤ j) :
    special i j ≤ rad j + 6 := by
  unfold special rad
  split_ifs <;> omega

theorem predecessor_misses_special {j : ℕ} (hj : 0 < j) :
    rad j + 6 < special j (j - 1) := by
  unfold special
  split_ifs <;> omega

#print axioms phase_next_iff
#print axioms first_phase_later
#print axioms phase_next_count
#print axioms phase_later_count
#print axioms helper_earlier
#print axioms first_helper_later
#print axioms special_prefers_iff
#print axioms core_capture_iff
#print axioms predecessor_misses_core
#print axioms helper_capture
#print axioms special_capture
#print axioms predecessor_misses_special

end ThreeCenters
end

/-! Retention in a fixed pool of candidate sites. Voter indices distinguish
different voters even when they have identical distances. -/

noncomputable section
namespace ThreeCenters

variable {I X : Type*} {d : I → X → ℕ} {q R : ℕ}
  {T D O : Finset X} {U W : Finset I} {y : X}

/-- The voters in the current population reached by a site at a given radius. -/
def captureBall (d : I → X → ℕ) (W : Finset I) (a : X) (s : ℕ) : Finset I :=
  W.filter fun i => d i a ≤ s

variable [DecidableEq X]

/-- The quota and pool stay fixed. The open set grows and the remaining
population shrinks. Captures may use any portion of the reached voters.
Only a first opening requires quota, and only omitted sites need to be
checked at strictly smaller radii. -/
inductive GCTrace (d : I → X → ℕ) (q : ℕ) (T D : Finset X) :
    Finset X → Finset I → Prop where
  | stop {O : Finset X} {W : Finset I} (small : W.card < q) : GCTrace d q T D O W
  | capture {O : Finset X} {W L : Finset I} {a : X} {s : ℕ}
      (pool : a ∈ T) (kept : a ∈ D)
      (remaining : L ⊆ W) (taken : ∀ i ∈ W, i ∉ L → d i a ≤ s)
      (opening : a ∉ O → q ≤ (captureBall d W a s).card)
      (earlier : ∀ z ∈ T, z ∉ D → ∀ t < s, (captureBall d W z t).card < q)
      (rest : GCTrace d q T D (insert a O) L) : GCTrace d q T D O W

omit [DecidableEq X] in
private theorem captureBall_mono {a : X} {s : ℕ} (sub : W ⊆ U) (le : s ≤ R) :
    captureBall d W a s ⊆ captureBall d U a R := by
  intro i hi
  obtain ⟨hw, hd⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨sub hw, hd.trans le⟩

private theorem omitted_impossible (trace : GCTrace d q T D O W)
    (hy : y ∈ T) (miss : y ∉ D) (large : q ≤ (captureBall d U y R).card)
    (rivals : ∀ z ∈ T, z ≠ y → (captureBall d U z R).card < q ∨
      Disjoint (captureBall d U z R) (captureBall d U y R))
    (sub : W ⊆ U) (live : captureBall d U y R ⊆ W)
    (prior : ∀ z ∈ O, Disjoint (captureBall d U z R) (captureBall d U y R)) :
    False := by
  induction trace with
  | stop small => exact small.not_ge (large.trans (Finset.card_le_card live))
  | @capture O W L a s pool kept remaining taken opening earlier _ ih =>
    have le : s ≤ R := by
      apply le_of_not_gt
      intro lt
      apply (earlier y hy miss R lt).not_ge
      apply large.trans
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨live hi, (Finset.mem_filter.mp hi).2⟩
    have sep : Disjoint (captureBall d U a R) (captureBall d U y R) := by
      by_cases ha : a ∈ O
      · exact prior a ha
      have ne : a ≠ y := fun eq => miss (eq ▸ kept)
      exact (rivals a pool ne).resolve_left
        ((opening ha).trans (Finset.card_le_card (captureBall_mono sub le))).not_gt
    apply ih (remaining.trans sub)
    · intro i hi
      by_contra gone
      exact Finset.disjoint_left.mp sep
        (Finset.mem_filter.mpr ⟨sub (live hi), (taken i (live hi) gone).trans le⟩) hi
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | old
      · exact sep
      · exact prior z old

/-- Rivals reaching quota by radius R must avoid the entire target ball.
Rivals below quota can overlap it arbitrarily. -/
theorem capture_forces (_hq : 0 < q) (trace : GCTrace d q T D ∅ U)
    (hy : y ∈ T) (large : q ≤ (captureBall d U y R).card)
    (rivals : ∀ z ∈ T, z ≠ y → (captureBall d U z R).card < q ∨
      Disjoint (captureBall d U z R) (captureBall d U y R)) : y ∈ D := by
  by_contra miss
  exact omitted_impossible trace hy miss large rivals (fun _ h => h)
    (Finset.filter_subset _ _) (fun z hz => (Finset.notMem_empty z hz).elim)

/-- A quota of voters with the same unique nearest site forces retention
under every resolution of ties for the other voters. -/
theorem assignment_forces {f : I → X} (_hq : 0 < q)
    (nearest : ∀ i ∈ U, f i ∈ T ∧ ∀ z ∈ T, d i (f i) ≤ d i z)
    (omitted : ∀ z ∈ T, z ∉ D → (U.filter fun i => f i = z).card < q)
    (hy : y ∈ T)
    (large : q ≤ (U.filter fun i => ∀ z ∈ T, z ≠ y → d i y < d i z).card) :
    y ∈ D := by
  by_contra miss
  apply (omitted y hy miss).not_ge
  apply large.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu, strict⟩ := Finset.mem_filter.mp hi
  obtain ⟨pool, near⟩ := nearest i hu
  refine Finset.mem_filter.mpr ⟨hu, ?_⟩
  by_contra ne
  exact (strict _ pool ne).not_ge (near y hy)

#print axioms capture_forces
#print axioms assignment_forces

end ThreeCenters
end

/-! Quota arithmetic, strict-support margins and termination of the two-copy process. -/

noncomputable section
namespace ThreeCenters

def multiplicity (m : ℕ) := 10*m + 1
def quotaAt (m t : ℕ) := 3 * multiplicity m + 1 + 5*t
def after (m t l : ℕ) := (3 * (quotaAt m t - 5) + l + 2) / 3

theorem preparation (m i : ℕ) (hi : i ≤ 3 * multiplicity m) :
    i < (3 * multiplicity m + 2 + 2*i + 2) / 3 ∧
    3 * multiplicity m + 3 + 2 * (3 * multiplicity m) = 3 * quotaAt m 0 := by
  unfold quotaAt
  omega

/-- At the first arrival of each pair the quota is smallest.
The right sides count all earlier supporters, plus the current prefix. -/
theorem stage_margins (m t : ℕ) (ht : 1 ≤ t) :
    multiplicity m + 1 + t < after m t 1 ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ 4 →
      3 * multiplicity m + 5*(t-1) + (s-1) < after m t (2*s)) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ 2 →
      3 * multiplicity m + 5*(t-1) + 3 + s < after m t (9+2*s)) ∧
    after m t 14 = quotaAt m t ∧ after m t 15 = quotaAt m t := by
  unfold after quotaAt multiplicity
  refine ⟨by omega, ?_, ?_, by omega, by omega⟩ <;> intros <;> omega

def phaseVotes (a b : ℕ) :=
  ((Finset.range 4).filter fun p => phase p b < phase p a).card

/-- Three improving phases among core and helpers, all remote supporters,
and the last special voter. This same count forces the nearest assignment. -/
theorem new_support (m t a : ℕ) :
    phaseVotes a (a+1) * (multiplicity m + t) + 2*t = quotaAt m t - 1 ∧
    phaseVotes a (a+1) * (multiplicity m + t) + 2*t + 1 = quotaAt m t := by
  unfold phaseVotes quotaAt
  rw [phase_next_count]
  omega

theorem earlier_support (m t a b : ℕ) (h : a < b) :
    phaseVotes a b * (multiplicity m + t) + 2*t < quotaAt m t := by
  have hle := Nat.mul_le_mul_right (multiplicity m + t) (phase_later_count h)
  unfold phaseVotes quotaAt
  omega

/-- The two counts use different voters. Capture uses three fixed phases,
every helper and all the specials. The predecessor misses the newest special. -/
theorem opening_counts (m t : ℕ) (ht : 1 ≤ t) :
    1 + 3 * multiplicity m + 4*t + t = quotaAt m t ∧
    1 + 3 * multiplicity m + 4*t + (t-1) < quotaAt m t := by
  unfold quotaAt
  omega

theorem padding_count (e n : ℕ) :
    let q := (n + 2) / 3
    n ≤ 3*q ∧ (0 < n → (3+e)*(q-1) < n+e*q) ∧ n+e*q ≤ (3+e)*q := by
  intro q
  have hn : n ≤ 3*q := by unfold q; omega
  refine ⟨hn, ?_, ?_⟩
  · intro hp
    rw [Nat.add_mul]
    exact Nat.add_lt_add_of_lt_of_le (by unfold q; omega) (Nat.mul_le_mul_left _ (by omega))
  · rw [Nat.add_mul]
    exact Nat.add_le_add_right hn _

/-- A position records both progress values and which predecessor, if any,
occupies the spare slot. The size parameter m bounds each progress value. -/
structure Position (m : ℕ) where
  progress : Bool → ℕ
  spare : Option Bool
  bound : ∀ b, progress b ≤ m

variable {m : ℕ}

def Position.turn (s : Position m) := s.progress false + s.progress true
def Position.ready (s : Position m) (b : Bool) := s.spare ≠ some b
def Position.terminal (s : Position m) := ∃ b, s.ready b ∧ s.progress b = m

def Position.step (s s' : Position m) (b : Bool) :=
  s.ready b ∧ s'.progress b = s.progress b + 1 ∧
  s'.progress (!b) = s.progress (!b) ∧ (s'.spare = s.spare ∨ s'.spare = some b)

/-- A finite tree rather than a preselected sequence of advancements.
The advancing side is chosen before the universally quantified reply. -/
inductive Forced (m : ℕ) : Position m → Prop where
  | stop {s : Position m} (h : s.terminal) : Forced m s
  | advance {s : Position m} (b : Bool) (hr : s.ready b) (hle : s.progress b < m)
      (all : ∀ s', s.step s' b → Forced m s') : Forced m s

theorem Position.force (s : Position m) : Forced m s := by
  by_cases ht : s.terminal
  · exact .stop ht
  have ready : ∃ b, s.ready b := by
    by_cases h : s.spare = some false
    · exact ⟨true, by simp [Position.ready,h]⟩
    · exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := ready
  have hlt : s.progress b < m :=
    lt_of_le_of_ne (s.bound b) (fun he => ht ⟨b,hb,he⟩)
  refine .advance b hb hlt ?_
  intro s' hstep
  exact s'.force
termination_by 2*m - s.turn
decreasing_by
  obtain ⟨_, h1, h2, _⟩ := hstep
  have h0 := s'.bound false
  have h3 := s'.bound true
  cases b <;> simp only [Bool.not_true, Bool.not_false] at * <;> unfold Position.turn <;> omega

theorem terminal_margins (s : Position m) (hs : s.terminal) :
    ∃ b, s.ready b ∧ s.progress b = m ∧ s.turn ≤ 2*m ∧
      quotaAt m s.turn ≤ 4 * multiplicity m ∧
      ∀ p : ℕ, 60 + m ≤ core p (s.progress b) := by
  obtain ⟨b, hb, h⟩ := hs
  refine ⟨b,hb,h,?_⟩
  rw [h]
  have h0 := s.bound false
  have h1 := s.bound true
  have h2 : s.turn ≤ 2*m := by unfold Position.turn; omega
  refine ⟨h2, ?_, ?_⟩
  · unfold quotaAt multiplicity
    omega
  · intro p
    unfold core phase rad
    omega

theorem arbitrary_gap (A : ℝ) (hA : 1 ≤ A) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
    A * (100 + η) < 60 + (m:ℝ) + η := by
  let m := ⌊101*A⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  refine ⟨m,hm,?_⟩
  intro η hη hle
  have hr : 101*A < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmul := mul_le_of_le_one_right (by linarith : 0 ≤ A) hle
  linarith

#print axioms preparation
#print axioms stage_margins
#print axioms new_support
#print axioms earlier_support
#print axioms opening_counts
#print axioms padding_count
#print axioms Position.force
#print axioms terminal_margins
#print axioms arbitrary_gap

end ThreeCenters
end

/-! A certified reply projects to one of the two possible spare choices.
Labels record the two chains and the isolated initial site. -/

noncomputable section
namespace ThreeCenters

abbrev Label := Option (Bool × ℕ)
variable {m : ℕ}

def Position.current (s : Position m) (b : Bool) : Label := some (b, s.progress b)

def Position.extra (s : Position m) : Label :=
  s.spare.map fun i => (i, s.progress i - 1)

def Position.trio (s : Position m) : Finset Label :=
  {s.extra, s.current false, s.current true}

def Position.front (s : Position m) (b : Bool) : Finset Label :=
  {some (b, s.progress b + 1), s.current (!b)}

def Position.pool (s : Position m) (b : Bool) : Finset Label :=
  insert (s.current b) (insert s.extra (s.front b))

theorem Position.pool_eq (s : Position m) (b : Bool) :
    s.pool b = insert (some (b, s.progress b + 1)) s.trio := by
  ext x
  cases b <;> simp [pool, front, trio, or_comm, or_left_comm, or_assoc]

def Position.next (s : Position m) (b : Bool) (h : s.progress b < m)
    (tag : Option Bool) : Position m :=
  ⟨fun i => if i = b then s.progress b + 1 else s.progress i, tag, by
    intro i
    split
    · exact h
    · exact s.bound i⟩

private theorem next_step (s : Position m) (b : Bool) (h : s.progress b < m)
    (hr : s.ready b) {tag : Option Bool} (choice : tag = s.spare ∨ tag = some b) :
    s.step (s.next b h tag) b := by
  exact ⟨hr, by simp [Position.next], by cases b <;> simp [Position.next], choice⟩

private theorem next_sites (s : Position m) (b : Bool) (h : s.progress b < m)
    (tag : Option Bool) :
    (s.next b h tag).trio = insert (s.next b h tag).extra (s.front b) := by
  ext x
  cases b <;> simp [Position.next, Position.front, Position.trio, Position.current,
    or_comm, or_assoc]

theorem Position.replies (s : Position m) (b : Bool) (h : s.progress b < m)
    (hr : s.ready b) :
    (∃ s', s.step s' b ∧ s'.trio = insert s.extra (s.front b)) ∧
    (∃ s', s.step s' b ∧ s'.trio = insert (s.current b) (s.front b)) := by
  constructor
  · refine ⟨s.next b h s.spare, next_step s b h hr (.inl rfl), ?_⟩
    rw [next_sites]
    have eq : (s.next b h s.spare).extra = s.extra := by
      unfold Position.extra
      simp only [Position.next]
      unfold Position.ready at hr
      cases hs : s.spare with
      | none => rfl
      | some i =>
        have ne : i ≠ b := by rintro rfl; exact hr hs
        simp [ne]
    rw [eq]
  · refine ⟨s.next b h (some b), next_step s b h hr (.inr rfl), ?_⟩
    rw [next_sites]
    simp [Position.next, Position.extra, Position.current]

theorem Position.project (s : Position m) (b : Bool) (h : s.progress b < m)
    (hr : s.ready b) {D : Finset Label}
    (size : D.card = 3) (sub : D ⊆ s.pool b) (keep : s.front b ⊆ D) :
    ∃ s', s.step s' b ∧ s'.trio = D := by
  have two : (s.front b).card = 2 := by
    cases b <;> simp [front, current]
  obtain ⟨⟨u,hu,eu⟩, ⟨v,hv,ev⟩⟩ := s.replies b h hr
  by_cases ha : s.current b ∈ D
  · refine ⟨v,hv,ev.trans ?_⟩
    have miss : s.current b ∉ s.front b := by
      cases b <;> simp [front, current]
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ha keep)
    rw [Finset.card_insert_of_notMem miss, two, size]
  · refine ⟨u,hu,eu.trans ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact (Finset.mem_insert.mp (sub hx)).resolve_left (fun he => ha (he ▸ hx))
    · exact (Finset.card_insert_le _ _).trans (by rw [two, size])

/-- Either a nearest assignment with small omitted loads or a capture trace.
The choice may vary at every move. -/
def Response {I : Type*} (d : I → Label → ℕ) (U : Finset I) (q : ℕ)
    (T D : Finset Label) : Prop :=
  (∃ f : I → Label, (∀ i ∈ U, f i ∈ T ∧ ∀ z ∈ T, d i (f i) ≤ d i z) ∧
    ∀ z ∈ T, z ∉ D → (U.filter fun i => f i = z).card < q) ∨
  GCTrace d q T D ∅ U

def Supported {I : Type*} (d : I → Label → ℕ) (U : Finset I) (q : ℕ)
    (T : Finset Label) (y : Label) : Prop :=
  q ≤ (U.filter fun i => ∀ z ∈ T, z ≠ y → d i y < d i z).card ∧
  ∃ R, q ≤ (captureBall d U y R).card ∧ ∀ z ∈ T, z ≠ y →
    (captureBall d U z R).card < q ∨
      Disjoint (captureBall d U z R) (captureBall d U y R)

theorem Position.certified_reply {I : Type*} (s : Position m) (b : Bool)
    (h : s.progress b < m) (hr : s.ready b) {D : Finset Label}
    {d : I → Label → ℕ} {U : Finset I} {q : ℕ} (hq : 0 < q)
    (size : D.card = 3) (sub : D ⊆ s.pool b)
    (votes : ∀ y ∈ s.front b, Supported d U q (s.pool b) y)
    (resp : Response d U q (s.pool b) D) :
    ∃ s', s.step s' b ∧ s'.trio = D := by
  apply s.project b h hr size sub
  intro y hy
  have mem : y ∈ s.pool b :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
  obtain ⟨strict, R, ball, rivals⟩ := votes y hy
  rcases resp with ⟨f, near, miss⟩ | trace
  · exact assignment_forces hq near miss mem strict
  · exact capture_forces hq trace mem ball rivals

/-- A finite adaptive strategy on the reduced three-site state space.
The population at a step must supply both support tests. The adversary
chooses the advancing copy before the assignment or capture response. -/
inductive LossTree (m : ℕ) (A η : ℝ) : Position m → Prop where
  | lose {s : Position m} (b : Bool) (hb : s.ready b) (hm : s.progress b = m)
      (quota : quotaAt m s.turn ≤ 4 * multiplicity m)
      (gap : ∀ p : ℕ, A * (100 + η) < (core p (s.progress b) : ℝ) + η) :
      LossTree m A η s
  | advance {s : Position m} (b : Bool) (hr : s.ready b) (hle : s.progress b < m)
      (projection : ∀ (I : Type) (d : I → Label → ℕ) (U : Finset I) (D : Finset Label),
        let q := quotaAt m (s.turn+1)
        D.card = 3 → D ⊆ s.pool b →
        (∀ y ∈ s.front b, Supported d U q (s.pool b) y) →
        Response d U q (s.pool b) D →
        ∃ s', s.step s' b ∧ s'.trio = D)
      (all : ∀ s', s.step s' b → LossTree m A η s') :
      LossTree m A η s

/-- The scale m is fixed before the pendant length and every response.
Constructing the voters which satisfy the support tests is a separate step. -/
theorem reduced_loss (A : ℝ) (hA : 1 ≤ A) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      ∀ s : Position m, LossTree m A η s := by
  obtain ⟨m,hm,gap⟩ := arbitrary_gap A hA
  refine ⟨m,hm,?_⟩
  intro η hη hη' s
  have play := s.force
  induction play with
  | @stop s terminal =>
    obtain ⟨b,hb,hh,_,hq,hcore⟩ := terminal_margins s terminal
    refine .lose b hb hh hq ?_
    intro p
    apply (gap η hη hη').trans_le
    have real : ((60+m:ℕ) : ℝ) ≤ (core p (s.progress b) : ℝ) := by
      exact_mod_cast hcore p
    push_cast at real
    linarith
  | @advance s b hr hlt _ ih =>
    refine .advance b hr hlt ?_ ih
    intro I d U D q size sub support reply
    have hq : 0 < q := by unfold q quotaAt; omega
    exact s.certified_reply b hlt hr hq size sub support reply

#print axioms reduced_loss
#print axioms Position.pool_eq
#print axioms Position.replies
#print axioms Position.project
#print axioms Position.certified_reply

end ThreeCenters
end
