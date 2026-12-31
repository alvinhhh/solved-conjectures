import Init

set_option autoImplicit false
set_option warningAsError true

namespace RankShape

universe u v

/-- The order facts used here, with no arithmetic on rates or probabilities. -/
class OrderLaws (A : Type u) [LE A] [LT A] : Prop where
  refl (a : A) : a ≤ a
  trans {a b c : A} : a ≤ b → b ≤ c → a ≤ c
  antisymm {a b : A} : a ≤ b → b ≤ a → a = b
  strict {a b : A} : a < b ↔ a ≤ b ∧ ¬ b ≤ a
  compare (a b : A) : a ≤ b ∨ b < a

variable {P : Type u} {R : Type v} [LE P] [LE R]

/-- Entry k counts survivors. Threshold k+1 governs the step from k to k+1.
The two weak comparisons include ties. No values outside the support are tested. -/
def AdjacentLaw (p : Nat → P) (r : Nat → R) (m : Nat) (x : R) : Prop :=
  ∀ k, k < m →
    (p k ≤ p (k+1) ↔ r (k+1) ≤ x) ∧ (p (k+1) ≤ p k ↔ x ≤ r (k+1))

def OrderedThresholds (r : Nat → R) (m : Nat) : Prop :=
  ∀ k, 0 < k → k < m → r k ≤ r (k+1)

def StrictlyOrderedThresholds [LT R] (r : Nat → R) (m : Nat) : Prop :=
  ∀ k, 0 < k → k < m → r k < r (k+1)

def IsMode (p : Nat → P) (m q : Nat) : Prop :=
  q ≤ m ∧ ∀ i, i ≤ m → p i ≤ p q

def Bracket (r : Nat → R) (m : Nat) (x : R) (q : Nat) : Prop :=
  q ≤ m ∧ (0 < q → r q ≤ x) ∧ (q < m → x ≤ r (q+1))

def Peak (p : Nat → P) (m q : Nat) : Prop :=
  q ≤ m ∧ (∀ i j, i ≤ j → j ≤ q → p i ≤ p j) ∧
    (∀ i j, q ≤ i → i ≤ j → j ≤ m → p j ≤ p i)

def Unimodal (p : Nat → P) (m : Nat) : Prop :=
  ∃ q, Peak p m q

def UniqueOrPair (p : Nat → P) (m : Nat) : Prop :=
  ∃ a, a ≤ m ∧
    ((∀ i, IsMode p m i ↔ i = a) ∨
      (a+1 ≤ m ∧ ∀ i, IsMode p m i ↔ i = a ∨ i = a+1))

variable {p : Nat → P} {r : Nat → R} {x : R} {m q i j : Nat}

/-- Chain an arbitrary transitive relation along a nonempty interval. -/
private theorem chain {A : Type u} (f : Nat → A) (rel : A → A → Prop)
    (tr : ∀ {a b c}, rel a b → rel b c → rel a c)
    (hij : i < j) (step : ∀ k, i ≤ k → k < j → rel (f k) (f (k+1))) :
    rel (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact step i (Nat.le_refl i) (Nat.lt_succ_self i)
    · exact tr (ih (by omega) (fun k h₁ h₂ => step k h₁ (by omega)))
        (step j (by omega) (Nat.lt_succ_self j))

theorem bracket_of_mode (h : AdjacentLaw p r m x) (hq : IsMode p m q) :
    Bracket r m x q := by
  refine ⟨hq.1, ?_, fun hqm => (h q hqm).2.mp (hq.2 (q+1) hqm)⟩
  cases q with
  | zero => intro hq0; omega
  | succ k =>
    intro _
    exact (h k hq.1).1.mp (hq.2 k (Nat.le_of_lt hq.1))

theorem mode_of_peak (hq : Peak p m q) : IsMode p m q := by
  refine ⟨hq.1, ?_⟩
  intro k hk
  cases Nat.le_total k q with
  | inl h => exact hq.2.1 k q h (Nat.le_refl q)
  | inr h => exact hq.2.2 q k (Nat.le_refl q) h hk

section Orders

variable [LT P] [OrderLaws P] [LT R] [OrderLaws R]
open OrderLaws

private theorem strict_trans {a b c : P} (hab : a < b) (hbc : b < c) : a < c :=
  strict.mpr ⟨trans (strict.mp hab).1 (strict.mp hbc).1,
    fun hca => (strict.mp hab).2 (trans (strict.mp hbc).1 hca)⟩

private theorem weak_chain (hij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → p k ≤ p (k+1)) : p i ≤ p j := by
  by_cases he : i = j
  · subst j
    exact OrderLaws.refl _
  · exact chain p (· ≤ ·) trans (by omega) step

/-- Existence with a leftmost witness. A tied new entry preserves the old witness. -/
theorem first_mode (p : Nat → P) (m : Nat) :
    ∃ a, IsMode p m a ∧ ∀ i, IsMode p m i → a ≤ i := by
  induction m with
  | zero =>
    refine ⟨0, ⟨Nat.le_refl _, ?_⟩, fun i _ => Nat.zero_le i⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact OrderLaws.refl _
  | succ m ih =>
    obtain ⟨a, ⟨ha, hmax⟩, hmin⟩ := ih
    cases OrderLaws.compare (p (m+1)) (p a) with
    | inl h =>
      refine ⟨a, ⟨by omega, ?_⟩, ?_⟩
      · intro i hi
        by_cases him : i ≤ m
        · exact hmax i him
        · have he : i = m+1 := by omega
          subst i
          exact h
      · intro i hi
        by_cases him : i ≤ m
        · exact hmin i ⟨him, fun k hk => hi.2 k (by omega)⟩
        · omega
    | inr h =>
      refine ⟨m+1, ⟨Nat.le_refl _, ?_⟩, ?_⟩
      · intro i hi
        by_cases him : i ≤ m
        · exact trans (hmax i him) (strict.mp h).1
        · have he : i = m+1 := by omega
          subst i
          exact OrderLaws.refl _
      · intro i hi
        by_cases him : i ≤ m
        · exact False.elim ((strict.mp h).2 (trans (hi.2 (m+1) (Nat.le_refl _)) (hmax i him)))
        · omega

theorem peak_of_bracket (h : AdjacentLaw p r m x)
    (hr : OrderedThresholds r m) (hq : Bracket r m x q) : Peak p m q := by
  have hqm := hq.1
  refine ⟨hqm, ?_, ?_⟩
  · intro a b hab hbq
    apply weak_chain hab
    intro k _ hkb
    have hkq : r (k+1) ≤ r q :=
      weak_chain (by omega) (fun l hl hlq => hr l (by omega) (by omega))
    exact (h k (by omega)).1.mpr (trans hkq (hq.2.1 (by omega)))
  · intro a b hqa hab hbm
    by_cases he : a = b
    · subst b
      exact OrderLaws.refl _
    · refine chain p (fun s t => t ≤ s) (fun h₁ h₂ => trans h₂ h₁)
        (show a < b by omega) ?_
      intro k hak hkb
      have hqk : r (q+1) ≤ r (k+1) :=
        weak_chain (by omega) (fun l hl hlk => hr l (by omega) (by omega))
      exact (h k (by omega)).2.mpr (trans (hq.2.2 (by omega)) hqk)

/-- Exact test for every maximizer, including both endpoints and m = 0. -/
theorem mode_iff_bracket (h : AdjacentLaw p r m x) (hr : OrderedThresholds r m) :
    IsMode p m q ↔ Bracket r m x q :=
  ⟨bracket_of_mode h, fun b => mode_of_peak (peak_of_bracket h hr b)⟩

theorem unimodal_at_mode (h : AdjacentLaw p r m x)
    (hr : OrderedThresholds r m) (hq : IsMode p m q) : Peak p m q :=
  peak_of_bracket h hr (bracket_of_mode h hq)

theorem unimodal_of_ordered_thresholds (h : AdjacentLaw p r m x)
    (hr : OrderedThresholds r m) : Unimodal p m := by
  obtain ⟨a, ha, _⟩ := first_mode p m
  exact ⟨a, unimodal_at_mode h hr ha⟩

theorem ordered_of_strict (hr : StrictlyOrderedThresholds r m) :
    OrderedThresholds r m :=
  fun k hk hkm => (strict.mp (hr k hk hkm)).1

theorem adjacent_tie_iff (h : AdjacentLaw p r m x) (hi : i < m) :
    p i = p (i+1) ↔ x = r (i+1) := by
  obtain ⟨up, down⟩ := h i hi
  constructor
  · intro he
    exact antisymm (down.mp (by rw [he]; exact OrderLaws.refl _))
      (up.mp (by rw [he]; exact OrderLaws.refl _))
  · intro he
    exact antisymm (up.mpr (by rw [he]; exact OrderLaws.refl _))
      (down.mpr (by rw [he]; exact OrderLaws.refl _))

omit [LT P] [OrderLaws P] in
theorem modes_within_one (h : AdjacentLaw p r m x)
    (hr : StrictlyOrderedThresholds r m) (hi : IsMode p m i) (hj : IsMode p m j) :
    j ≤ i+1 := by
  have hjm := hj.1
  by_cases hgap : j ≤ i+1
  · exact hgap
  · have hlt : r (i+1) < r j :=
      chain r (· < ·) strict_trans (by omega) (fun k hk hkj => hr k (by omega) (by omega))
    exact False.elim ((strict.mp hlt).2
      (trans ((bracket_of_mode h hj).2.1 (by omega)) ((bracket_of_mode h hi).2.2 (by omega))))

private theorem classify (gap : ∀ a b, IsMode p m a → IsMode p m b → b ≤ a+1) :
    UniqueOrPair p m := by
  obtain ⟨a, ha, least⟩ := first_mode p m
  have cover : ∀ i, IsMode p m i → i = a ∨ i = a+1 := by
    intro i hi
    have hl := least i hi
    have hu := gap a i ha hi
    omega
  refine ⟨a, ha.1, ?_⟩
  have decideNext : IsMode p m (a+1) ∨ ¬ IsMode p m (a+1) := by
    by_cases hm : a+1 ≤ m
    · cases OrderLaws.compare (p a) (p (a+1)) with
      | inl hu => exact Or.inl ⟨hm, fun k hk => trans (ha.2 k hk) hu⟩
      | inr hd => exact Or.inr (fun hb => (strict.mp hd).2 (hb.2 a ha.1))
    · exact Or.inr (fun hb => hm hb.1)
  rcases decideNext with hb | hb
  · refine Or.inr ⟨hb.1, fun i => ⟨cover i, ?_⟩⟩
    intro hi
    cases hi with
    | inl he => exact he.symm ▸ ha
    | inr he => exact he.symm ▸ hb
  · refine Or.inl (fun i => ⟨?_, fun he => he.symm ▸ ha⟩)
    intro hi
    cases cover i hi with
    | inl he => exact he
    | inr he => exact False.elim (hb (he ▸ hi))

theorem modes_unique_or_two_neighbors (h : AdjacentLaw p r m x)
    (hr : StrictlyOrderedThresholds r m) : UniqueOrPair p m :=
  classify (fun _ _ hi hj => modes_within_one h hr hi hj)

theorem strict_increase_of_common_threshold (h : AdjacentLaw p r m x) {a : R}
    (hc : ∀ k, 0 < k → k ≤ m → r k = a) (hx : a < x) (hij : i < j) (hjm : j ≤ m) :
    p i < p j := by
  refine chain p (· < ·) strict_trans hij ?_
  intro k _ hkj
  obtain ⟨up, down⟩ := h k (by omega)
  rw [hc (k+1) (by omega) (by omega)] at up down
  exact strict.mpr ⟨up.mpr (strict.mp hx).1, fun d => (strict.mp hx).2 (down.mp d)⟩

theorem strict_decrease_of_common_threshold (h : AdjacentLaw p r m x) {a : R}
    (hc : ∀ k, 0 < k → k ≤ m → r k = a) (hx : x < a) (hij : i < j) (hjm : j ≤ m) :
    p j < p i := by
  refine chain p (fun s t => t < s) (fun h₁ h₂ => strict_trans h₂ h₁) hij ?_
  intro k _ hkj
  obtain ⟨up, down⟩ := h k (by omega)
  rw [hc (k+1) (by omega) (by omega)] at up down
  exact strict.mpr ⟨down.mpr (strict.mp hx).1, fun u => (strict.mp hx).2 (up.mp u)⟩

theorem constant_of_common_threshold (h : AdjacentLaw p r m x) {a : R}
    (hc : ∀ k, 0 < k → k ≤ m → r k = a) (hx : x = a) (hi : i ≤ m) :
    p i = p 0 := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have he := (adjacent_tie_iff h (i := k) hi).mpr (hx.trans (hc (k+1) (by omega) hi).symm)
    exact he.symm.trans (ih (Nat.le_of_lt hi))

end Orders

/-- The total mass of entries 0 through m, with no empty sum needed. -/
def mass [Add P] (p : Nat → P) : Nat → P
  | 0 => p 0
  | n+1 => mass p n + p (n+1)

/-- Normalization uses only the rules for multiplication by one, adding a
copy, and division by a positive natural. -/
theorem uniform_of_common_threshold [LT P] [OrderLaws P] [LT R] [OrderLaws R]
    [Add P] [Mul P] [Div P] [NatCast P]
    (one_mul : ∀ y : P, (Nat.cast 1 : P) * y = y)
    (succ_mul : ∀ (n : Nat) (y : P), (Nat.cast (n+1) : P) * y = (Nat.cast n : P) * y + y)
    (cancel : ∀ (n : Nat) (y : P), ((Nat.cast (n+1) : P) * y) / (Nat.cast (n+1) : P) = y)
    (h : AdjacentLaw p r m x) {a : R} (hc : ∀ k, 0 < k → k ≤ m → r k = a)
    (hx : x = a) (hnorm : mass p m = (Nat.cast 1 : P)) (hi : i ≤ m) :
    p i = (Nat.cast 1 : P) / (Nat.cast (m+1) : P) := by
  have same : ∀ k, k ≤ m → p k = p 0 :=
    fun _ hk => constant_of_common_threshold h hc hx hk
  have sum : ∀ n, n ≤ m → mass p n = (Nat.cast (n+1) : P) * p 0 := by
    intro n hn
    induction n with
    | zero => exact (one_mul (p 0)).symm
    | succ k ih =>
      rw [mass, ih (Nat.le_of_lt hn), same (k+1) hn, succ_mul (k+1)]
  rw [same i hi, ← hnorm, sum m (Nat.le_refl m), cancel]

/-- Position i+1 in the ranking corresponds to m-i surviving opponents. -/
theorem reverse_mode_iff (hq : q ≤ m) :
    IsMode (fun k => p (m-k)) m q ↔ IsMode p m (m-q) := by
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    intro k hk
    have hh : p (m-(m-k)) ≤ p (m-q) := h.2 (m-k) (by omega)
    rw [show m-(m-k) = k by omega] at hh
    exact hh
  · intro h
    exact ⟨hq, fun k _ => h.2 (m-k) (Nat.sub_le _ _)⟩

theorem reverse_unimodal (h : Unimodal p m) : Unimodal (fun k => p (m-k)) m := by
  obtain ⟨a, ha, left, right⟩ := h
  refine ⟨m-a, by omega, ?_, ?_⟩
  · intro b c hbc hca
    exact right (m-c) (m-b) (by omega) (by omega) (by omega)
  · intro b c hab hbc hcm
    exact left (m-c) (m-b) (by omega) (by omega)

/-- The actual rank sequence is indexed from zero (rank one) to m (last). -/
theorem rank_shape [LT P] [OrderLaws P] [LT R] [OrderLaws R]
    (h : AdjacentLaw p r m x) (hr : StrictlyOrderedThresholds r m) :
    Unimodal (fun k => p (m-k)) m ∧ UniqueOrPair (fun k => p (m-k)) m := by
  refine ⟨reverse_unimodal (unimodal_of_ordered_thresholds h (ordered_of_strict hr)), ?_⟩
  apply classify
  intro a b ha hb
  have ham := ha.1
  have hbm := hb.1
  have gap := modes_within_one h hr
    ((reverse_mode_iff (p := p) hbm).mp hb) ((reverse_mode_iff (p := p) ham).mp ha)
  omega


end RankShape
