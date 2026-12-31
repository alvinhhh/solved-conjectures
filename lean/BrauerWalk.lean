import Init

/-!
For a height function with unit increments and nonnegative drift over a period,
the first strip parameter j without a reverse crossing is the largest drop
in two periods. The distance between the cuts for parameter j is j + 1.
-/

set_option autoImplicit false

namespace BrauerDrop

/-- The two cut joins are included. At j = 0 the interior must be empty. -/
def IsReverseCrossing (f : Nat → Int) (j a b : Nat) : Prop :=
  a < b ∧ f a - f b = (j : Int) + 1 ∧
    ∀ c : Nat, a < c → c < b → f b < f c ∧ f c < f a

/-- Existence anywhere along the infinite walk. -/
def ReverseCrossing (f : Nat → Int) (j : Nat) : Prop :=
  ∃ a b : Nat, IsReverseCrossing f j a b

private def intMax (a b : Int) : Int := if a ≤ b then b else a

private def natMax (a b : Nat) : Nat := if a ≤ b then b else a

private theorem intMax_left (a b : Int) (h : b ≤ a) : intMax a b = a := by
  unfold intMax
  split <;> omega

private theorem intMax_right (a b : Int) (h : a ≤ b) : intMax a b = b := by
  unfold intMax
  split <;> omega

private theorem intMax_bounds (a b : Int) : a ≤ intMax a b ∧ b ≤ intMax a b := by
  unfold intMax
  split <;> constructor <;> omega

private theorem natMax_left (a b : Nat) (h : b ≤ a) : natMax a b = a := by
  unfold natMax
  split <;> omega

private theorem natMax_right (a b : Nat) (h : a ≤ b) : natMax a b = b := by
  unfold natMax
  split <;> omega

private theorem natMax_bounds (a b : Nat) : a ≤ natMax a b ∧ b ≤ natMax a b := by
  unfold natMax
  split <;> constructor <;> omega

-- Keep the largest height and the largest drop ending at or before n.
private def scan (f : Nat → Int) : Nat → Int × Nat
  | 0 => (f 0, 0)
  | n + 1 =>
    let s := scan f n
    (intMax s.1 (f (n + 1)), natMax s.2 (s.1 - f (n + 1)).toNat)

/-- Maximum drop on the closed time interval [0, 2p]. An empty interval
is admissible, so the maximum is always nonnegative. -/
def maxDrop (f : Nat → Int) (p : Nat) : Nat :=
  (scan f (2 * p)).2

private def ScanSpec (f : Nat → Int) (n : Nat) (s : Int × Nat) : Prop :=
  (∃ a : Nat, a ≤ n ∧ f a = s.1) ∧
  (∀ a : Nat, a ≤ n → f a ≤ s.1) ∧
  (∃ a b : Nat, a ≤ b ∧ b ≤ n ∧ f a - f b = (s.2 : Int)) ∧
  (∀ a b : Nat, a ≤ b → b ≤ n → f a - f b ≤ (s.2 : Int))

private theorem scan_spec (f : Nat → Int) (n : Nat) : ScanSpec f n (scan f n) := by
  induction n with
  | zero =>
    change ScanSpec f 0 (f 0, 0)
    unfold ScanSpec
    refine ⟨⟨0, by omega, rfl⟩, ?_, ⟨0, 0, by omega, by omega, ?_⟩, ?_⟩
    · intro a ha
      have heq : a = 0 := by omega
      subst a
      omega
    · omega
    · intro a b hab hb
      have ha : a = 0 := by omega
      have heq : b = 0 := by omega
      subst a
      subst b
      omega
  | succ n ih =>
    unfold ScanSpec at ih
    obtain ⟨⟨t, ht, htop⟩, hbound, ⟨u, v, huv, hv, hbest⟩, hdrop⟩ := ih
    change ScanSpec f (n + 1)
      (intMax (scan f n).1 (f (n + 1)),
        natMax (scan f n).2 ((scan f n).1 - f (n + 1)).toNat)
    unfold ScanSpec
    have htopBounds := intMax_bounds (scan f n).1 (f (n + 1))
    have hdropBounds := natMax_bounds (scan f n).2
      ((scan f n).1 - f (n + 1)).toNat
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h : f (n + 1) ≤ (scan f n).1
      · rw [intMax_left _ _ h]
        exact ⟨t, by omega, htop⟩
      · have hm := intMax_right (scan f n).1 (f (n + 1)) (by omega)
        exact ⟨n + 1, by omega, by omega⟩
    · intro a ha
      by_cases h : a ≤ n
      · have := hbound a h
        omega
      · have heq : a = n + 1 := by omega
        subst a
        omega
    · by_cases h : ((scan f n).1 - f (n + 1)).toNat ≤ (scan f n).2
      · rw [natMax_left _ _ h]
        exact ⟨u, v, huv, by omega, hbest⟩
      · have hm := natMax_right (scan f n).2
          ((scan f n).1 - f (n + 1)).toNat (by omega)
        rw [hm]
        exact ⟨t, n + 1, by omega, by omega, by omega⟩
    · intro a b hab hb
      by_cases h : b ≤ n
      · have := hdrop a b hab h
        omega
      · have heq : b = n + 1 := by omega
        subst b
        by_cases ha : a ≤ n
        · have := hbound a ha
          omega
        · have heqa : a = n + 1 := by omega
          subst a
          omega

/-- The scan returns an attained upper bound, even without periodicity. -/
theorem maxDrop_spec (f : Nat → Int) (p : Nat) :
    (∃ a b : Nat, a ≤ b ∧ b ≤ 2 * p ∧ f a - f b = (maxDrop f p : Int)) ∧
    (∀ a b : Nat, a ≤ b → b ≤ 2 * p → f a - f b ≤ (maxDrop f p : Int)) :=
  (scan_spec f (2 * p)).2.2

-- Move both endpoints back a period, or shorten the right endpoint.
private theorem shorten (f : Nat → Int) {p : Nat} {d : Int} (hp : 0 < p) (hd : 0 ≤ d)
    (period : ∀ i : Nat, f (i + p) = f i + d) (n : Nat) :
    ∀ a b : Nat, a ≤ b → b ≤ n →
      ∃ u v : Nat, u < p ∧ u ≤ v ∧ v ≤ u + p ∧ f a - f b ≤ f u - f v := by
  induction n with
  | zero =>
    intro a b hab hb
    exact ⟨a, b, by omega, hab, by omega, by omega⟩
  | succ n ih =>
    intro a b hab hb
    by_cases h : p ≤ b
    · have hb' := period (b - p)
      have hbindex : b - p + p = b := by omega
      rw [hbindex] at hb'
      by_cases ha : p ≤ a
      · have ha' := period (a - p)
        have haindex : a - p + p = a := by omega
        rw [haindex] at ha'
        obtain ⟨u, v, hu, huv, hv, hdrop⟩ :=
          ih (a - p) (b - p) (by omega) (by omega)
        exact ⟨u, v, hu, huv, hv, by omega⟩
      · by_cases hlen : b ≤ a + p
        · exact ⟨a, b, by omega, hab, hlen, by omega⟩
        · obtain ⟨u, v, hu, huv, hv, hdrop⟩ :=
            ih a (b - p) (by omega) (by omega)
          exact ⟨u, v, hu, huv, hv, by omega⟩
    · exact ⟨a, b, by omega, hab, by omega, by omega⟩

/-- A maximizer starts in the first period and has length at most p.
It dominates every finite interval in the infinite walk. -/
theorem cyclic_maximum (f : Nat → Int) {p : Nat} {d : Int} (hp : 0 < p) (hd : 0 ≤ d)
    (period : ∀ i : Nat, f (i + p) = f i + d) :
    (∃ u v : Nat, u < p ∧ u ≤ v ∧ v ≤ u + p ∧ f u - f v = (maxDrop f p : Int)) ∧
    (∀ a b : Nat, a ≤ b → f a - f b ≤ (maxDrop f p : Int)) := by
  obtain ⟨⟨a, b, hab, _, hbest⟩, hbound⟩ := maxDrop_spec f p
  constructor
  · obtain ⟨u, v, hu, huv, hv, hdrop⟩ := shorten f hp hd period b a b hab (by omega)
    have := hbound u v huv (by omega)
    exact ⟨u, v, hu, huv, hv, by omega⟩
  · intro x y hxy
    obtain ⟨u, v, hu, huv, hv, hdrop⟩ := shorten f hp hd period y x y hxy (by omega)
    have := hbound u v huv (by omega)
    omega

-- Decidable finite search, including its failure certificate.
private theorem bounded_search (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    (∃ c : Nat, c < n ∧ P c) ∨ (∀ c : Nat, c < n → ¬ P c) := by
  induction n with
  | zero =>
    exact Or.inr (by intro c hc; omega)
  | succ n ih =>
    cases ih with
    | inl h =>
      obtain ⟨c, hc, hpc⟩ := h
      exact Or.inl ⟨c, by omega, hpc⟩
    | inr h =>
      by_cases hn : P n
      · exact Or.inl ⟨n, by omega, hn⟩
      · apply Or.inr
        intro c hc hpc
        by_cases hcn : c < n
        · exact h c hcn hpc
        · have heq : c = n := by omega
          subst c
          exact hn hpc

-- Shorten a large drop to an actual crossing. Discarding the first step
-- loses at most one; an interior violation gives a shorter interval.
private theorem extract_crossing (f : Nat → Int)
    (step : ∀ i : Nat, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1) (j n : Nat) :
    ∀ a b : Nat, a ≤ b → b ≤ a + n → (j : Int) + 1 ≤ f a - f b →
      ∃ u v : Nat, a ≤ u ∧ v ≤ b ∧ IsReverseCrossing f j u v := by
  induction n with
  | zero =>
    intro a b hab hlen hdrop
    have heq : a = b := by omega
    subst b
    omega
  | succ n ih =>
    intro a b hab hlen hdrop
    have hlt : a < b := by
      by_cases heq : a = b
      · subst b
        omega
      · omega
    by_cases hbig : (j : Int) + 1 < f a - f b
    · have hs := step a
      obtain ⟨u, v, hu, hv, hc⟩ := ih (a + 1) b (by omega) (by omega) (by omega)
      exact ⟨u, v, by omega, hv, hc⟩
    obtain hlow | hlow := bounded_search (fun c => a < c ∧ f c ≤ f b) b
    · obtain ⟨c, hcb, hac, hc⟩ := hlow
      obtain ⟨u, v, hu, hv, hcross⟩ := ih a c (by omega) (by omega) (by omega)
      exact ⟨u, v, hu, by omega, hcross⟩
    obtain hhigh | hhigh := bounded_search (fun c => a < c ∧ f a ≤ f c) b
    · obtain ⟨c, hcb, hac, hc⟩ := hhigh
      obtain ⟨u, v, hu, hv, hcross⟩ := ih c b (by omega) (by omega) (by omega)
      exact ⟨u, v, by omega, hv, hcross⟩
    refine ⟨a, b, by omega, by omega, hlt, by omega, ?_⟩
    intro c hac hcb
    have hlo : ¬ (a < c ∧ f c ≤ f b) := hlow c hcb
    have hhi : ¬ (a < c ∧ f a ≤ f c) := hhigh c hcb
    constructor <;> omega

/-- A reverse crossing of cut distance j + 1 exists exactly when the
maximum drop in two periods reaches that distance. -/
theorem reverseCrossing_iff (f : Nat → Int) {p : Nat} {d : Int} (hp : 0 < p) (hd : 0 ≤ d)
    (period : ∀ i : Nat, f (i + p) = f i + d)
    (step : ∀ i : Nat, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1) (j : Nat) :
    ReverseCrossing f j ↔ j + 1 ≤ maxDrop f p := by
  obtain ⟨⟨u, v, _, huv, hv, hbest⟩, hbound⟩ := cyclic_maximum f hp hd period
  constructor
  · intro h
    obtain ⟨a, b, hab, heq, _⟩ := h
    have := hbound a b (by omega)
    omega
  · intro h
    obtain ⟨a, b, _, _, hc⟩ :=
      extract_crossing f step j p u v huv hv (by omega)
    exact ⟨a, b, hc⟩

/-- The least strip parameter without a reverse crossing, including the
zero case. Its cut distance is one more than this parameter. -/
theorem first_free (f : Nat → Int) {p : Nat} {d : Int} (hp : 0 < p) (hd : 0 ≤ d)
    (period : ∀ i : Nat, f (i + p) = f i + d)
    (step : ∀ i : Nat, f (i + 1) - f i = 1 ∨ f (i + 1) - f i = -1) :
    (¬ ReverseCrossing f (maxDrop f p)) ∧
      (∀ j : Nat, ¬ ReverseCrossing f j → maxDrop f p ≤ j) := by
  constructor
  · intro h
    have := (reverseCrossing_iff f hp hd period step (maxDrop f p)).mp h
    omega
  · intro j hj
    by_cases h : maxDrop f p ≤ j
    · exact h
    · have hcross : ReverseCrossing f j :=
        (reverseCrossing_iff f hp hd period step j).mpr (by omega)
      exact False.elim (hj hcross)

end BrauerDrop
