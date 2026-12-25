import TopsModel

/-!
# Safe manipulation with `k` known ballots exists iff some `k` ballots are partial

For a list `s` of known ballots, `Reach n f s x` says that `x` can still win.
`s` is open if every alternative can still win, decided if the winner is
already settled, and partial otherwise.
-/

namespace TopsVote

universe v

variable {X : Type v} {n : ℕ} {f : Multiset X → X}

/-- `x` can still win once the ballots `s` are cast. -/
def Reach (n : ℕ) (f : Multiset X → X) (s : Multiset X) (x : X) : Prop :=
  ∃ w : Multiset X, Multiset.card s + Multiset.card w = n ∧ f (s + w) = x

/-- Every alternative can still win. -/
def IsOpen (n : ℕ) (f : Multiset X → X) (s : Multiset X) : Prop :=
  ∀ x : X, Reach n f s x

/-- The election is settled by the ballots `s`. -/
def IsDecided (n : ℕ) (f : Multiset X → X) (s : Multiset X) : Prop :=
  ∃ x : X, ∀ w : Multiset X, Multiset.card s + Multiset.card w = n → f (s + w) = x

/-- Some alternative is ruled out but the election is not settled. -/
def IsPartial (n : ℕ) (f : Multiset X → X) (s : Multiset X) : Prop :=
  ¬ IsOpen n f s ∧ ¬ IsDecided n f s

theorem push (hWM : WinnerMonotone n f) (x : X) :
    ∀ (w t : Multiset X), Multiset.card t + Multiset.card w = n → f (t + w) = x →
      f (t + Multiset.card w • ({x} : Multiset X)) = x := by
  intro w
  induction w using Multiset.induction_on with
  | empty =>
    intro t _ h
    simpa using h
  | cons a w ih =>
    intro t hc h
    have ec : a ::ₘ w = {a} + w := (Multiset.singleton_add a w).symm
    rw [ec] at hc h ⊢
    have e1 : t + ({a} + w) = {a} + (t + w) := by tops_ms
    rw [e1] at h
    have h2 := hWM a (t + w) (by tops_cd)
    rw [h] at h2
    have e2 : t + {x} + w = {x} + (t + w) := by tops_ms
    have h3 := ih (t + {x}) (by tops_cd) (val_of_eq h2 e2)
    have e3 : t + Multiset.card ({a} + w) • ({x} : Multiset X)
        = t + {x} + Multiset.card w • ({x} : Multiset X) := by
      rw [Multiset.card_add, Multiset.card_singleton]
      tops_ms
    rw [e3]
    exact h3

/-- Fact 0: if `x` can still win after `s`, it wins when all others vote `x`. -/
theorem reach_rep (hWM : WinnerMonotone n f) {s : Multiset X} {x : X} {h : ℕ}
    (hs : Multiset.card s + h = n) (hr : Reach n f s x) :
    f (s + h • ({x} : Multiset X)) = x := by
  obtain ⟨w, hw, hfx⟩ := hr
  have h1 := push hWM x w s hw hfx
  have h2 : Multiset.card w = h := by omega
  rw [h2] at h1
  exact h1

theorem not_decided_of_reach {s : Multiset X} {a b : X} (ha : Reach n f s a)
    (hb : Reach n f s b) (hab : a ≠ b) : ¬ IsDecided n f s := by
  rintro ⟨x, hx⟩
  obtain ⟨w, hw, hfa⟩ := ha
  obtain ⟨w', hw', hfb⟩ := hb
  exact hab ((hfa.symm.trans (hx w hw)).trans ((hx w' hw').symm.trans hfb))

theorem chain (s : Multiset X) (p q : X) (h : ℕ) (hq : f (s + (h + 1) • ({q} : Multiset X)) ≠ p) :
    ∀ i j : ℕ, i + j = h + 1 →
      f (s + i • ({p} : Multiset X) + j • ({q} : Multiset X)) = p →
      ∃ u : Multiset X, Multiset.card u = h ∧ f ({p} + (s + u)) = p ∧ f ({q} + (s + u)) ≠ p := by
  intro i
  induction i with
  | zero =>
    intro j hj hf
    exfalso
    have hj' : j = h + 1 := by omega
    subst hj'
    exact hq (val_of_eq hf (by tops_ms))
  | succ i ih =>
    intro j hj hf
    by_cases hstep : f (s + i • ({p} : Multiset X) + (j + 1) • ({q} : Multiset X)) = p
    · exact ih (j + 1) (by omega) hstep
    · refine ⟨i • ({p} : Multiset X) + j • ({q} : Multiset X), by tops_cd, ?_, ?_⟩
      · exact val_of_eq hf (by tops_ms)
      · intro hc
        exact hstep (val_of_eq hc (by tops_ms))

/-- No report is a safe manipulation when the known ballots are open. -/
theorem not_safe_of_open (hWM : WinnerMonotone n f) {s : Multiset X}
    (hk : Multiset.card s < n) (ho : IsOpen n f s) (r : Pref X) (q : X) :
    ¬ SafeManipulation n f r s q := by
  rintro ⟨hsafe, u0, hu0, hprof⟩
  by_cases hqt : q = r.top
  · subst hqt
    exact hprof (r.refl _)
  · obtain ⟨h, hh⟩ : ∃ h, Multiset.card s + (h + 1) = n := ⟨n - Multiset.card s - 1, by omega⟩
    have hp := reach_rep hWM hh (ho r.top)
    have hq := reach_rep hWM hh (ho q)
    have hq' : f (s + (h + 1) • ({q} : Multiset X)) ≠ r.top := by
      rw [hq]
      exact hqt
    have hstart : f (s + (h + 1) • ({r.top} : Multiset X) + 0 • ({q} : Multiset X)) = r.top := by
      exact val_of_eq hp (by tops_ms)
    obtain ⟨u, hu, hfp, hfq⟩ := chain s r.top q h hq' (h + 1) 0 (by omega) hstart
    have hR := hsafe u (by omega)
    rw [hfp] at hR
    exact r.top_strict _ hfq hR

/-- No report is a safe manipulation when the known ballots are decided. -/
theorem not_safe_of_decided {s : Multiset X} (hd : IsDecided n f s) (r : Pref X) (q : X) :
    ¬ SafeManipulation n f r s q := by
  rintro ⟨_, u, hu, hprof⟩
  obtain ⟨x, hx⟩ := hd
  have e1 : ({q} : Multiset X) + (s + u) = s + ({q} + u) := by tops_ms
  have e2 : ({r.top} : Multiset X) + (s + u) = s + ({r.top} + u) := by tops_ms
  have h1 := hx ({q} + u) (by tops_cd)
  have h2 := hx ({r.top} + u) (by tops_cd)
  have hRx : r.R (f ({r.top} + (s + u))) (f ({q} + (s + u))) := by
    rw [e1, e2, h1, h2]
    exact r.refl x
  exact hprof hRx

theorem const_of_no_pivot {s : Multiset X} {p : X}
    (hall : ∀ (q : X) (u : Multiset X), Multiset.card s + Multiset.card u + 1 = n →
      f ({p} + (s + u)) = f ({q} + (s + u))) :
    ∀ (w : Multiset X) (j : ℕ), Multiset.card s + j + Multiset.card w = n →
      f (s + j • ({p} : Multiset X) + w) = f (s + (j + Multiset.card w) • ({p} : Multiset X)) := by
  intro w
  induction w using Multiset.induction_on with
  | empty =>
    intro j _
    simp
  | cons a w ih =>
    intro j hc
    have ec : a ::ₘ w = {a} + w := (Multiset.singleton_add a w).symm
    rw [ec] at hc ⊢
    have e1 : s + j • ({p} : Multiset X) + ({a} + w) = {a} + (s + (j • ({p} : Multiset X) + w)) := by
      tops_ms
    have e2 : ({p} : Multiset X) + (s + (j • ({p} : Multiset X) + w))
        = s + (j + 1) • ({p} : Multiset X) + w := by tops_ms
    have e3 : s + (j + Multiset.card ({a} + w)) • ({p} : Multiset X)
        = s + (j + 1 + Multiset.card w) • ({p} : Multiset X) := by
      rw [Multiset.card_add, Multiset.card_singleton]
      tops_ms
    have hstep := hall a (j • ({p} : Multiset X) + w) (by tops_cd)
    have hih := ih (j + 1) (by tops_cd)
    rw [e1, ← hstep, e2, hih, e3]

open Classical in
/-- Utility `2` at `p`, `1` at `y`, `0` elsewhere. -/
noncomputable def util2 (p y a : X) : ℕ := if a = p then 2 else if a = y then 1 else 0

theorem util2_lt (p y : X) : ∀ z, z ≠ p → util2 p y z < util2 p y p := by
  intro z hz
  have h1 : util2 p y p = 2 := by
    unfold util2
    split
    · rfl
    · rename_i h
      exact absurd rfl h
  have h2 : util2 p y z ≤ 1 := by
    unfold util2
    split
    · rename_i h
      exact absurd h hz
    · split <;> omega
  omega

theorem util2_second {p y : X} (h : y ≠ p) : util2 p y y = 1 := by
  unfold util2
  split
  · rename_i h'
    exact absurd h' h
  · split
    · rfl
    · rename_i h'
      exact absurd rfl h'

theorem util2_other {p y a : X} (h1 : a ≠ p) (h2 : a ≠ y) : util2 p y a = 0 := by
  unfold util2
  split
  · rename_i h'
    exact absurd h' h1
  · rfl

/-- Top `p`, then `y`, then everything else in one indifference class. -/
noncomputable def twoStep (p y : X) : Pref X := Pref.ofUtility (util2 p y) p (util2_lt p y)

/-- When the known ballots are partial some voter has a safe manipulation. -/
theorem exists_safe_of_partial (hWM : WinnerMonotone n f) {s : Multiset X}
    (hp : IsPartial n f s) :
    ∃ (r : Pref X) (q : X), SafeManipulation n f r s q := by
  obtain ⟨hno, hnd⟩ := hp
  obtain ⟨p, hpr⟩ : ∃ p, ¬ Reach n f s p := by
    by_contra hcon
    exact hno (fun x => by
      by_contra hx
      exact hcon ⟨x, hx⟩)
  have hnp : ∀ (z : X) (u : Multiset X), Multiset.card s + Multiset.card u + 1 = n →
      f ({z} + (s + u)) ≠ p := by
    intro z u hu hfz
    apply hpr
    exact ⟨{z} + u, by tops_cd, val_of_eq hfz (by tops_ms)⟩
  obtain ⟨q, u, hu, hne⟩ : ∃ (q : X) (u : Multiset X),
      Multiset.card s + Multiset.card u + 1 = n ∧ f ({p} + (s + u)) ≠ f ({q} + (s + u)) := by
    by_contra hcon
    have hall : ∀ (q : X) (u : Multiset X), Multiset.card s + Multiset.card u + 1 = n →
        f ({p} + (s + u)) = f ({q} + (s + u)) := by
      intro q u hu
      by_contra hne
      exact hcon ⟨q, u, hu, hne⟩
    apply hnd
    refine ⟨f (s + (n - Multiset.card s) • ({p} : Multiset X)), ?_⟩
    intro w hw
    have h1 := const_of_no_pivot hall w 0 (by omega)
    have e1 : s + 0 • ({p} : Multiset X) + w = s + w := by tops_ms
    have e2 : 0 + Multiset.card w = n - Multiset.card s := by omega
    rw [e1, e2] at h1
    exact h1
  have hyp : f ({q} + (s + u)) ≠ p := hnp q u hu
  have hxp : f ({p} + (s + u)) ≠ p := hnp p u hu
  have hwy : f ({f ({q} + (s + u))} + (s + u)) = f ({q} + (s + u)) := hWM q (s + u) (by tops_cd)
  refine ⟨twoStep p (f ({q} + (s + u))), f ({q} + (s + u)), ?_, ?_⟩
  · intro u' hu'
    show util2 p (f ({q} + (s + u))) (f ({p} + (s + u')))
      ≤ util2 p (f ({q} + (s + u))) (f ({f ({q} + (s + u))} + (s + u')))
    by_cases hc : f ({p} + (s + u')) = f ({q} + (s + u))
    · have hw := hWM p (s + u') (by tops_cd)
      rw [hc] at hw
      exact Nat.le_of_eq (by rw [hw, hc])
    · rw [util2_other (hnp p u' hu') hc]
      exact Nat.zero_le _
  · refine ⟨u, hu, ?_⟩
    show ¬ util2 p (f ({q} + (s + u))) (f ({f ({q} + (s + u))} + (s + u)))
      ≤ util2 p (f ({q} + (s + u))) (f ({p} + (s + u)))
    rw [hwy, util2_second hyp, util2_other hxp hne]
    omega

/-- **Theorem 1.** For `k < n`, a safe manipulation with `k` known ballots
exists if and only if some list of `k` ballots is partial. -/
theorem manipulable_iff_partial (hWM : WinnerMonotone n f) {k : ℕ} (hk : k < n) :
    KnownManipulable n f k ↔ ∃ s : Multiset X, Multiset.card s = k ∧ IsPartial n f s := by
  constructor
  · rintro ⟨r, s, q, hs, hsafe⟩
    refine ⟨s, hs, ?_, ?_⟩
    · intro ho
      exact not_safe_of_open hWM (by omega) ho r q hsafe
    · intro hd
      exact not_safe_of_decided hd r q hsafe
  · rintro ⟨s, hs, hp⟩
    obtain ⟨r, q, hsafe⟩ := exists_safe_of_partial hWM hp
    exact ⟨r, s, q, hs, hsafe⟩

end TopsVote

#print axioms TopsVote.Reach
#print axioms TopsVote.IsOpen
#print axioms TopsVote.IsDecided
#print axioms TopsVote.IsPartial
#print axioms TopsVote.push
#print axioms TopsVote.reach_rep
#print axioms TopsVote.not_decided_of_reach
#print axioms TopsVote.chain
#print axioms TopsVote.not_safe_of_open
#print axioms TopsVote.not_safe_of_decided
#print axioms TopsVote.const_of_no_pivot
#print axioms TopsVote.util2
#print axioms TopsVote.util2_lt
#print axioms TopsVote.util2_second
#print axioms TopsVote.util2_other
#print axioms TopsVote.twoStep
#print axioms TopsVote.exists_safe_of_partial
#print axioms TopsVote.manipulable_iff_partial
