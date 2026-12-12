import RunBasic

namespace RunLength

variable {α : Type*} {w : ℕ → α} {n : ℕ} {r : Segment} {s : ℕ → ℤ}

structure Mark (w : ℕ → α) (s : ℕ → ℤ) (r : Segment) (i : ℕ) : Prop where
  start : r.a < i
  room : i + r.p ≤ r.b
  rise : ∀ j : ℕ, 0 < j → j < r.p → s i < s (i+j)
  drop : s (i+r.p) < s i
  change : w (i-1) ≠ w i

private lemma interval_min (s : ℕ → ℤ) (a p : ℕ) :
    ∃ i, a ≤ i ∧ i ≤ a+p ∧ ∀ x, a ≤ x → x ≤ a+p → s i ≤ s x := by
  induction p with
  | zero =>
    refine ⟨a, le_rfl, le_rfl, ?_⟩
    intro x hx hy
    obtain rfl : x = a := by omega
    exact le_rfl
  | succ p ih =>
    obtain ⟨i, hi, hi', hmin⟩ := ih
    rcases le_total (s i) (s (a+p.succ)) with h | h
    · refine ⟨i, hi, by omega, ?_⟩
      intro x hx hy
      by_cases hlast : x = a+p.succ
      · exact hlast.symm ▸ h
      exact hmin x hx (by omega)
    · refine ⟨a+p.succ, by omega, le_rfl, ?_⟩
      intro x hx hy
      by_cases hlast : x = a+p.succ
      · rw [hlast]
      exact h.trans (hmin x hx (by omega))

private lemma suffix_drop (hs : SuffixOrder w n s) (hr : IsRun w n r)
    (hord : s (r.a+r.p) < s r.a) (i : ℕ) (ha : r.a ≤ i) (hb : i+r.p ≤ r.b) :
    s (i+r.p) < s i := by
  have hn := hr.bound
  induction i, ha using Nat.le_induction with
  | base => exact hord
  | succ i hi ih =>
    have h := (hs.cancel (i+r.p) i (by omega) (by omega)
      (hr.per i hi (by omega)).symm).mp (ih (by omega))
    rwa [show i.succ+r.p = i+r.p+1 by omega]

-- The middle suffix shares the common prefix of the two outer suffixes.
private lemma between_prefix (hs : SuffixOrder w n s) {x y z k : ℕ}
    (hx : x+k ≤ n) (hy : y+k ≤ n) (hz : z+k ≤ n)
    (hxy : s x < s y) (hyz : s y < s z)
    (heq : ∀ t < k, w (x+t) = w (z+t)) :
    (∀ t < k, w (y+t) = w (x+t)) ∧ s (y+k) < s (z+k) := by
  have step (t : ℕ) (ht : t < k)
      (h₁ : s (x+t) < s (y+t)) (h₂ : s (y+t) < s (z+t)) :
      w (x+t) = w (y+t) :=
    hs.between _ _ _ (by omega) (by omega) (by omega) h₁ h₂ (heq t ht)
  have chain (t : ℕ) (ht : t ≤ k) :
      s (x+t) < s (y+t) ∧ s (y+t) < s (z+t) := by
    induction t with
    | zero => exact ⟨hxy, hyz⟩
    | succ t ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have h := step t ht h₁ h₂
      exact ⟨(hs.cancel (x+t) (y+t) (by omega) (by omega) h).mp h₁,
        (hs.cancel (y+t) (z+t) (by omega) (by omega) (h.symm.trans (heq t ht))).mp h₂⟩
  refine ⟨?_, (chain k le_rfl).2⟩
  intro t ht
  obtain ⟨h₁, h₂⟩ := chain t ht.le
  exact (step t ht h₁ h₂).symm

theorem mark_exists (hs : SuffixOrder w n s) (hr : IsRun w n r) (hp : 2 ≤ r.p)
    (hprim : ∀ i, r.a ≤ i → i+r.p ≤ r.b → Primitive w i r.p)
    (hord : s (r.a+r.p) < s r.a) : ∃ i, Mark w s r i := by
  obtain ⟨i, hai, hi, hmin⟩ := interval_min s r.a r.p
  have hn := hr.bound
  have room : i+r.p ≤ r.b := by have := hr.room; omega
  have start : r.a < i := by
    have h := (hmin (r.a+r.p) (by omega) le_rfl).trans_lt hord
    exact lt_of_le_of_ne hai (fun e => (ne_of_lt h) (congrArg s e.symm))
  have strict (x : ℕ) (hx : r.a ≤ x) (hx' : x < i) : s i < s x :=
    lt_of_le_of_ne (hmin x hx (by omega))
      (fun e => hx'.ne (hs.sep i x (by omega) (by omega) e).symm)
  -- A smaller suffix at distance j forces another one at the complementary
  -- distance k, and equality of the first k letters.
  have reflect (j k : ℕ) (hk : 0 < k) (hjk : j+k = r.p) (h : s (i+j) < s i) :
      (∀ t < k, w (i+t) = w (i+j+t)) ∧ s (i+k) < s i := by
    have hfar : r.a+r.p < i+j :=
      lt_of_not_ge (fun hle => h.not_ge (hmin (i+j) (by omega) hle))
    have hper (t : ℕ) (ht : t < k) : w (i+j+t) = w (i-k+t) := by
      rw [show i+j+t = i-k+t+r.p by omega]
      exact (hr.per _ (by omega) (by omega)).symm
    have hm := between_prefix hs (by omega) (by omega) (by omega) h
      (strict (i-k) (by omega) (by omega)) hper
    rwa [show i-k+k = i by omega] at hm
  have rise (j : ℕ) (hj : 0 < j) (hj' : j < r.p) : s i < s (i+j) := by
    by_contra h
    have hlt := lt_of_le_of_ne (le_of_not_gt h)
      (fun e => (show i+j ≠ i by omega) (hs.sep (i+j) i (by omega) (by omega) e))
    obtain ⟨h₁, hk⟩ := reflect j (r.p-j) (by omega) (by omega) hlt
    have h₂ := (reflect (r.p-j) j hj (by omega) hk).1
    exact hprim i hai room j (r.p-j) hj (by omega) (by omega) h₁ h₂
  refine ⟨i, start, room, rise, suffix_drop hs hr hord i hai room, ?_⟩
  intro he
  have h := (hs.cancel i (i-1) (by omega) (by omega) he.symm).mp
    (strict (i-1) (by omega) (by omega))
  rw [show i-1+1 = i by omega] at h
  exact (rise 1 (by omega) (by omega)).not_gt h

end RunLength
