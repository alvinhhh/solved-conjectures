import RunPeriod
import RunSuffix
import RunOrder

namespace RunLength

variable {α : Type*} {w : ℕ → α} {n i : ℕ} {r s : Segment} {f : ℕ → ℤ}

private lemma either_mark (hf : SuffixOrder w n f) (hr : IsRun w n r) (hp : 2 ≤ r.p) :
    ∃ i, Mark w f r i ∨ Mark w (fun x => -f x) r i := by
  have hroom := hr.room
  have hn := hr.bound
  have hne : f (r.a+r.p) ≠ f r.a := by
    intro he
    have := hf.sep (r.a+r.p) r.a (by omega) (by omega) he
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨i, hi⟩ := mark_exists hf hr hp (fun _ => hr.primitive) h
    exact ⟨i, Or.inl hi⟩
  · obtain ⟨i, hi⟩ := mark_exists (reverse_order hf) hr hp
      (fun _ => hr.primitive) (neg_lt_neg h)
    exact ⟨i, Or.inr hi⟩

-- In a fixed order the first drop recovers the period.
private lemma same_mark (hr : IsRun w n r) (hs : IsRun w n s)
    (h : Mark w f r i) (k : Mark w f s i) : r = s := by
  have he : r.p = s.p := by
    rcases lt_trichotomy r.p s.p with hlt | he | hgt
    · exact False.elim ((k.rise r.p hr.pos hlt).not_gt h.drop)
    · exact he
    · exact False.elim ((h.rise s.p hs.pos hgt).not_gt k.drop)
  exact overlap hr hs he h.start.le h.room k.start.le k.room

private lemma opposite_marks (hp : 2 ≤ r.p) (hq : 2 ≤ s.p)
    (h : Mark w f r i) (k : Mark w (fun x => -f x) s i) : False :=
  (neg_lt_neg (h.rise 1 (by omega) hp)).not_gt (k.rise 1 (by omega) hq)

theorem marks (w : ℕ → α) (n : ℕ) : ∃ m : Segment → ℕ,
    (∀ r : Segment, IsRun w n r → 2 ≤ r.p →
      r.a < m r ∧ m r + r.p ≤ r.b ∧ w (m r-1) ≠ w (m r)) ∧
    ∀ r s : Segment, IsRun w n r → IsRun w n s → 2 ≤ r.p → 2 ≤ s.p →
      m r = m s → r = s := by
  obtain ⟨f, hf⟩ := suffix_order w n
  have hex (r : Segment) : ∃ i, IsRun w n r → 2 ≤ r.p →
      Mark w f r i ∨ Mark w (fun x => -f x) r i := by
    by_cases h : IsRun w n r ∧ 2 ≤ r.p
    · obtain ⟨i, hi⟩ := either_mark hf h.1 h.2
      exact ⟨i, fun _ _ => hi⟩
    exact ⟨0, fun hr hp => False.elim (h ⟨hr, hp⟩)⟩
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice hex
  refine ⟨m, ?_, ?_⟩
  · intro r hr hp
    rcases hm r hr hp with h | h <;> exact ⟨h.start, h.room, h.change⟩
  · intro r s hr hs hp hq he
    have h := hm r hr hp
    rw [he] at h
    rcases h with h | h <;> rcases hm s hs hq with k | k
    · exact same_mark hr hs h k
    · exact False.elim (opposite_marks hp hq h k)
    · exact False.elim (opposite_marks hq hp k h)
    · exact same_mark hr hs h k

end RunLength
