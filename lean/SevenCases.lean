import SevenOptima

/-! The two events on an isolated triple and triples in its complement. -/
namespace SevenCoupons
noncomputable section
open Finset

def cross (x : Triple) : Event := fun a b _ => mass x a * (1 - mass x b)

def distinctPair (x : Triple) : Event :=
  fun a b c => mass x a * ((1 - mass x b) * ((1 - mass x c) - mass b c))

def eventsAt (x a b c : Triple) : Prop :=
  omitted a b c = rotations (cross x) a b c ∧
    drawn a b c = rotations (distinctPair x) a b c

theorem rotate_events (x a b c : Triple) (h : eventsAt x b c a) : eventsAt x a b c := by
  have hj : joined b c a = joined a b c := by
    unfold joined
    rw [union_comm _ a.val, ← union_assoc]
  unfold eventsAt omitted drawn rotations at *
  rw [common_cycle, hj] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

theorem anchor_events (p : Law) (x b c : Triple) (hi : Isolated p x)
    (hb : 0 < p b) (hc : 0 < p c) : eventsAt x x b c := by
  have hu := joined_size x b c
  have hr := possible x b c
  unfold regions at hr
  by_cases eb : b = x
  · subst b
    by_cases ec : c = x
    · subst c
      have hc' : common x x x = 3 := by simp [common, x.property]
      have hj : joined x x x = 3 := by simp [joined, x.property]
      norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, hc', hj]
    · have hh := hi c hc ec
      have hs := meet_self x
      have hk : common x x c = 0 := by omega
      have hj : joined x x c ≠ 7 := by omega
      norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, ec, Ne.symm ec, hk, hj]
  have hm := hi b hb eb
  have hk : common x b c = 0 := by omega
  by_cases ec : c = x
  · subst c
    have hs := meet_self x
    have hj : joined x b x ≠ 7 := by omega
    norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, eb, Ne.symm eb, hk, hj]
  have hn := hi c hc ec
  by_cases ebc : b = c
  · subst c
    have hs := meet_self b
    have hj : joined x b b ≠ 7 := by omega
    norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, eb, Ne.symm eb, hk, hj]
  have hne := mt (full_meet b c).mp ebc
  have hl := meet_le b c
  have hj : joined x b c = 7 := by omega
  norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, eb, Ne.symm eb,
    ec, Ne.symm ec, ebc, hk, hj]

theorem isolated_events (p : Law) (x a b c : Triple) (hi : Isolated p x)
    (ha : 0 < p a) (hb : 0 < p b) (hc : 0 < p c) : eventsAt x a b c := by
  by_cases ea : a = x
  · subst a
    exact anchor_events p x b c hi hb hc
  by_cases eb : b = x
  · subst b
    exact rotate_events _ _ _ _ (anchor_events p x c a hi hc ha)
  by_cases ec : c = x
  · subst c
    exact rotate_events _ _ _ _ (rotate_events _ _ _ _ (anchor_events p x a b hi ha hb))
  have ht := complement_area x a b c (hi a ha ea) (hi b hb eb) (hi c hc ec)
  have hj : joined a b c ≠ 7 := by omega
  have hk : common a b c ≠ 0 := ht.2.ne'
  norm_num [eventsAt, omitted, drawn, rotations, cross, distinctPair, mass, Ne.symm ea, Ne.symm eb,
    Ne.symm ec, hk, hj]

theorem cube_active (p : Law) (f g : Event) (hp : Distribution p)
    (ha : ∀ a b c, 0 < p a → 0 < p b → 0 < p c → f a b c = g a b c) :
    cube p f = cube p g := by
  apply avg_active _ _ _ hp
  intro a h₁
  apply avg_active _ _ _ hp
  intro b h₂
  exact avg_active _ _ _ hp (fun c h₃ => ha a b c h₁ h₂ h₃)

theorem avg_times (p f : Law) (c : ℝ) :
    avg p (fun y => f y * c) = avg p f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem omit_sufficient (p : Law) (hp : Distribution p) (h : OmitForm p) :
    cube p omitted = 3 / 4 := by
  obtain ⟨x,hi,hx⟩ := h
  rw [cube_active p omitted (rotations (cross x)) hp
    (fun a b c ha hb hc => (isolated_events p x a b c hi ha hb hc).1), cube_rotations]
  unfold cube quad cross
  simp only [avg_const p hp.total, avg_scale, avg_sub, avg_mass, avg_times, hx]
  norm_num

theorem draw_sufficient (p : Law) (hp : Distribution p) (h : DrawForm p) :
    cube p drawn = 1 / 3 := by
  obtain ⟨x,hi,hx,hm⟩ := h
  rw [cube_active p drawn (rotations (distinctPair x)) hp
    (fun a b c ha hb hc => (isolated_events p x a b c hi ha hb hc).2), cube_rotations]
  have hq : avg p (fun b => (1 - mass x b) * ((1 - p x) - p b)) =
      avg p (fun b => (1 - mass x b) * ((1 - p x) - 1 / 6)) := by
    apply avg_active _ _ _ hp
    intro b hb
    by_cases e : b = x
    · simp [e, mass]
    · rw [hm b hb e]
  unfold cube quad distinctPair
  simp only [avg_scale, avg_sub, avg_const p hp.total, avg_mass, hq, avg_times]
  rw [hx]
  norm_num

end
end SevenCoupons
