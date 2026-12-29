import TrapTilt
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace RootGame

def prize (z : ℝ) := (1 + z) * (2 - z) / 3

theorem base_prize (z : ℝ) (l : 0 ≤ z) (h : z ≤ 1 / 2) :
    268 / 375 ≤ 134 / 125 * prize z := by
  unfold prize
  linarith only [mul_nonneg l (show 0 ≤ 1 - z by linarith)]

theorem capped {s μ : ℝ} (b a c : ℝ) (hs : 0 ≤ s) (hc : s ≤ c)
    (hb : 0 ≤ b) (h : b * s + (1 - a) ≤ μ) (m : 2 * b * c ≤ a) :
    s * (1 - μ) ≤ c * (a - b * c) := by
  have t := mul_le_mul_of_nonneg_left hc hb
  have q : 0 ≤ (c-s) * (a-b*(s+c)) :=
    mul_nonneg (sub_nonneg.mpr hc) (by linarith only [t, m])
  linarith only [q, mul_le_mul_of_nonneg_left h hs]

theorem peak {s μ : ℝ} (b a U : ℝ) (hs : 0 ≤ s) (hb : 0 < b)
    (h : b * s + (1 - a) ≤ μ) (m : a^2 ≤ 4*b*U) : s * (1 - μ) ≤ U := by
  calc
    _ ≤ s * (a - b*s) := mul_le_mul_of_nonneg_left (by linarith only [h]) hs
    _ ≤ U := by
      apply le_of_mul_le_mul_left _ (show 0 < 4 * b by linarith only [hb])
      linarith only [sq_nonneg (2*b*s-a), m]

theorem uniform_cap (s z : ℝ) (hs : 0 ≤ s) (l : 1 / 8 ≤ z) (h : z ≤ 1 / 2) :
    s * (1 - s / 3) ≤ 134 / 125 * prize z := by
  refine peak (1/3) 1 _ hs (by norm_num) (by linarith) ?_
  unfold prize
  linarith only [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 7/8 - z by linarith)]

/-- A cost certificate for attacks too large for one bundle. -/
def Blocked (s r t z : ℝ) : Prop :=
  1 + z < s → s ≤ 3 - (3 - r) * (1 - 2*z) ∧ s ≤ t ∧ r * (1 - 2*z) ≤ t

def shade (b θ s r t : ℝ) :=
    b*s + (1/3-b) * ((1-θ)*t + θ*r)

theorem fixed_cap (s r t z : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (natural : r = 0 ∨ r = 1 ∨ 2 ≤ r)
    (hu : z ≤ 3 / 500) (blocked : Blocked s r t z) :
    s * (1 - shade (2/7) 1 s r t) ≤ 134 / 125 * (84 / 125) := by
  unfold shade
  by_cases h : s ≤ 1 + z
  · refine (capped (2/7) 1 (503/500) hs (by linarith only [hu, h])
      (by norm_num) (by linarith only [hr]) (by norm_num)).trans ?_
    norm_num
  have q := (blocked (lt_of_not_ge h)).1
  rcases natural with a | a | a
  · rw [a] at q
    linarith only [h, q, hu]
  · rw [a] at q
    refine (capped (2/7) (20/21) (128/125) hs (by linarith only [q, hu])
      (by norm_num) (by linarith only [a]) (by norm_num)).trans ?_
    norm_num
  · exact peak (2/7) (19/21) _ hs (by norm_num) (by linarith only [a]) (by norm_num)

theorem tilt_cap (z : ℝ) (hz : 3 / 500 ≤ z) (hu : z ≤ 1 / 8) :
    ∃ b θ : ℝ, 0 ≤ b ∧ b ≤ 1/3 ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      ∀ s r t : ℝ, 0 ≤ s → 0 ≤ r → 0 ≤ t → (r = 0 ∨ r = 1 ∨ 2 ≤ r) →
        Blocked s r t z → s * (1 - shade b θ s r t) ≤ 134 / 125 * prize z := by
  let d := 1 + z
  let U := (134/375 : ℝ) * d * (2-z)
  let b := (1 - (134/375 : ℝ)*(2-z)) / d
  let w := 1/3 - b
  let e := max 0 ((1/10-z)/200)
  let m := 1 + 4*z
  let θ := e / (2*z*w)
  have huv : 134 / 125 * prize z = U := by unfold U d prize; ring
  obtain ⟨hb, btop, hw, he, egap, low, high⟩ := tilt z hz hu
  change 0 < b at hb
  change b < 1/3 at btop
  change 0 < w at hw
  change 0 ≤ e at he
  change e ≤ 2*z*w at egap
  change m*(1-m/3+2*e) ≤ U at low
  change (1-2*w*(1-2*z)-2*e)^2 ≤ 4*b*U at high
  have den : 0 < 2*z*w := mul_pos (by linarith) hw
  have pos : 0 ≤ θ := div_nonneg he den.le
  have le : θ ≤ 1 := (div_le_iff₀ den).2 (by rw [one_mul]; exact egap)
  have eq : θ * (2*z*w) = e := div_mul_cancel₀ _ den.ne'
  have dp : 0 < d := by dsimp only [d]; linarith
  have bd : b * d = 1 - (134/375 : ℝ)*(2-z) := div_mul_cancel₀ _ dp.ne'
  have wdef : w = 1/3-b := rfl
  refine ⟨b, θ, hb.le, btop.le, pos, le, ?_⟩
  intro s r t hs hr ht natural blocked
  rw [huv, shade, ← wdef]
  by_cases small : s ≤ d
  · refine (capped b 1 d hs small hb.le ?_ ?_).trans ?_
    · have non := mul_nonneg hw.le (add_nonneg
        (mul_nonneg (sub_nonneg.mpr le) ht) (mul_nonneg pos hr))
      linarith only [non]
    · linarith only [bd, hu]
    · rw [bd]
      unfold U
      exact le_of_eq (by ring)
  obtain ⟨cap, st, rt⟩ := blocked (lt_of_not_ge small)
  rcases natural with a | a | a
  · rw [a] at cap
    change ¬s ≤ 1+z at small
    linarith only [small, cap, hu]
  · rw [a] at cap
    have sm : s ≤ m := by unfold m; linarith only [cap]
    have tt : 0 ≤ w*(1-θ)*(t-s) :=
      mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr le)) (sub_nonneg.mpr st)
    have te : 0 ≤ w*θ*(m-s) :=
      mul_nonneg (mul_nonneg hw.le pos) (sub_nonneg.mpr sm)
    have hmul := congrArg (fun v : ℝ ↦ v*s) wdef
    rw [a]
    unfold m at te
    refine (capped (1/3) (1+2*e) m hs sm (by norm_num)
      (by linarith only [te,tt,eq,hmul]) ?_).trans ?_
    · unfold m
      linarith only [he, hu]
    · linarith only [low]
  · have tr : 2*(1-2*z) ≤ t :=
      (mul_le_mul_of_nonneg_right a (show 0 ≤ 1-2*z by linarith only [hu])).trans rt
    have t₁ := mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr le)) (sub_nonneg.mpr tr)
    have t₂ := mul_nonneg (mul_nonneg hw.le pos) (sub_nonneg.mpr a)
    exact peak b (1-2*w*(1-2*z)-2*e) U hs hb (by linarith only [t₁, t₂, eq]) high

end RootGame
end
