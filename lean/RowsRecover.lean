import Mathlib.Tactic.Linarith

/-! Recovering the spaced parameters from two shared integer thresholds. -/
namespace TernaryRows

/-- Twice the first threshold difference minus the second eliminates the
difference in d, since 2(u - 1) = b - 1. -/
private theorem gap_a {a a' b d d' h h' u f g : ℕ} (hb : 7 ≤ b) (hu : 2*u = b+1)
    (hr : h+d' = h'+d)
    (h1 : a*b+(d+f)*u ≤ 3*a*u+h)
    (h4 : 3*a'*u+h' < a'*b+(d'+(f+1))*u)
    (h6 : 3*a*b+h < a*b+(d+(g+1))*b)
    (h7 : a'*b+(d'+g)*b ≤ 3*a'*b+h') : a < a'+8 := by
  by_contra! hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  linarith only [hb, hu, hr, h1, h4, h6, h7, Nat.zero_le k,
    Nat.mul_le_mul_right k hb, congrArg (fun t => k*t) hu,
    congrArg (fun t => d*t) hu, congrArg (fun t => d'*t) hu]

private theorem gap_d {a b d d' h h' g : ℕ} (hb : 7 ≤ b) (hr : h+d' = h'+d)
    (h5 : a*b+(d+g)*b ≤ 3*a*b+h)
    (h8 : 3*a*b+h' < a*b+(d'+(g+1))*b) : d < d'+2 := by
  by_contra! hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  linarith only [hb, hr, h5, h8, Nat.zero_le k, Nat.mul_le_mul_right k hb]

theorem recover {a a' b d d' h h' u f g : ℕ} (hb : 7 ≤ b) (hu : 2*u = b+1)
    (ha : 8 ∣ a) (ha' : 8 ∣ a') (hd : 2 ∣ d) (hd' : 2 ∣ d')
    (hr : h+d' = h'+d)
    (h1 : a*b+(d+f)*u ≤ 3*a*u+h)
    (h2 : 3*a*u+h < a*b+(d+(f+1))*u)
    (h3 : a'*b+(d'+f)*u ≤ 3*a'*u+h')
    (h4 : 3*a'*u+h' < a'*b+(d'+(f+1))*u)
    (h5 : a*b+(d+g)*b ≤ 3*a*b+h)
    (h6 : 3*a*b+h < a*b+(d+(g+1))*b)
    (h7 : a'*b+(d'+g)*b ≤ 3*a'*b+h')
    (h8 : 3*a'*b+h' < a'*b+(d'+(g+1))*b) :
    a = a' ∧ d = d' ∧ h = h' := by
  have hleft := gap_a hb hu hr h1 h4 h6 h7
  have hright := gap_a hb hu hr.symm h3 h2 h8 h5
  have he : a = a' := by omega
  subst a'
  have hlow := gap_d hb hr h5 h8
  have hhigh := gap_d hb hr.symm h7 h6
  omega

end TernaryRows
