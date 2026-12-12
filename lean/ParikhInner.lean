import ParikhMarkers
import Mathlib.Tactic.Linarith

/-! The two a's cannot both precede the two d's. -/
namespace ParikhDistance
open Letter

private theorem no_d (w : Word) (h : occ [d] w = 0) :
    occ [c,d] w = 0 ∧ occ [b,c,d] w = 0 ∧ occ [a,b,c,d] w = 0 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [occ_cons] at h
    have hd : occ [d] w = 0 := by omega
    obtain ⟨h1, h2, h3⟩ := ih hd
    simp [occ_cons, hd, h1, h2, h3]

private theorem no_a (w : Word) (h : occ [a] w = 0) :
    occ [a,b] w = 0 ∧ occ [a,b,c] w = 0 ∧ occ [a,b,c,d] w = 0 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [occ_cons, occ_nil] at h
    have hx : x ≠ a := by
      intro he
      rw [ite_eq_left he] at h
      omega
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    simp [occ_cons, hx, h1, h2, h3]

private theorem separated {u : ℕ} (hu : 1 ≤ u) (l r : Word)
    (ha : occ [a] l = 2) (hd : occ [d] r = 2)
    (hl : occ [d] l = 0) (hr : occ [a] r = 0)
    (h : Target u (2*u+5) (l ++ r)) : False := by
  obtain ⟨hcd, hbcd, hleft⟩ := no_d l hl
  obtain ⟨hab, habc, hright⟩ := no_a r hr
  let w := l ++ r
  have identity :
      4 * occ [b] w * occ [c] w + occ [a,b] w * occ [c,d] w +
        2 * occ [a,b,c] w + 2 * occ [b,c,d] w =
      2 * occ [a,b] w * occ [c] w + 2 * occ [b] w * occ [c,d] w +
        4 * occ [b,c] w + occ [a,b,c,d] w := by
    unfold w
    simp only [app1, app2, app3, app4, ha, hd, hcd, hbcd, hleft, hab, habc, hright]
    ring
  unfold w at identity
  rw [h.nb, h.nc, h.nab, h.ncd] at identity
  have hs : 0 < u*u := Nat.mul_pos hu hu
  linarith only [identity, h.nbc, h.nabc, h.nbcd, h.nabcd, hs]

theorem impossible {u : ℕ} (hu : 1 ≤ u) (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U) :
    ¬ Target u (2*u+5) (L ++ [a] ++ R ++ [a] ++ M ++ [d] ++ T ++ [d] ++ U) := by
  intro h
  apply separated hu (L ++ [a] ++ R ++ [a] ++ M) ([d] ++ T ++ [d] ++ U)
  · simp [app1, hL.1, hR.1, hM.1, occ_cons]
  · simp [app1, hT.2, hU.2, occ_cons]
  · simp [app1, hL.2, hR.2, hM.2, occ_cons]
  · simp [app1, hT.1, hU.1, occ_cons]
  · simpa only [List.append_assoc] using h

end ParikhDistance
