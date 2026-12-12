import ParikhMarkers
import Mathlib.Tactic.Linarith

/-! Recover the inversion count in the middle block of an alternating marker order. -/
namespace ParikhDistance
open Letter

private theorem absent {x : Letter} {w : Word} (h : occ [x] w = 0) (l r : Word) :
    occ (l ++ x::r) w = 0 := by
  induction w generalizing l with
  | nil => cases l <;> rfl
  | cons y w ih =>
    have hy : y ≠ x := by
      intro he
      subst y
      simp [occ_cons] at h
    have hw : occ [x] w = 0 := by simpa [occ_cons, hy] using h
    cases l with
    | nil => simp [occ_cons, hy, show occ (x::r) w = 0 from ih hw []]
    | cons z l =>
      have h₁ : occ (z::(l ++ x::r)) w = 0 := ih hw (z::l)
      simp [occ_cons, h₁, ih hw l]

private def balance (w M : Word) : Prop :=
    4 * occ [b] w * occ [c] w + occ [a,b] w * occ [c,d] w +
      2 * occ [a,b,c] w + 2 * occ [b,c,d] w + occ [b,c] M =
    2 * occ [a,b] w * occ [c] w + 2 * occ [b] w * occ [c,d] w +
      4 * occ [b,c] w + occ [a,b,c,d] w + occ [b] M * occ [c] M

private theorem middle (K M V : Word)
    (ha : occ [a] K = 1) (hd : occ [d] K = 0) (hm : Plain M)
    (ha' : occ [a] V = 0) (hd' : occ [d] V = 1) :
    balance (K ++ [d] ++ M ++ [a] ++ V) M := by
  have k₂ : occ [c,d] K = 0 := absent hd [c] []
  have k₃ : occ [b,c,d] K = 0 := absent hd [b,c] []
  have k₄ : occ [a,b,c,d] K = 0 := absent hd [a,b,c] []
  have m₂ : occ [a,b] M = 0 := absent hm.1 [] [b]
  have m₃ : occ [a,b,c] M = 0 := absent hm.1 [] [b,c]
  have m₄ : occ [a,b,c,d] M = 0 := absent hm.1 [] [b,c,d]
  have n₂ : occ [c,d] M = 0 := absent hm.2 [c] []
  have n₃ : occ [b,c,d] M = 0 := absent hm.2 [b,c] []
  have v₂ : occ [a,b] V = 0 := absent ha' [] [b]
  have v₃ : occ [a,b,c] V = 0 := absent ha' [] [b,c]
  have v₄ : occ [a,b,c,d] V = 0 := absent ha' [] [b,c,d]
  simp [balance, app1, app2, app3, app4, occ_cons, ha, hm.1, hm.2, hd',
    k₂, k₃, k₄, m₂, m₃, m₄, n₂, n₃, v₂, v₃, v₄]
  ring

private theorem evaluate {u : ℕ} {w M : Word} (h : Target u (2*u+5) w)
    (e : balance w M) : 2*u*u + occ [b,c] M = occ [b] M * occ [c] M := by
  unfold balance at e
  rw [h.nb, h.nc, h.nab, h.ncd] at e
  nlinarith only [e, h.nbc, h.nabc, h.nbcd, h.nabcd]

theorem center {u : ℕ} (L R M T U : Word) (hL : Plain L) (hR : Plain R)
    (hM : Plain M) (hT : Plain T) (hU : Plain U)
    (h : Target u (2*u+5) (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U)) :
    2*u*u + occ [b,c] M = occ [b] M * occ [c] M := by
  apply evaluate h
  have e := middle (L ++ [a] ++ R) M (T ++ [d] ++ U)
    (by simp [app1, occ_cons, hL.1, hR.1])
    (by simp [app1, occ_cons, hL.2, hR.2]) hM
    (by simp [app1, occ_cons, hT.1, hU.1])
    (by simp [app1, occ_cons, hT.2, hU.2])
  simpa only [List.append_assoc] using e

end ParikhDistance
