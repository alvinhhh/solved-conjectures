import ParikhMarginal

/-! Split occurrences of the reversed pairs and triples at the four markers. -/
namespace ParikhDistance
open Letter

def leftCost (L R : Word) := occ [c,b] R + occ [c] L * occ [b] R
def rightCost (T U : Word) := occ [c,b] T + occ [b] U * occ [c] T

theorem back_total (L R M T U : Word) :
    occ [c,b] (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U) =
      occ [c,b] L + occ [c,b] U + leftCost L R + rightCost T U +
      (occ [c] L + occ [c] R) * occ [b] M +
      (occ [b] T + occ [b] U) * occ [c] M + occ [c,b] M +
      (occ [b] T + occ [b] U) * (occ [c] L + occ [c] R) := by
  simp [app1, app2, occ_cons, leftCost, rightCost]
  ring

private theorem no_cba {w : Word} (h : Plain w) : occ [c,b,a] w = 0 :=
  vanish [c,b,a] (by simp) h.1

private theorem no_ba {w : Word} (h : Plain w) : occ [b,a] w = 0 :=
  vanish [b,a] (by simp) h.1

theorem back_left (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U) :
    occ [c,b,a] (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U) =
      leftCost L R + (occ [c] L + occ [c] R) * occ [b] M +
      2*occ [c,b] L + occ [c,b] M := by
  simp [app1, app2, app3, occ_cons, leftCost, hR.1, hM.1, hT.1, hU.1,
    no_ba hR, no_ba hM, no_ba hT, no_ba hU,
    no_cba hL, no_cba hR, no_cba hM, no_cba hT, no_cba hU]
  ring

private theorem no_dcb {w : Word} (h : Plain w) : occ [d,c,b] w = 0 :=
  vanish [d,c,b] (by simp) h.2

private theorem no_dc {w : Word} (h : Plain w) : occ [d,c] w = 0 :=
  vanish [d,c] (by simp) h.2

theorem back_right (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U) :
    occ [d,c,b] (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U) =
      rightCost T U + (occ [b] T + occ [b] U) * occ [c] M +
      2*occ [c,b] U + occ [c,b] M := by
  simp [app1, app2, app3, occ_cons, rightCost, hL.2, hR.2, hM.2, hT.2,
    no_dc hL, no_dc hR, no_dc hM, no_dc hT,
    no_dcb hL, no_dcb hR, no_dcb hM, no_dcb hT, no_dcb hU]
  ring

end ParikhDistance
