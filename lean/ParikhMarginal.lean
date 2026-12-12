import ParikhMarkers

namespace ParikhDistance

open Letter

theorem vanish (p : Word) {x : Letter} {w : Word} (hx : x ∈ p) (h : occ [x] w = 0) :
    occ p w = 0 := by
  induction w generalizing p with
  | nil => cases p <;> simp_all
  | cons t w ih =>
    have he : t ≠ x := by
      rintro rfl
      simp [occ_cons] at h
    simp [occ_cons, he] at h
    cases p with
    | nil => simp at hx
    | cons y p =>
      rw [occ_cons, ih _ hx h, Nat.zero_add]
      by_cases ht : t = y
      · subst y
        rw [ite_eq_left rfl]
        exact ih p ((List.mem_cons.mp hx).resolve_left he.symm) h
      · exact ite_eq_right ht

private theorem no_ab {w : Word} (h : Plain w) : occ [a,b] w = 0 :=
  vanish [a,b] (by simp) h.1

private theorem no_cd {w : Word} (h : Plain w) : occ [c,d] w = 0 :=
  vanish [c,d] (by simp) h.2

theorem margins {u : ℕ} (L R M T U : Word)
    (hL : Plain L) (hR : Plain R) (hM : Plain M) (hT : Plain T) (hU : Plain U)
    (h : Target u (2*u+5) (L ++ [a] ++ R ++ [d] ++ M ++ [a] ++ T ++ [d] ++ U)) :
    occ [b] L = occ [b] T + occ [b] U ∧
    occ [c] U = occ [c] L + occ [c] R ∧
    occ [b] R + occ [b] M + 2*occ [b] L = 2*u+5 ∧
    occ [c] T + occ [c] M + 2*occ [c] U = 2*u+5 := by
  have hb := h.nb
  have hc := h.nc
  have hab := h.nab
  have hcd := h.ncd
  simp [app1, occ_cons] at hb hc
  simp [app1, app2, occ_cons, hL.1, hR.1, hM.1, hT.1,
    no_ab hL, no_ab hR, no_ab hM, no_ab hT, no_ab hU] at hab
  simp [app1, app2, occ_cons, hR.2, hM.2, hT.2, hU.2,
    no_cd hL, no_cd hR, no_cd hM, no_cd hT, no_cd hU] at hcd
  omega

end ParikhDistance
