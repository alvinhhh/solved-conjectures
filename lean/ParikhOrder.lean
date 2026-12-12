import ParikhFirst
import ParikhPrefix
import ParikhFlip

namespace ParikhDistance

open Letter

private theorem split_d {w : Word} (h : occ [d] w = 1) :
    ∃ l r : Word, w = l ++ [d] ++ r ∧ occ [d] l = 0 ∧ occ [d] r = 0 := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    by_cases hx : x = d
    · subst x
      exact ⟨[], w, rfl, rfl, by simpa [occ_cons] using h⟩
    · simp [occ_cons, hx] at h
      obtain ⟨l, r, rfl, hl, hr⟩ := ih h
      exact ⟨x::l, r, rfl, by simp [occ_cons, hx, hl], hr⟩

private theorem before_first {u : ℕ} {s t v : Word} (hs : occ [d] s = 0)
    (ht : occ [d] t = 0) (hv : occ [d] v = 0)
    (h : Target u (2*u+5) (s ++ [d] ++ t ++ [d] ++ v)) : 0 < occ [a] s :=
  first_marker s t v hs ht hv h fun _ _ he => prefix_gap (he ▸ h)

theorem earliest {u : ℕ} {w : Word} (h : Target u (2*u+5) w) :
    ∀ l r : Word, w = l ++ [d] ++ r → 0 < occ [a] l := by
  rintro l r rfl
  have hd := h.nd
  simp [app1, occ_cons] at hd
  by_cases hl : occ [d] l = 0
  · obtain ⟨t, v, rfl, ht, hv⟩ := split_d (show occ [d] r = 1 by omega)
    apply before_first hl ht hv
    simpa only [List.append_assoc] using h
  · obtain ⟨s, t, rfl, hs, ht⟩ := split_d (show occ [d] l = 1 by omega)
    have ha := before_first hs ht (show occ [d] r = 0 by omega) h
    rw [app1, app1]
    omega

theorem latest {u : ℕ} {w : Word} (h : Target u (2*u+5) w) :
    ∀ l r : Word, w = l ++ [a] ++ r → 0 < occ [d] r := by
  rintro l r rfl
  have ha := earliest (flip_target h) (flip r) (flip l) (by
    rw [flip_app, flip_app, List.append_assoc]
    rfl)
  rw [flip_occ] at ha
  exact ha

end ParikhDistance
