import ParikhAppend

namespace ParikhDistance

open Letter

def swap : Letter → Letter
  | a => d
  | b => c
  | c => b
  | d => a

def flip (w : Word) : Word := w.reverse.map swap

private theorem swap_swap (x : Letter) : swap (swap x) = x := by
  cases x <;> rfl

private theorem swap_eq (x y : Letter) : swap x = swap y ↔ x = y := by
  exact ⟨fun h => by simpa only [swap_swap] using congrArg swap h, congrArg swap⟩

theorem flip_flip (w : Word) : flip (flip w) = w := by
  simp [flip, List.map_reverse, List.map_map, Function.comp_def, swap_swap]

theorem flip_app (l r : Word) : flip (l ++ r) = flip r ++ flip l := by
  simp [flip]

theorem flip_run (x : Letter) (n : ℕ) : flip (run x n) = run (swap x) n := by
  simp [flip, run]

private theorem flip_cons (x : Letter) (w : Word) :
    flip (x :: w) = flip w ++ [swap x] := by
  simp [flip]

private theorem occ_snoc (x y : Letter) (t w : Word) :
    occ (t ++ [y]) (w ++ [x]) = occ (t ++ [y]) w + if x = y then occ t w else 0 := by
  induction w generalizing t with
  | nil =>
    cases t with
    | nil => simp [occ_cons]
    | cons q t => simp [occ]
  | cons p w ih =>
    cases t with
    | nil =>
      specialize ih []
      simp only [List.nil_append] at ih
      simp only [List.cons_append, List.nil_append, occ_cons, occ_nil, ih]
      ac_rfl
    | cons q t =>
      have step := ih (q :: t)
      simp only [List.cons_append] at step
      simp only [List.cons_append, occ_cons, step, ih t]
      by_cases hp : p = q <;> by_cases hx : x = y <;>
        simp only [hp, hx, ↓reduceIte] <;> ring

private theorem occ_flip_both (s w : Word) : occ (flip s) (flip w) = occ s w := by
  induction w generalizing s with
  | nil => simp [flip, occ]
  | cons x w ih =>
    cases s with
    | nil => simp [flip]
    | cons y t =>
      rw [flip_cons, flip_cons, occ_snoc, ← flip_cons, ih, ih, occ_cons]
      simp only [swap_eq]

theorem flip_occ (s w : Word) : occ s (flip w) = occ (flip s) w := by
  simpa only [flip_flip] using occ_flip_both (flip s) w

theorem flip_target {u N : ℕ} {w : Word} (h : Target u N w) : Target u N (flip w) := by
  constructor <;> rw [flip_occ]
  · exact h.nd
  · exact h.nc
  · exact h.nb
  · exact h.na
  · exact h.ncd
  · exact h.nab
  · exact h.nbc
  · exact h.nbcd
  · exact h.nabc
  · exact h.nabcd

end ParikhDistance
