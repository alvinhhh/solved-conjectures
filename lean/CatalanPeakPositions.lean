import CatalanPaths

namespace CatalanPeaks
open List CatalanReturn

/-- Descents in the actual letters, with `seen` letters before this word.
A strict decrease from the first letter to the second is recorded at `seen + 1`.
Thus positions refer to the larger letter and are one-based when `seen = 0`. -/
def descentPositionsFrom (seen : ℕ) : Word → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: w =>
      (if b < a then [seen + 1] else []) ++
        descentPositionsFrom (seen + 1) (b :: w)

def descentPositions (w : Word) : List ℕ := descentPositionsFrom 0 w

/-- For each run pair `(a,b)` with `b < a`, record the number of up-steps
through that peak. The recursion retains the left-to-right order of peaks. -/
def nonweakPeakPositionsFrom (seen : ℕ) : Mountains → List ℕ
  | [] => []
  | (a,b) :: p =>
      (if b < a then [seen + a] else []) ++
        nonweakPeakPositionsFrom (seen + a) p

def nonweakPeakPositions (p : Mountains) : List ℕ :=
  nonweakPeakPositionsFrom 0 p

theorem descentPositionsFrom_zero (seen : ℕ) (w : Word) :
    descentPositionsFrom seen (0 :: w) = descentPositionsFrom (seen + 1) w := by
  cases w with
  | nil => rfl
  | cons a w => simp [descentPositionsFrom]

theorem descentPositionsFrom_lift (seen : ℕ) (w : Word) :
    descentPositionsFrom seen (liftWord w) = descentPositionsFrom seen w := by
  unfold liftWord
  induction w generalizing seen with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w =>
          have hcmp : Nat.succ b < Nat.succ a ↔ b < a := by omega
          change
            (if Nat.succ b < Nat.succ a then [seen + 1] else []) ++
                descentPositionsFrom (seen + 1) ((b :: w).map Nat.succ) =
              (if b < a then [seen + 1] else []) ++
                descentPositionsFrom (seen + 1) (b :: w)
          simp only [hcmp, ih]

theorem validWord_starts_zero {w : Word} (hw : ValidWord w) :
    ∃ v, w = 0 :: v := by
  cases w with
  | nil => exact (hw.2.2 rfl).elim
  | cons a v =>
      have hc := hw.1
      change a ≤ 0 ∧ Fits (a + 1) v at hc
      have ha : a = 0 := by omega
      subst a
      exact ⟨v, rfl⟩

theorem descentPositionsFrom_ones (seen k : ℕ) (v : Word) :
    descentPositionsFrom seen (replicate (k + 1) 1 ++ 0 :: v) =
      [seen + k + 1] ++ descentPositionsFrom (seen + k + 1) (0 :: v) := by
  induction k generalizing seen with
  | zero => simp [replicate_succ, descentPositionsFrom]
  | succ k ih =>
      have hstep :
          descentPositionsFrom seen (replicate (k + 1 + 1) 1 ++ 0 :: v) =
            descentPositionsFrom (seen + 1) (replicate (k + 1) 1 ++ 0 :: v) := by
        simp only [replicate_succ, List.cons_append, descentPositionsFrom,
          Nat.lt_irrefl, ite_false, List.nil_append]
      change
        descentPositionsFrom seen (replicate (k + 1 + 1) 1 ++ 0 :: v) =
          [seen + (k + 1) + 1] ++
            descentPositionsFrom (seen + (k + 1) + 1) (0 :: v)
      rw [hstep, ih]
      have hshift : (seen + 1) + k + 1 = seen + (k + 1) + 1 := by omega
      rw [hshift]

theorem descentPositionsFrom_wrap_none (seen : ℕ) (w : Word) :
    descentPositionsFrom seen (wrap none w) = descentPositionsFrom (seen + 1) w := by
  change descentPositionsFrom seen (0 :: (liftWord [] ++ w)) = _
  simpa only [liftWord, List.map_nil, List.nil_append] using
    descentPositionsFrom_zero seen w

theorem descentPositionsFrom_wrap_zero (seen : ℕ) (w : Word) :
    descentPositionsFrom seen (wrap (some 0) w) =
      descentPositionsFrom (seen + 1) w := by
  change descentPositionsFrom seen (0 :: (liftWord w ++ [])) = _
  rw [List.append_nil, descentPositionsFrom_zero, descentPositionsFrom_lift]

theorem descentPositionsFrom_wrap_positive
    (seen h : ℕ) (w : Word) (hw : ValidWord w) :
    descentPositionsFrom seen (wrap (some (h + 1)) w) =
      [seen + (h + 2)] ++ descentPositionsFrom (seen + (h + 2)) w := by
  obtain ⟨v, rfl⟩ := validWord_starts_zero hw
  have hl : liftWord (replicate (h + 1) 0) = replicate (h + 1) 1 := by
    simp [liftWord]
  rw [wrap, node, hl, descentPositionsFrom_zero, descentPositionsFrom_ones]
  have hshift : (seen + 1) + h + 1 = seen + (h + 2) := by omega
  rw [hshift]

theorem nonweakPeakPositionsFrom_append_weak
    (seen : ℕ) (p : Mountains) (a b : ℕ) (hab : a ≤ b) :
    nonweakPeakPositionsFrom seen (p ++ [(a,b)]) =
      nonweakPeakPositionsFrom seen p := by
  induction p generalizing seen with
  | nil =>
      have hnot : ¬ b < a := by omega
      simp [nonweakPeakPositionsFrom, hnot]
  | cons q p ih =>
      rcases q with ⟨c,d⟩
      change
        (if d < c then [seen + c] else []) ++
            nonweakPeakPositionsFrom (seen + c) (p ++ [(a,b)]) =
          (if d < c then [seen + c] else []) ++
            nonweakPeakPositionsFrom (seen + c) p
      rw [ih]

/-- Internal code entries `(t,h)` represent runs `(t+1+h,t+1)`.
This auxiliary list is used only to prove the run-list statement. -/
def peakCodePositionsFrom (seen : ℕ) : Mountains → List ℕ
  | [] => []
  | (t,h) :: l =>
      (if 0 < h then [seen + (t + 1 + h)] else []) ++
        peakCodePositionsFrom (seen + (t + 1 + h)) l

theorem nonweakPeakPositionsFrom_close (seen : ℕ) (x : PeakCode) :
    nonweakPeakPositionsFrom seen (close x) =
      peakCodePositionsFrom seen x.1 := by
  rcases x with ⟨l,s⟩
  change
    nonweakPeakPositionsFrom seen
        ((l.map fun p => (p.1 + 1 + p.2, p.1 + 1)) ++
          [(s + 1, s + 1 + downs l)]) =
      peakCodePositionsFrom seen l
  rw [nonweakPeakPositionsFrom_append_weak seen _ (s + 1)
    (s + 1 + downs l) (by omega)]
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih =>
      rcases p with ⟨t,h⟩
      have hcmp : t + 1 < t + 1 + h ↔ 0 < h := by omega
      change
        (if t + 1 < t + 1 + h then [seen + (t + 1 + h)] else []) ++
            nonweakPeakPositionsFrom (seen + (t + 1 + h))
              (l.map fun p => (p.1 + 1 + p.2, p.1 + 1)) =
          (if 0 < h then [seen + (t + 1 + h)] else []) ++
            peakCodePositionsFrom (seen + (t + 1 + h)) l
      simp only [hcmp, ih]

theorem peakCodePositionsFrom_grow_none (seen : ℕ) (x : PeakCode) :
    peakCodePositionsFrom seen (grow none x).1 =
      peakCodePositionsFrom (seen + 1) x.1 := by
  rcases x with ⟨l,s⟩
  cases l with
  | nil => rfl
  | cons p l =>
      rcases p with ⟨t,h⟩
      change
        (if 0 < h then [seen + ((t + 1) + 1 + h)] else []) ++
            peakCodePositionsFrom (seen + ((t + 1) + 1 + h)) l =
          (if 0 < h then [(seen + 1) + (t + 1 + h)] else []) ++
            peakCodePositionsFrom ((seen + 1) + (t + 1 + h)) l
      have hshift :
          seen + ((t + 1) + 1 + h) = (seen + 1) + (t + 1 + h) := by omega
      rw [hshift]

theorem peakCodePositionsFrom_grow_zero (seen : ℕ) (x : PeakCode) :
    peakCodePositionsFrom seen (grow (some 0) x).1 =
      peakCodePositionsFrom (seen + 1) x.1 := by
  rcases x with ⟨l,s⟩
  rfl

theorem peakCodePositionsFrom_grow_positive (seen h : ℕ) (x : PeakCode) :
    peakCodePositionsFrom seen (grow (some (h + 1)) x).1 =
      [seen + (h + 2)] ++ peakCodePositionsFrom (seen + (h + 2)) x.1 := by
  rcases x with ⟨l,s⟩
  change
    (if 0 < h + 1 then [seen + (0 + 1 + (h + 1))] else []) ++
        peakCodePositionsFrom (seen + (0 + 1 + (h + 1))) l =
      [seen + (h + 2)] ++ peakCodePositionsFrom (seen + (h + 2)) l
  have hp : 0 < h + 1 := by omega
  rw [ite_eq_left hp]
  have hshift : seen + (0 + 1 + (h + 1)) = seen + (h + 2) := by omega
  rw [hshift]

theorem descentPositionsFrom_readWord_code (z : Marks) (seen : ℕ) :
    descentPositionsFrom seen (readWord z) =
      peakCodePositionsFrom seen (makePeaks z).1 := by
  induction z generalizing seen with
  | nil => rfl
  | cons e z ih =>
      cases e with
      | none =>
          change
            descentPositionsFrom seen (wrap none (readWord z)) =
              peakCodePositionsFrom seen (grow none (makePeaks z)).1
          rw [descentPositionsFrom_wrap_none, peakCodePositionsFrom_grow_none, ih]
      | some h =>
          cases h with
          | zero =>
              change
                descentPositionsFrom seen (wrap (some 0) (readWord z)) =
                  peakCodePositionsFrom seen (grow (some 0) (makePeaks z)).1
              rw [descentPositionsFrom_wrap_zero, peakCodePositionsFrom_grow_zero, ih]
          | succ h =>
              change
                descentPositionsFrom seen (wrap (some (h + 1)) (readWord z)) =
                  peakCodePositionsFrom seen (grow (some (h + 1)) (makePeaks z)).1
              rw [descentPositionsFrom_wrap_positive seen h (readWord z) (read_valid z),
                peakCodePositionsFrom_grow_positive, ih]

theorem descentPositions_readWord (z : Marks) :
    descentPositions (readWord z) = nonweakPeakPositions (close (makePeaks z)) := by
  unfold descentPositions nonweakPeakPositions
  rw [nonweakPeakPositionsFrom_close]
  exact descentPositionsFrom_readWord_code z 0

/-- In every nonempty 120-avoiding Catalan word, the ordered positions of
strict adjacent descents are exactly the cumulative ascent lengths at peaks
of `pathOf w` whose ascent is longer than their descent. -/
theorem descentPositions_pathOf {w : Word} (hw : ValidWord w) :
    descentPositions w = nonweakPeakPositions (pathOf w) := by
  have h := descentPositions_readWord (getMarks w)
  rw [read_get w hw] at h
  exact h

end CatalanPeaks
