import FoldVisits

/-! Successive gap coordinates and simultaneous compensation at a boundary. -/
namespace FoldGap

abbrev Word (d : Nat) := Fin d → Nat

/-- Recover the strip length by summing all gaps from i to the last. -/
def strip {d : Nat} (g : Word d) (i : Nat) : Nat :=
  if h : i < d then g ⟨i,h⟩ + strip g (i+1) else 0
termination_by d-i

theorem strip_next {d i : Nat} (g : Word d) (hi : i < d) :
    strip g i = g ⟨i,hi⟩ + strip g (i+1) := by
  rw [strip, dite_eq_left hi]

theorem strip_end {d i : Nat} (g : Word d) (hi : d ≤ i) : strip g i = 0 := by
  rw [strip, dite_eq_right (Nat.not_lt.mpr hi)]

theorem strip_mono {d i : Nat} (g : Word d) (hi : i < d) :
    strip g (i+1) ≤ strip g i := by
  rw [strip_next g hi]
  omega

/-- Combine a residue word and a word of period quotients. -/
def join {d : Nat} (r u : Word d) : Word d := fun k => r k + 2*d*u k

theorem strip_join {d : Nat} (r u : Word d) (i : Nat) :
    strip (join r u) i = strip r i + 2*d*strip u i := by
  by_cases hi : i < d
  · rw [strip_next _ hi, strip_next r hi, strip_next u hi, strip_join r u (i+1),
        Nat.mul_add]
    unfold join
    omega
  · have he := Nat.le_of_not_lt hi
    rw [strip_end _ he, strip_end _ he, strip_end _ he, Nat.mul_zero]
termination_by d-i

def height {d : Nat} (a b : Word d) (i j : Nat) : Nat :=
  1 + visits d j (strip a i) + visits d i (strip b j)

theorem transpose {d : Nat} (a b : Word d) (i j : Nat) :
    height a b i j = height b a j i := by
  unfold height
  omega

/-- A horizontal ascent with no vertical visit to cancel it. -/
def missed {d : Nat} (r s : Word d) (i j : Nat) : Prop :=
  strip r i % (2*d) + (j+1) = d ∧
  visits d i (strip s j) = visits d i (strip s (j+1))

def needs {d : Nat} (r s : Word d) (j : Fin d) : Prop :=
  j.val+1 < d ∧ ∃ i, i < d ∧ missed r s i j.val

open Classical in
noncomputable def forced {d : Nat} (r s : Word d) : Word d :=
  fun j => if needs r s j then 1 else 0

theorem forced_le_iff {d : Nat} (r s : Word d) (j : Fin d) (q : Nat) :
    forced r s j ≤ q ↔ (needs r s j → 0 < q) := by
  by_cases h : needs r s j
  · simp [forced, h, Nat.succ_le_iff]
  · simp [forced, h]

theorem forced_last {d : Nat} (r s : Word d) (j : Fin d) (hj : j.val+1 = d) :
    forced r s j = 0 := by
  have hn : ¬ needs r s j := fun h => (Nat.ne_of_lt h.1) hj
  exact ite_eq_right hn

theorem compensate {x y a b : Nat} {P : Prop}
    (ha : y ≤ x+1 ∧ (x < y ↔ P)) (hm : b ≤ a) (p q t : Nat) :
    1 + (y + 2*p) + (b + 2*q) ≤ 1 + (x + 2*p) + (a + 2*(t+q)) ↔
     (P ∧ a = b → 0 < t) := by
  rw [← ha.2]
  omega

/-- Away from a missed visit the residues suffice. At a missed visit the
positive quotient at this very gap is both necessary and sufficient. -/
theorem cell_criterion {d i : Nat} (r s u v : Word d) (j : Fin d)
    (hi : i < d) (hj : j.val+1 < d) :
    height (join r u) (join s v) i (j.val+1) ≤ height (join r u) (join s v) i j.val ↔
      (missed r s i j.val → 0 < v j) := by
  have hd : 0 < d := by omega
  have hmono := visits_mono hi (strip_mono s j.isLt)
  have ha := ascent hj (strip r i)
  unfold height missed
  rw [strip_join, strip_join, strip_join,
      visits_add_periods hd, visits_add_periods hd, visits_add_periods hd,
      visits_add_periods hd, strip_next v j.isLt]
  exact compensate ha hmono (strip u i) (strip v (j.val+1)) (v j)

def rows {d : Nat} (a b : Word d) : Prop :=
  ∀ j : Fin d, j.val+1 < d → ∀ i, i < d →
    height a b i (j.val+1) ≤ height a b i j.val

/-- A single period at gap j pays for every missed visit across that boundary. -/
theorem rows_criterion {d : Nat} (r s u v : Word d) :
    rows (join r u) (join s v) ↔ ∀ j, forced r s j ≤ v j := by
  constructor
  · intro h j
    apply (forced_le_iff _ _ _ _).mpr
    rintro ⟨hj, i, hi, hm⟩
    exact (cell_criterion r s u v j hi hj).mp (h j hj i hi) hm
  · intro h j hj i hi
    apply (cell_criterion r s u v j hi hj).mpr
    intro hm
    exact (forced_le_iff _ _ _ _).mp (h j) ⟨hj, i, hi, hm⟩

def plane {d : Nat} (a b : Word d) : Prop :=
  rows a b ∧ ∀ j : Fin d, j.val+1 < d → ∀ i, i < d →
    height a b (j.val+1) i ≤ height a b j.val i

theorem plane_transpose {d : Nat} (a b : Word d) :
    plane a b ↔ rows a b ∧ rows b a := by
  unfold plane rows
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h, ?_⟩
    intro j hj i hi
    rw [transpose b a, transpose b a]
    exact k j hj i hi
  · rintro ⟨h, k⟩
    refine ⟨h, ?_⟩
    intro j hj i hi
    rw [transpose a b, transpose a b]
    exact k j hj i hi

theorem plane_criterion {d : Nat} (r s u v : Word d) :
    plane (join r u) (join s v) ↔
      (∀ j, forced s r j ≤ u j) ∧ (∀ j, forced r s j ≤ v j) := by
  rw [plane_transpose, rows_criterion, rows_criterion, and_comm]

end FoldGap
