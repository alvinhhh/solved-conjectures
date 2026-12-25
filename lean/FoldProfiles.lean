import FoldWeight

/-! From padded, decreasing vectors of strip lengths to the fixed-size result. -/
namespace FoldGap

/-- The division formula counts letters of the repeated folded word. -/
theorem visits_count {d i : Nat} (hi : i < d) (n : Nat) :
    visits d i n = total n (fun t => if letter d t = i then 1 else 0) := by
  induction n with
  | zero => exact visits_zero hi
  | succ n ih => rw [visits_step hi, ih, total]

def profile (d : Nat) (a : Nat → Nat) : Prop :=
  (∀ i, i < d → a (i+1) ≤ a i) ∧ (∀ i, d ≤ i → a i = 0)

def gaps (d : Nat) (a : Nat → Nat) : Word d := fun j => a j.val - a (j.val+1)

theorem strip_profile {d : Nat} (g : Word d) : profile d (strip g) :=
  ⟨fun _ h => strip_mono g h, fun _ h => strip_end g h⟩

theorem gaps_strip {d : Nat} (g : Word d) : gaps d (strip g) = g := by
  funext j
  unfold gaps
  rw [strip_next g j.isLt, Nat.add_sub_cancel]

theorem strip_gaps_at {d : Nat} {a : Nat → Nat} (ha : profile d a) (i : Nat) :
    strip (gaps d a) i = a i := by
  by_cases h : i < d
  · rw [strip_next _ h, strip_gaps_at ha (i+1)]
    exact Nat.sub_add_cancel (ha.1 i h)
  · have he := Nat.le_of_not_lt h
    rw [strip_end _ he, ha.2 i he]
termination_by d-i

theorem strip_gaps {d : Nat} {a : Nat → Nat} (ha : profile d a) :
    strip (gaps d a) = a :=
  funext (strip_gaps_at ha)

def folded (d : Nat) (a b : Nat → Nat) (i j : Nat) : Nat :=
  1 + visits d j (a i) + visits d i (b j)

def monotoneFold (d : Nat) (a b : Nat → Nat) : Prop :=
  (∀ j : Fin d, j.val+1 < d → ∀ i, i < d →
    folded d a b i (j.val+1) ≤ folded d a b i j.val) ∧
  (∀ j : Fin d, j.val+1 < d → ∀ i, i < d →
    folded d a b (j.val+1) i ≤ folded d a b j.val i)

theorem profile_plane {d : Nat} {a b : Nat → Nat} (ha : profile d a) (hb : profile d b) :
    plane (gaps d a) (gaps d b) ↔ monotoneFold d a b := by
  change monotoneFold d (strip (gaps d a)) (strip (gaps d b)) ↔ _
  rw [strip_gaps ha, strip_gaps hb]

def realizes {d : Nat} (p : Parameters d) (a b : Nat → Nat) : Prop :=
  strip (build p).val.1 = a ∧ strip (build p).val.2 = b

theorem realizes_iff {d : Nat} {a b : Nat → Nat} (ha : profile d a) (hb : profile d b)
    (p : Parameters d) :
    realizes p a b ↔ (build p).val = (gaps d a, gaps d b) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    rw [gaps_strip, gaps_strip]
  · intro h
    unfold realizes
    rw [h]
    exact ⟨strip_gaps ha, strip_gaps hb⟩

/-- Fixed Durfee size and cell count, expressed in the original strip lengths.
Each admissible pair has one encoding, even when two pairs have the same fold. -/
theorem profile_fixed_size {d : Nat} {a b : Nat → Nat} (ha : profile d a) (hb : profile d b)
    (n : Nat) :
    monotoneFold d a b ∧ d*d + total d a + total d b = n ↔
      ∃ p : Parameters d, realizes p a b ∧ parameterSize p = n ∧
        ∀ q : Parameters d, realizes q a b → q = p := by
  have h := fixed_size (gaps d a) (gaps d b) n
  rw [profile_plane ha hb, cells, strip_gaps ha, strip_gaps hb] at h
  simp only [realizes_iff ha hb]
  exact h

end FoldGap
