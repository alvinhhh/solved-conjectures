import FoldBoundary

/-! Removing exactly the forced full periods gives two unrestricted quotient words. -/
namespace FoldGap

def small {d : Nat} (r : Word d) : Prop := ∀ j, r j < 2*d

def residues {d : Nat} (a : Word d) : Word d := fun j => a j % (2*d)

def periods {d : Nat} (a : Word d) : Word d := fun j => a j / (2*d)

theorem residues_small {d : Nat} (a : Word d) : small (residues a) := by
  intro j
  have hj := j.isLt
  exact Nat.mod_lt (a j) (show 0 < 2*d by omega)

theorem join_split {d : Nat} (a : Word d) : join (residues a) (periods a) = a := by
  funext j
  exact Nat.mod_add_div (a j) (2*d)

theorem residues_join {d : Nat} {r : Word d} (hr : small r) (u : Word d) :
    residues (join r u) = r := by
  funext j
  unfold residues join
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr j)]

theorem periods_join {d : Nat} {r : Word d} (hr : small r) (u : Word d) :
    periods (join r u) = u := by
  funext j
  have hp : 0 < 2*d := Nat.lt_of_le_of_lt (Nat.zero_le _) (hr j)
  unfold periods join
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hr j), Nat.zero_add]

/-- The quotient contributed by the opposite strip family is added first. -/
noncomputable def inflate {d : Nat} (r s u : Word d) : Word d :=
  join r (fun j => forced s r j + u j)

noncomputable def free {d : Nat} (a b : Word d) : Word d :=
  fun j => periods a j - forced (residues b) (residues a) j

theorem inflate_plane {d : Nat} (r s u v : Word d) :
    plane (inflate r s u) (inflate s r v) := by
  unfold inflate
  apply (plane_criterion _ _ _ _).mpr
  exact ⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩

theorem free_inflate {d : Nat} {r s : Word d} (hr : small r) (hs : small s)
    (u v : Word d) : free (inflate r s u) (inflate s r v) = u := by
  unfold free inflate
  rw [periods_join hr, residues_join hs, residues_join hr]
  funext j
  exact Nat.add_sub_cancel_left _ _

theorem inflate_free {d : Nat} {a b : Word d} (h : plane a b) :
    inflate (residues a) (residues b) (free a b) = a := by
  have hq := (plane_criterion (residues a) (residues b) (periods a) (periods b)).mp
    (by rw [join_split, join_split]; exact h)
  have he : (fun j => forced (residues b) (residues a) j + free a b j) = periods a := by
    funext j
    exact Nat.add_sub_of_le (hq.1 j)
  unfold inflate
  rw [he, join_split]

abbrev Parameters (d : Nat) :=
  ({r : Word d // small r} × {s : Word d // small s}) × (Word d × Word d)

abbrev Foldable (d : Nat) := {p : Word d × Word d // plane p.1 p.2}

noncomputable def build {d : Nat} (p : Parameters d) : Foldable d :=
  ⟨(inflate p.1.1.val p.1.2.val p.2.1, inflate p.1.2.val p.1.1.val p.2.2),
    inflate_plane _ _ _ _⟩

noncomputable def extract {d : Nat} (p : Foldable d) : Parameters d :=
  ((⟨residues p.val.1, residues_small _⟩, ⟨residues p.val.2, residues_small _⟩),
   (free p.val.1 p.val.2, free p.val.2 p.val.1))

theorem build_extract {d : Nat} (p : Foldable d) : build (extract p) = p := by
  have h := p.property
  have ht : plane p.val.2 p.val.1 := by
    rw [plane_transpose, and_comm, ← plane_transpose]
    exact h
  apply Subtype.ext
  exact Prod.ext (inflate_free h) (inflate_free ht)

theorem extract_build {d : Nat} (p : Parameters d) : extract (build p) = p := by
  rcases p with ⟨⟨⟨r,hr⟩, ⟨s,hs⟩⟩, u, v⟩
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Prod.ext ?_ ?_)
  · exact residues_join hr (fun j => forced s r j + u j)
  · exact residues_join hs (fun j => forced r s j + v j)
  · exact free_inflate hr hs u v
  · exact free_inflate hs hr v u

/-- The separate-strip test uses only the suffix residues. -/
def good {d : Nat} (r : Word d) : Prop :=
  ∀ i, i < d → strip r i % (2*d) = 0 ∨ d ≤ strip r i % (2*d)

def decreasing {d : Nat} (g : Word d) : Prop :=
  ∀ i, i < d → ∀ j, j+1 < d → visits d (j+1) (strip g i) ≤ visits d j (strip g i)

theorem decreasing_join {d : Nat} (r u : Word d) :
    decreasing (join r u) ↔ good r := by
  unfold decreasing good
  simp only [strip_criterion, strip_join, Nat.add_mul_mod_self_left]

theorem separate_criterion {d : Nat} (a b : Word d) :
    decreasing a ∧ decreasing b ↔ good (residues a) ∧ good (residues b) := by
  rw [← decreasing_join (residues a) (periods a),
      ← decreasing_join (residues b) (periods b), join_split, join_split]

end FoldGap
