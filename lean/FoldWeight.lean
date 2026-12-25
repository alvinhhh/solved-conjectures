import FoldGap

/-! The cell count of each parameter tuple, before summing geometric series. -/
namespace FoldGap

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

/-- Gap i occurs in exactly i+1 strip lengths. -/
def gapCells {d : Nat} (g : Word d) (i : Nat) : Nat :=
  if h : i < d then (i+1) * g ⟨i,h⟩ else 0

def weight {d : Nat} (g : Word d) : Nat := total d (gapCells g)

theorem prefix_cells {d : Nat} (g : Word d) (n : Nat) (hn : n ≤ d) :
    total n (strip g) = total n (gapCells g) + n * strip g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hi : n < d := hn
    rw [total, total, ih (by omega), strip_next g hi]
    unfold gapCells
    rw [dite_eq_left hi, Nat.mul_add, Nat.succ_mul, Nat.succ_mul]
    omega

theorem strip_cells {d : Nat} (g : Word d) : total d (strip g) = weight g := by
  rw [prefix_cells g d (Nat.le_refl _), strip_end g (Nat.le_refl _),
      Nat.mul_zero, Nat.add_zero]
  rfl

theorem weight_affine {d : Nat} (r u : Word d) (m : Nat) :
    weight (fun j => r j + m*u j) = weight r + m*weight u := by
  suffices h : ∀ n, n ≤ d → total n (gapCells (fun j => r j + m*u j)) =
      total n (gapCells r) + m*total n (gapCells u) from h d (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hi : n < d := hn
    have hc : gapCells (fun j => r j + m*u j) n = gapCells r n + m*gapCells u n := by
      unfold gapCells
      rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi, Nat.mul_add,
          Nat.mul_left_comm (n+1) m]
    rw [total, total, total, ih (by omega), hc, Nat.mul_add m]
    omega

theorem weight_add {d : Nat} (r u : Word d) :
    weight (fun j => r j + u j) = weight r + weight u := by
  simpa using weight_affine r u 1

theorem weight_join {d : Nat} (r u : Word d) :
    weight (join r u) = weight r + 2*d*weight u :=
  weight_affine r u (2*d)

theorem weight_inflate {d : Nat} (r s u : Word d) :
    weight (inflate r s u) = weight r + 2*d*(weight (forced s r) + weight u) := by
  rw [inflate, weight_join, weight_add]

/-- Durfee square plus both families of strips. -/
def cells {d : Nat} (a b : Word d) : Nat :=
  d*d + total d (strip a) + total d (strip b)

theorem cells_join {d : Nat} (r s u v : Word d) :
    cells (join r u) (join s v) =
      d*d + weight r + weight s + 2*d*(weight u + weight v) := by
  rw [cells, strip_cells, strip_cells, weight_join, weight_join, Nat.mul_add]
  omega

noncomputable def cost {d : Nat} (r s u v : Word d) : Nat :=
  d*d + weight r + weight s + 2*d*(weight (forced r s) + weight (forced s r)) +
    2*d*(weight u + weight v)

theorem cells_inflate {d : Nat} (r s u v : Word d) :
    cells (inflate r s u) (inflate s r v) = cost r s u v := by
  rw [cells, strip_cells, strip_cells, weight_inflate, weight_inflate, cost]
  simp only [Nat.mul_add]
  omega

noncomputable def parameterSize {d : Nat} (p : Parameters d) : Nat :=
  cost p.1.1.val p.1.2.val p.2.1 p.2.2

theorem build_size {d : Nat} (p : Parameters d) :
    cells (build p).val.1 (build p).val.2 = parameterSize p :=
  cells_inflate _ _ _ _

/-- At each size, foldable gap pairs correspond to unique parameter tuples. -/
theorem fixed_size {d : Nat} (a b : Word d) (n : Nat) :
    plane a b ∧ cells a b = n ↔
      ∃ p : Parameters d, (build p).val = (a,b) ∧ parameterSize p = n ∧
        ∀ q : Parameters d, (build q).val = (a,b) → q = p := by
  constructor
  · rintro ⟨h, hn⟩
    let x : Foldable d := ⟨(a,b), h⟩
    refine ⟨extract x, congrArg Subtype.val (build_extract x), ?_, ?_⟩
    · rw [← build_size, build_extract]
      exact hn
    · intro q hq
      have he : build q = x := Subtype.ext hq
      rw [← he, extract_build]
  · rintro ⟨p, hp, hn, _⟩
    have h := (build p).property
    have hs := build_size p
    rw [hp] at h hs
    exact ⟨h, hs.trans hn⟩

end FoldGap
