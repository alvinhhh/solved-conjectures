import VoteTrade
import VoteWeight

namespace RigidVote

variable {r : ℕ}

/-- The low and high tests are the two sides of one weighted vote. -/
def contest (w : Grid r → ℤ) (T : ℤ) (i : Fin r) : Game r where
  alone s := T < mass w s ∨ s = row i
  plus s := T ≤ mass w s

def Rigid (w : Grid r → ℤ) (T : ℤ) : Prop :=
  ∀ s, mass w s = T ↔ (∃ a, s = row a) ∨ ∃ b, s = col b

variable {w : Grid r → ℤ} {T : ℤ} {i : Fin r}

theorem row_ne {k : Fin r} (ne : k ≠ i) : row k ≠ row i := by
  intro e
  have h : (k,i) ∈ row i := by rw [← e]; simp [row]
  exact ne (by simpa [row] using h)

theorem col_ne (hr : 3 ≤ r) (j : Fin r) : col j ≠ row i := by
  let k : Fin r := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
  have ne : k ≠ i := by
    intro he
    have := congrArg Fin.val he
    dsimp [k] at this
    split at this <;> omega
  intro e
  have h : (k,j) ∈ row i := by rw [← e]; simp [col]
  exact ne (by simpa [row] using h)

theorem column_swing (hr : 3 ≤ r) (h : Rigid w T) (j : Fin r) :
    Swing (contest w T i) (col j) := by
  have eq := (h _).mpr (Or.inr ⟨j,rfl⟩)
  exact ⟨fun h' => h'.elim (not_lt.mpr eq.le) (col_ne hr j), eq.ge⟩

theorem rows_and_columns (hr : 3 ≤ r) (h : Rigid w T) (i : Fin r) :
    Certificate (contest w T i) r := by
  refine ⟨row,col,fun p => (row_count p).trans (column_count p).symm,
    fun a => ((h _).mpr (Or.inl ⟨a,rfl⟩)).ge, fun b => (column_swing (i := i) hr h b).1, ?_⟩
  exact fun allSwing => (allSwing.1 i).1 (Or.inr rfl)

/-- The trade cannot leave the magic level. Once on that level, the only
non-swing line is the special row, so all columns must occur. -/
theorem shortest {n : ℕ} (h : Rigid w T)
    (c : Certificate (contest w T i) n) : r ≤ n := by
  obtain ⟨A,B,hat,hx,hy,diff⟩ := c
  have y (b : Fin n) : mass w (B b) ≤ T :=
    le_of_not_gt (fun gt => hy b (Or.inl gt))
  have ny (b : Fin n) : B b ≠ row i := fun e => hy b (Or.inr e)
  obtain ⟨ea,eb⟩ := same_weight (fun a => mass w (A a)) (fun b => mass w (B b))
    T (balanced w hat) hx y
  refine columns_needed hat ?_ (fun b => (h _).mp (eb b)) ny
  by_contra! none
  apply diff
  exact ⟨fun a => ⟨fun win => win.elim (not_lt.mpr (ea a).le) (none a), hx a⟩,
    fun b => ⟨hy b, (eb b).ge⟩⟩

end RigidVote

#print axioms RigidVote.contest
#print axioms RigidVote.Rigid
#print axioms RigidVote.row_ne
#print axioms RigidVote.col_ne
#print axioms RigidVote.column_swing
#print axioms RigidVote.rows_and_columns
#print axioms RigidVote.shortest
