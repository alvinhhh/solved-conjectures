import StarStructural
namespace Reduction

def RowPeriod (N : ℕ) (A : List ℕ) (p : ℕ) :=
  0 < p ∧ ∀ x, v N ((x+p)::A) = v N (x::A)

theorem repeat_row {N A p} (q : RowPeriod N A p) (x k : ℕ) :
    v N ((x+p*k)::A) = v N (x::A) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,q.2,ih]

/-- A row with a pure period cannot strictly decrease at a fixed lag
everywhere beyond a threshold. Apply the inequality around one whole cycle. -/
theorem force_period {N A p} (q : RowPeriod N A p)
    (h : ∀ x > N, v N ((x+(N+1))::A) ≤ v N (x::A)) : RowPeriod N A (N+1) := by
  have step : ∀ x, v N ((x+(N+1))::A) ≤ v N (x::A) := by
    intro x
    have m := Nat.mul_le_mul_right (N+1) q.1
    rw [Nat.one_mul] at m
    rw [← repeat_row q (x+(N+1)) (N+1),← repeat_row q x (N+1),
      show x+(N+1)+p*(N+1) = x+p*(N+1)+(N+1) by omega]
    exact h _ (by omega)
  have go (x k : ℕ) : v N ((x+(N+1)*k)::A) ≤ v N (x::A) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact le_trans (step _) ih
  refine ⟨by omega,fun x => le_antisymm (step _) ?_⟩
  have m := go (x+(N+1)) (p-1)
  have e : x+(N+1)+(N+1)*(p-1) = x+p*(N+1) := by
    rw [Nat.mul_comm p, Nat.mul_sub,Nat.mul_one]
    have t := Nat.mul_le_mul_left (N+1) q.1
    rw [Nat.mul_one] at t
    omega
  rw [e,repeat_row q] at m
  exact m

theorem all_rows {N : ℕ} (rep : ∀ A, ∃ p, RowPeriod N A p) (A : List ℕ) :
    RowPeriod N A (N+1) := by
  induction he : A.sum using Nat.strongRecOn generalizing A with
  | ind n ih =>
    obtain ⟨p,q⟩ := rep A
    apply force_period q
    intro x hx
    by_contra! t
    rcases (mex_v _ _).2 _ t with ⟨B,c,e⟩|s
    · rcases cuts_cons.mp c with ⟨y,lt,le,rfl⟩|⟨C,c1,rfl⟩
      · exact (mex_v N (y::A)).1 (.inl ⟨_,.head (y:=x) (by omega) (by omega),e.symm⟩)
      · rw [(ih C.sum (he ▸ c1.lt) C rfl).2] at e
        exact (mex_v N (x::A)).1 (.inl ⟨_,.tail _ c1,e⟩)
    · exact (mex_v N (x::A)).1 (.inr ((center_shift (.inl hx) _).mp s))

theorem pure_rows (N : ℕ) : Pure N ↔ ∀ A, ∃ p, RowPeriod N A p := by
  constructor
  · intro h A
    refine ⟨N+1,by omega,fun x => ?_⟩
    rw [h ((x+(N+1))::A),h (x::A),red_cons,red_cons,Nat.add_mod_right]
  · intro rep A
    induction he : A.sum using Nat.strongRecOn generalizing A with
    | ind n ih =>
      by_cases h : top A ≤ N
      · rw [red_fixed h]
      have t := has_top A (by rintro rfl; simp [top] at h)
      obtain ⟨x,hx⟩ : ∃ x, top A = x+(N+1) := ⟨top A-(N+1),by omega⟩
      let L := A.erase (top A)
      have p : A.Perm ((x+(N+1))::L) := by rw [← hx]; exact List.perm_cons_erase t
      have size := (perm_sum p.symm).trans he
      apply transfer p
      rw [(all_rows rep L).2,
          ih (x::L).sum (by simp at size ⊢; omega) (x::L) rfl,
          red_cons,red_cons,Nat.add_mod_right]
end Reduction
