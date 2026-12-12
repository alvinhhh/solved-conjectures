import StarGame
namespace Reduction
open StarPlay

def Test (N : ℕ) :=
  ∀ x y (L : List ℕ), x ≤ 2*N+1 → y ≤ 2*N+1 → L.sum < N →
    v N (x::y::L) = v N (red N (x::y::L))

variable {A B : List ℕ} {N x : ℕ}

theorem red_cons (N x : ℕ) (A : List ℕ) : red N (x::A) = x%(N+1)::red N A := rfl

theorem red_fixed (h : top A ≤ N) : red N A = A := by
  induction A with
  | nil => rfl
  | cons x L ih =>
    rw [top] at h
    rw [red_cons,Nat.mod_eq_of_lt (by omega),ih (by omega)]

theorem has_top (A : List ℕ) (h : A ≠ []) : top A ∈ A := by
  induction A with
  | nil => contradiction
  | cons a L ih =>
    simp only [top,List.mem_cons]
    by_cases c : top L ≤ a
    · exact .inl (max_eq_left c)
    · rw [max_eq_right (by omega : a ≤ top L)]
      exact .inr (ih (by rintro rfl; simp [top] at c))

theorem center_shift (h : N < x ∨ N ≤ (x::A).sum - top (x::A)) (i : ℕ) :
    Center N ((x+(N+1))::A) i ↔ Center N (x::A) i := by
  simp only [Center,top,List.sum_cons] at *
  have := top_sum A
  constructor
  · rintro ⟨r,b,c,rfl⟩
    have d : N+1 ≤ r := by omega
    exact ⟨r-(N+1),by omega,by omega,(Nat.mod_eq_sub_mod d).symm⟩
  · rintro ⟨r,b,c,rfl⟩
    exact ⟨r+(N+1),by omega,by omega,Nat.add_mod_right _ _⟩

theorem automatic (h : N < x ∨ N ≤ (x::A).sum - top (x::A))
    (ih : ∀ B : List ℕ, B.sum < ((x+(N+1))::A).sum → v N B = v N (red N B)) :
    v N ((x+(N+1))::A) = v N (x::A) := by
  have shift : ∀ y (L : List ℕ), y+L.sum < x+A.sum →
      v N ((y+(N+1))::L) = v N (y::L) := by
    intro y L lt
    rw [ih ((y+(N+1))::L) (by simp; omega),ih (y::L) (by simp; omega),
      red_cons,red_cons,Nat.add_mod_right]
  apply (mex_v _ _).unique
  constructor
  · rintro (⟨B,c,e⟩|q)
    · rcases cuts_cons.mp c with ⟨y,lt,le,rfl⟩|⟨C,t,rfl⟩
      · exact (mex_v N (y::A)).1 (.inl ⟨_,.head (y:=x) (by omega) (by omega),e.symm⟩)
      · rw [shift x C (by have := t.lt; omega)] at e
        exact (mex_v N (x::A)).1 (.inl ⟨_,.tail _ t,e⟩)
    · exact (mex_v N (x::A)).1 (.inr ((center_shift h _).mp q))
  · intro i hi
    rcases (mex_v N (x::A)).2 i hi with ⟨B,c,rfl⟩|q
    · rcases cuts_cons.mp c with ⟨y,lt,le,rfl⟩|⟨C,t,rfl⟩
      · exact .inl ⟨_,.head (y:=y+(N+1)) (by omega) (by omega),shift _ _ (by omega)⟩
      · exact .inl ⟨_,.tail _ t,shift _ _ (by have := t.lt; omega)⟩
    · exact .inr ((center_shift h _).mpr q)

theorem transfer (p : A.Perm B) (e : v N B = v N (red N B)) :
    v N A = v N (red N A) :=
  (perm_v N p).trans (e.trans (perm_v N (p.map _)).symm)

theorem reduction_of_test (check : Test N) : Pure N := by
  intro A
  induction he : A.sum using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases h : top A ≤ N
    · rw [red_fixed h]
    have t := has_top A (by rintro rfl; simp [top] at h)
    obtain ⟨x,hx⟩ : ∃ x, top A = x+(N+1) := ⟨top A-(N+1),by omega⟩
    let L := A.erase (top A)
    have p : A.Perm ((x+(N+1))::L) := by rw [← hx]; exact List.perm_cons_erase t
    have bound : top L ≤ x+(N+1) := by
      have e := perm_top p
      rw [top] at e
      omega
    have size := (perm_sum p.symm).trans he
    apply transfer p
    by_cases auto : N < x ∨ N ≤ (x::L).sum - top (x::L)
    · rw [automatic auto (fun B lt => ih B.sum (by omega) B rfl),
          ih (x::L).sum (by simp at size ⊢; omega) (x::L) rfl,
          red_cons,red_cons,Nat.add_mod_right]
    · simp only [List.sum_cons,top] at auto
      by_cases z : L = []
      · rw [z]
        have q := check (x+(N+1)) 0 [] (by omega) (by omega) (by simp at auto ⊢; omega)
        rw [red_cons,red_cons,Nat.zero_mod,perm_v N (List.Perm.swap 0 _ []),zero_v,
          perm_v N (List.Perm.swap 0 _ (red N [])),zero_v] at q
        exact q
      · have s := List.perm_cons_erase (has_top L z)
        have e := perm_sum s
        rw [List.sum_cons] at e
        apply transfer (s.cons _)
        exact check _ _ _ (by omega) (by omega) (by omega)

theorem test_iff (N : ℕ) : Test N ↔ Pure N :=
  ⟨reduction_of_test,fun h _ _ _ _ _ _ => h _⟩
end Reduction
