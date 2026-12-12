import StarGame
namespace Reduction
open StarPlay

variable {N x y i : ℕ}
noncomputable abbrev W (N x y : ℕ) := v N [1,x,y]
abbrev Opt (N x y : ℕ) := options N [1,x,y]

theorem symm_W (N x y : ℕ) : W N x y = W N y x :=
  perm_v N (.cons _ (.swap ..))

theorem move_ne (h : Opt N x y i) : W N x y ≠ i := by
  rintro rfl
  exact (mex_v _ _).1 h

theorem center_W (b : i ≤ max 1 (max x y)) (le : x+y+2 ≤ i+N) (hi : i ≤ N) :
    Opt N x y i := by
  exact .inr ⟨i,by simpa [top] using b,by simp; omega,Nat.mod_eq_of_lt (by omega)⟩

theorem right_W {t} (lt : t < y) (le : y ≤ t+N) (e : W N x t = i) :
    Opt N x y i :=
  .inl ⟨_,.tail _ (.tail _ (.head lt le)),e⟩

theorem left_W {t} (lt : t < x) (le : x ≤ t+N) (e : W N t y = i) :
    Opt N x y i :=
  .inl ⟨_,.tail _ (.head lt le),e⟩

theorem unit_W (h : 1 ≤ N) : Opt N x y ((x+y+1)%(N+1)) :=
  .inl ⟨_,.head (y:=0) (by decide) (by omega),(zero_v _ _).trans (path_v _ _ _)⟩

theorem cases_W (o : Opt N x y i) :
    (x+y+1)%(N+1) = i ∨
    (∃ t, t < x ∧ x ≤ t+N ∧ W N t y = i) ∨
    (∃ t, t < y ∧ y ≤ t+N ∧ W N x t = i) ∨
    (∃ r, r ≤ max 1 (max x y) ∧ x+y+2 ≤ r+N ∧ r%(N+1) = i) := by
  rcases o with ⟨B,c,rfl⟩|⟨r,b,g,rfl⟩
  · rcases cuts_cons.mp c with ⟨t,h,_,rfl⟩|⟨C,c1,rfl⟩
    · left
      rw [show t = 0 by omega,zero_v,path_v]
    rcases cuts_cons.mp c1 with ⟨t,h,g,rfl⟩|⟨D,c2,rfl⟩
    · exact .inr (.inl ⟨_,h,g,rfl⟩)
    rcases cuts_cons.mp c2 with ⟨t,h,g,rfl⟩|⟨E,c3,rfl⟩
    · exact .inr (.inr (.inl ⟨_,h,g,rfl⟩))
    cases c3
  · simp [top] at b
    simp at g
    exact .inr (.inr (.inr ⟨r,by omega,by omega,rfl⟩))

/-- When both non-unit lengths are below N, the upper diagonal has the
ordinary path color. After shortening one arm the other can retain i vertices. -/
theorem diagonal (hx : x < N) (hy : y < N) (e : x+y+2 = N+1+i) :
    W N x y = i := by
  induction i using Nat.strongRecOn generalizing x y with
  | ind i ih =>
    have mod : (x+y+2)%(N+1) = i := by
      rw [e,Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    apply (mex_v N [1,x,y]).unique
    constructor
    · intro h
      rcases cases_W h with q|⟨t,l,_,q⟩|⟨t,l,_,q⟩|⟨r,b,g,q⟩
      · exact distinct (N:=N) (by omega : x+y+1 < x+y+2) (by omega) (q.trans mod.symm)
      · exact move_ne (x:=t) (y:=y) (N:=N) (i:=i)
          (center_W (by omega) (by omega) (by omega)) q
      · exact move_ne (x:=x) (y:=t) (N:=N) (i:=i)
          (center_W (by omega) (by omega) (by omega)) q
      · exact distinct (N:=N) (by omega : r < x+y+2) g (q.trans mod.symm)
    · intro j hj
      exact left_W (t:=x-(i-j)) (by omega) (by omega)
        (ih j hj (by omega) (by omega) (by omega))

theorem square (h : 8 ≤ N) : W N N N = 0 := by
  apply (mex_v N [1,N,N]).unique
  constructor
  · intro o
    have nz : ∀ t < N, W N t N ≠ 0 := by
      intro t ht
      exact move_ne (right_W (t:=N-1-t) (by omega) (by omega)
        (diagonal ht (by omega) (by omega)))
    rcases cases_W o with q|⟨t,l,_,q⟩|⟨t,l,_,q⟩|⟨r,b,g,_⟩
    · rw [show N+N+1 = N+(N+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at q
      omega
    · exact nz _ l q
    · exact nz _ l ((symm_W _ _ _).trans q)
    · omega
  · intro i hi
    omega

theorem const_v {A : List ℕ} (h : 8 ≤ N) (b : A.sum < 8) : v N A = v 8 A := by
  induction he : A.sum using Nat.strongRecOn generalizing A with
  | ind n ih =>
    have cuts : ∀ B, Cuts N A B ↔ Cuts 8 A B := by
      intro B
      rw [cut_iff,cut_iff]
      apply exists_congr
      intro a
      have t := le_trans (width_top A a) (top_sum A)
      apply exists_congr
      intro d
      apply and_congr_right
      intro hd
      exact and_congr Iff.rfl (and_congr (by omega) Iff.rfl)
    have e : options N A = options 8 A := by
      funext i
      apply propext
      unfold options
      apply or_congr
      · apply exists_congr
        intro B
        rw [cuts]
        apply and_congr_right
        intro c
        have := c.lt
        rw [ih B.sum (by omega) (by omega) rfl]
      · unfold Center
        apply exists_congr
        intro r
        apply and_congr_right
        intro hr
        have := top_sum A
        rw [Nat.mod_eq_of_lt (by omega : r < N+1),Nat.mod_eq_of_lt (by omega : r < 8+1)]
        exact and_congr (by omega) Iff.rfl
    apply (mex_v N A).unique
    rw [e]
    exact mex_v 8 A

end Reduction
