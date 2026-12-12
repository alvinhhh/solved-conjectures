import StarTable
import StarNegative

namespace Reduction
open StarPlay
variable {N x y : ℕ}

private def data8 : ℕ → ℕ
  | 0 => 0x766554433221
  | 1 => 0x677645542332
  | 2 => 0x88776355443
  | _ => 0

private theorem valid8 : allRows 8 2 5 1 2 data8 = true := by decide +kernel

private theorem low (h : 8 ≤ N) (a : x ≤ 2) (b : y ≤ 5) (s : x+y ≤ 6) :
    W N x y = readVal data8 2 [x,y,1] := by
  have p : [1,x,y].Perm [x,y,1] := (List.perm_middle (a:=1) (l₁:=[x,y]) (l₂:=[])).symm
  unfold W
  rw [perm_v _ p,const_v h (by simp; omega)]
  exact table valid8 _ _ _ a b (by decide)

theorem W15 (h : 8 ≤ N) : W N 1 5 = 6 := by
  rw [low h (by decide) (by decide) (by decide)]
  decide +kernel

theorem W22 (h : 8 ≤ N) : W N 2 2 = 3 := by
  rw [low h (by decide) (by decide) (by decide)]
  decide +kernel

theorem W2_small (h : 8 ≤ N) (hy : y < N) : W N 2 y ≠ 6 := by
  by_cases b : y ≤ 4
  · rw [low h (by decide) (by omega) (by omega)]
    exact (by decide +kernel : ∀ k < 5, readVal data8 2 [2,k,1] ≠ 6) y (by omega)
  by_cases t : y = 5
  · subst y
    exact move_ne (left_W (t:=1) (by omega) (by omega) (W15 h))
  exact move_ne (center_W (by omega) (by omega) (by omega))

theorem W2_big (h : 8 ≤ N) : 6 < W N 2 N := by
  by_contra! hle
  have o : ∀ i ≤ 6, Opt N 2 N i := by
    intro i hi
    by_cases b : i < 3
    · exact right_W (t:=N-3+i) (by omega) (by omega)
        (diagonal (by omega) (by omega) (by omega))
    by_cases q : i = 3
    · subst i
      exact right_W (t:=2) (by omega) (by omega) (W22 h)
    exact center_W (by omega) (by omega) (by omega)
  exact (mex_v _ _).1 (o _ hle)

theorem other (h : 8 ≤ N) (b : x ≤ N) : W N x N ≠ 6 := by
  by_cases e : x = N
  · subst x
    rw [square h]
    decide
  by_cases c : x ≤ 4
  · exact move_ne (center_W (by omega) (by omega) (by omega))
  by_cases t : x = 5
  · subst x
    exact move_ne (right_W (t:=1) (by omega) (by omega)
      ((symm_W _ _ _).trans (W15 h)))
  exact move_ne (right_W (t:=N+5-x) (by omega) (by omega)
    (diagonal (by omega) (by omega) (by omega)))

theorem large (h : 8 ≤ N) : ¬ Pure N := by
  intro p
  have rep : ∀ x y, y ≤ N → W N x y = W N (x%(N+1)) y := by
    intro x y hy
    have q := p [1,x,y]
    simpa [red,Nat.mod_eq_of_lt (by omega : 1 < N+1),
      Nat.mod_eq_of_lt (by omega : y < N+1)] using q
  have step : ∀ y ≤ N, W N (N+3) y = W N 2 y := by
    intro y hy
    rw [rep _ _ hy,show N+3 = 2+(N+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have lt := W2_big h
  rw [← step N le_rfl] at lt
  have o := (mex_v N [1,N+3,N]).2 6 lt
  rcases cases_W o with q|⟨t,l,g,q⟩|⟨t,l,g,q⟩|⟨r,b,g,q⟩
  · rw [show N+3+N+1 = 2+(N+1)+(N+1) by omega,Nat.add_mod_right,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at q
    contradiction
  · rw [rep _ _ le_rfl] at q
    exact other h (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) q
  · rw [step t (by omega)] at q
    exact W2_small h l q
  · omega
end Reduction
