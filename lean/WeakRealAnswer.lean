import WeakRealFiber

/-! The near-pure corner forbids every eventual period. -/
namespace WeakReal
noncomputable section

variable {p C : ℝ} {a b : ℕ}

theorem no_uniform_bound (hp : 1 < p) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    (lt : C < b) : ¬∀ k, Connected p a b (level a b k) C := by
  intro h
  have grow (k : ℕ) : len p (b*k) 1 ≤ len p 0 1 + k*C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := corner hp ha hab hc (h (k+1))
      rw [Nat.cast_succ]
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (len p 0 1 / (b-C))
  have he := (div_lt_iff₀ (sub_pos.mpr lt)).mp hk
  have lo := left_le hp (b*k) 1
  rw [Nat.cast_mul] at lo
  linarith [grow k]

private theorem carry {N T : ℕ} {H : ℕ → Prop} (a b : ℕ)
    (ha : 2 ≤ a) (hab : a < b) (ht : 0 < T)
    (start : ∀ k ≤ N+T, H (level a b k))
    (step : ∀ k, N ≤ level a b k → H (level a b k) → H (level a b k + a*b*T)) :
    ∀ k, H (level a b k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k ≤ N+T
    · exact start _ small
    have large : N ≤ level a b (k-T) := by
      have := Nat.le_mul_of_pos_left (k-T) (show 0 < b by omega)
      have := Nat.le_mul_of_pos_left (b*(k-T)) (show 0 < a by omega)
      unfold level;omega
    have eq : level a b (k-T)+a*b*T = level a b k := by
      unfold level
      nlinarith only [congrArg ((a*b) * ·) (show k-T+T = k by omega)]
    rw [← eq]
    exact step _ large (ih _ (by omega))

/-- Quantitative obstruction phrased entirely in terms of the finite graphs.
For every start and proposed period some cut threshold ceases to agree. -/
theorem obstruction (hp : 1 < p) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    (N T : ℕ) (ht : 0 < T) :
    ∃ x : ℕ, ∃ C : ℝ, N ≤ x ∧ 0 ≤ C ∧ C < b ∧
      Connected p a b x C ∧ ¬Connected p a b (x+T) C := by
  obtain ⟨C,nn,lt,start⟩ := bounded hp ha hab hc (N+T)
  by_contra! no
  apply no_uniform_bound hp ha hab hc lt
  apply carry (H := fun x => Connected p a b x C) a b ha hab ht start
  intro k ge conn
  have many (r : ℕ) : Connected p a b (level a b k + r*T) C := by
    induction r with
    | zero => simpa using conn
    | succ r ih =>
      rw [Nat.succ_mul,← add_assoc]
      exact no _ C (by omega) nn lt ih
  exact many (a*b)

/-- Every positive shift gives strict increases arbitrarily far out. -/
theorem increase (hp : 1 < p) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b)
    (f : ℕ → ℝ) (hf : ∀ x, Degree p a b x (f x)) (N T : ℕ) (ht : 0 < T) :
    ∃ x, N ≤ x ∧ f x < f (x+T) := by
  obtain ⟨x,C,ge,nn,_,yes,no⟩ := obstruction hp ha hab hc N T ht
  refine ⟨x,ge,lt_of_le_of_lt ((hf x).2.2 C nn yes) ?_⟩
  by_contra! h
  apply no
  intro A step
  exact (hf (x+T)).2.1 A (fun i j u v e g t => step i j u v e g (le_trans t h))

end
end WeakReal
