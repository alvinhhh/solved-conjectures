import GlueConductor

/-! Uniform bounds on the extreme factorization lengths, obtained by factoring
one residual degree in [H, H+b) and padding with copies of an extreme atom. -/

namespace Gluing
variable {A : AddSubmonoid ℕ} {a b n l H t : ℕ}

theorem Extremes.at_length (e : Extremes A a b) (hl : l ∈ L A n) :
    a*l ≤ n ∧ n ≤ b*l := by
  obtain ⟨w, hw, rfl, rfl⟩ := hl
  induction w with
  | nil => simp
  | cons t w ih =>
    obtain ⟨ht, ht'⟩ := e.2.2 t (hw t (by simp))
    obtain ⟨hw₁, hw₂⟩ := ih (fun z hz => hw z (List.mem_cons_of_mem t hz))
    rw [List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_succ]
    omega

theorem Atom.repeat_length (ht : Atom A t) (q : ℕ) : q ∈ L A (t*q) := by
  induction q with
  | zero => simpa using L_nil A
  | succ q ih =>
    rw [Nat.mul_succ]
    exact L_add ih ht.one

private theorem residual (h : ∀ n ≥ H, n ∈ A) (ht : Atom A t) (htb : t ≤ b)
    (hn : H ≤ n) :
    ∃ l ∈ L A n, t*l ≤ n + b*(H+b) ∧ n ≤ t*l + (H+b) := by
  let r := (n-H) % t
  let q := (n-H) / t
  have hr : r < t := Nat.mod_lt _ ht.1
  have he : r + t*q = n-H := Nat.mod_add_div _ _
  obtain ⟨i, hi⟩ := L_nonempty_iff.mpr (h (H+r) (by omega))
  have hin := (L_info hi).2
  have hib : t*i ≤ b*(H+b) := Nat.mul_le_mul htb (by omega)
  have hl := L_add hi (ht.repeat_length q)
  rw [show H+r+t*q = n by omega] at hl
  refine ⟨i+q, hl, ?_⟩
  rw [Nat.mul_add]
  omega

theorem Extremes.lengths_aux (e : Extremes A a b) (h : ∀ n ≥ H, n ∈ A) :
    ∃ K ≥ H+b, (∀ n ≥ K, n ∈ A) ∧ ∀ n ≥ K,
      (∀ l ∈ L A n, a*l ≤ n ∧ n ≤ b*l) ∧
      (∃ l ∈ L A n, b*l ≤ n + K) ∧ (∃ l ∈ L A n, n ≤ a*l + K) := by
  refine ⟨H+b+b*(H+b), by omega, fun n hn => h n (by omega), ?_⟩
  intro n hn
  obtain ⟨i, hi, hlow, _⟩ := residual h e.2.1 (le_refl b) (by omega : H ≤ n)
  obtain ⟨j, hj, _, hhigh⟩ := residual h e.1 (e.2.2 a e.1).2 (by omega : H ≤ n)
  exact ⟨fun _ hl => e.at_length hl, ⟨i, hi, by omega⟩, ⟨j, hj, by omega⟩⟩

theorem Extremes.lengths (e : Extremes A a b) (h : Cof A) :
    ∃ K, ∀ n ≥ K, (∀ l ∈ L A n, a*l ≤ n ∧ n ≤ b*l) ∧
      (∃ l ∈ L A n, b*l ≤ n + K) ∧ (∃ l ∈ L A n, n ≤ a*l + K) := by
  obtain ⟨_, hs⟩ := h
  obtain ⟨K, _, _, hk⟩ := e.lengths_aux hs
  exact ⟨K, hk⟩

theorem Extremes.one_of_eq (e : Extremes A a b) (h : Cof A) (he : a = b) :
    a = 1 := by
  subst b
  obtain ⟨H, hH⟩ := h
  have hdiv : ∀ n ≥ H, a ∣ n := by
    intro n hn
    obtain ⟨i, hi⟩ := L_nonempty_iff.mpr (hH n hn)
    obtain ⟨hle, hge⟩ := e.at_length hi
    exact ⟨i, Nat.le_antisymm hge hle⟩
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (hdiv H le_rfl)).mp (hdiv (H+1) (by omega)))

theorem Extremes.top (e : Extremes A a b) (h : Cof A) (he : a = b) : A = ⊤ := by
  have ha := e.one_of_eq h he
  have h1 : 1 ∈ A := ha ▸ e.1.2.1
  ext n
  exact ⟨fun _ => trivial, fun _ => by simpa using mul_mem n h1⟩

#print axioms Gluing.Extremes.at_length
#print axioms Gluing.Extremes.lengths_aux
#print axioms Gluing.Extremes.lengths
#print axioms Gluing.Extremes.top

end Gluing
