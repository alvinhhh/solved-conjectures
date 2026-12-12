import LastBasic

/-! Support lengths under adjoining a generator and addition of coefficients. -/
namespace LastGap

theorem has_nil (x k : Nat) : Has [] x k ↔ x = 0 ∧ k = 0 := by
  constructor
  · rintro ⟨z, hz, hx, hk⟩
    cases z with
    | nil => exact ⟨hx.symm, hk.symm⟩
    | cons _ _ => simp at hz
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl, rfl⟩

private theorem value_cons (a t : Nat) (w z : List Nat) :
    value (a::w) (t::z) = a*t + value w z := by
  simp [value]

private theorem support_zero (z : List Nat) : support (0::z) = support z := by
  simp [support]

private theorem support_succ (t : Nat) (z : List Nat) :
    support ((t+1)::z) = support z + 1 := by
  simp [support]

theorem has_cons (a : Nat) (w : List Nat) (x k : Nat) :
    Has (a::w) x k ↔ Has w x k ∨
      ∃ y t j : Nat, Has w y j ∧ a * (t+1) + y = x ∧ k = j+1 := by
  constructor
  · rintro ⟨z, hz, hx, hk⟩
    cases z with
    | nil => simp at hz
    | cons t z =>
      have hlen : z.length = w.length := Nat.succ.inj hz
      rw [value_cons] at hx
      cases t with
      | zero =>
        rw [Nat.mul_zero, Nat.zero_add] at hx
        rw [support_zero] at hk
        exact Or.inl ⟨z, hlen, hx, hk⟩
      | succ t =>
        rw [support_succ] at hk
        exact Or.inr ⟨value w z, t, support z, ⟨z, hlen, rfl, rfl⟩, hx, hk.symm⟩
  · rintro (⟨z, hz, hx, hk⟩ | ⟨y, t, j, ⟨z, hz, hy, hj⟩, hx, hk⟩)
    · refine ⟨0::z, by simp [hz], ?_, (support_zero z).trans hk⟩
      rw [value_cons, Nat.mul_zero, Nat.zero_add, hx]
    · refine ⟨(t+1)::z, by simp [hz], ?_, ?_⟩
      · rw [value_cons, hy, hx]
      · rw [support_succ, hj, hk]

theorem has_bound {w : List Nat} {x k : Nat} (h : Has w x k) :
    k ≤ w.length ∧ (k = 0 → x = 0) := by
  induction w generalizing x k with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (has_nil x k).mp h
    exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | cons a w ih =>
    rw [List.length_cons]
    rcases (has_cons a w x k).mp h with h | ⟨y, t, j, hy, _, rfl⟩
    · exact ⟨Nat.le.step (ih h).1, (ih h).2⟩
    · exact ⟨Nat.succ_le_succ (ih hy).1, fun he => False.elim (Nat.succ_ne_zero j he)⟩

private theorem has_zero (w : List Nat) : Has w 0 0 := by
  induction w with
  | nil => exact (has_nil 0 0).mpr ⟨rfl, rfl⟩
  | cons a w ih => exact (has_cons a w 0 0).mpr (Or.inl ih)

private theorem add_coefficients {w u v : List Nat} (hu : u.length = w.length)
    (hv : v.length = w.length) :
    ∃ z : List Nat, z.length = w.length ∧ value w z = value w u + value w v := by
  induction w generalizing u v with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a w ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      cases v with
      | nil => simp at hv
      | cons c v =>
        obtain ⟨z, hz, he⟩ := ih (u := u) (v := v) (Nat.succ.inj hu) (Nat.succ.inj hv)
        refine ⟨(b+c)::z, by simp [hz], ?_⟩
        rw [value_cons, value_cons, value_cons, Nat.mul_add, he]
        omega

theorem numerical {N : Nat} {w : List Nat} (he : ∀ x ≥ N, ∃ k, Has w x k) : Numerical w := by
  refine ⟨⟨0, has_zero w⟩, ?_, ⟨N, he⟩⟩
  rintro x y ⟨_, u, hu, hx, _⟩ ⟨_, v, hv, hy, _⟩
  obtain ⟨z, hz, hval⟩ := add_coefficients hu hv
  exact ⟨support z, z, hz, by rw [hval, hx, hy], rfl⟩

end LastGap
