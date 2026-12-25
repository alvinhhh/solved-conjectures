import TwinGeometry

namespace TwinTrade

variable {F : Type} [Field F]

private theorem exists_moves (u : F) (hu : u ≠ 0) : ∃ e : F ≃ F, Moves e u := by
  classical
  let scale : F ≃ F :=
    { toFun := fun x => u * x
      invFun := fun x => u⁻¹ * x
      left_inv := fun x => by
        change u⁻¹ * (u * x) = x
        rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      right_inv := fun x => by
        change u * (u⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] }
  refine ⟨scale.trans (Equiv.swap 0 1), ?_, ?_, ?_⟩
  · change Equiv.swap (0 : F) 1 (u * 0) = 1
    rw [mul_zero, Equiv.swap_apply_left]
  · change Equiv.swap (0 : F) 1 (u * u⁻¹) = 0
    rw [mul_inv_cancel₀ hu, Equiv.swap_apply_right]
  · intro x hx hxi
    change Equiv.swap (0 : F) 1 (u * x) = u * x
    exact Equiv.swap_apply_of_ne_of_ne (mul_ne_zero hu hx)
      (fun h => hxi (eq_inv_of_mul_eq_one_right h))

private theorem moves_cyclic {e : F ≃ F} {u : F} (he : Moves e u) (hu : Generator u) :
    CyclicOn e := by
  intro Q hQ
  have h01 : Q 0 ↔ Q 1 := by
    have h := hQ 0
    rwa [he.1] at h
  have hn : ∀ n : ℕ, Q (u ^ n) ↔ Q 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ']
      by_cases h : u ^ n = u⁻¹
      · rw [h, mul_inv_cancel₀ hu.1]
      · have k := hQ (u ^ n)
        rw [he.2.2 _ (pow_ne_zero n hu.1) h] at k
        exact k.symm.trans ih
  have h1 : ∀ x, Q x ↔ Q 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx]
      exact h01
    · obtain ⟨n, rfl⟩ := hu.2.2 x hx
      exact hn n
  exact fun i j => (h1 i).trans (h1 j).symm

private theorem generator_ne_one {u : F} (hu : Generator u) : u ≠ 1 := by
  intro h
  apply hu.2.1
  rw [h, one_pow]

private theorem generator_ne_inv {u : F} (hu : Generator u) : u ≠ u⁻¹ := by
  intro h
  apply hu.2.1
  rw [pow_two]
  calc
    u * u = u * u⁻¹ := congrArg (u * ·) h
    _ = 1 := mul_inv_cancel₀ hu.1

private theorem moves_step {e : F ≃ F} {u : F} (he : Moves e u) (hu : Generator u)
    (i : F) : e i ≠ i := by
  by_cases h0 : i = 0
  · rw [h0, he.1]
    exact one_ne_zero
  by_cases hi : i = u⁻¹
  · rw [hi, he.2.1]
    exact (inv_ne_zero hu.1).symm
  rw [he.2.2 i h0 hi]
  intro h
  exact generator_ne_one hu (mul_right_cancel₀ h0 (h.trans (one_mul i).symm))

private def Swaps (s : F → F) (u : F) : Prop :=
  s 0 = u ∧ s u = 0 ∧ s 1 = u⁻¹ ∧ s u⁻¹ = 1 ∧
    ∀ x, x ≠ 0 → x ≠ u → x ≠ 1 → x ≠ u⁻¹ → s x = x

private theorem exists_swaps {u : F} (hu : Generator u) : ∃ s : F → F, Swaps s u := by
  classical
  have h1 := generator_ne_one hu
  have hi := generator_ne_inv hu
  have hi0 := inv_ne_zero hu.1
  have hi1 : u⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
  refine ⟨fun x => Equiv.swap 0 u (Equiv.swap 1 u⁻¹ x), ?_, ?_, ?_, ?_, ?_⟩
  · change Equiv.swap 0 u (Equiv.swap 1 u⁻¹ 0) = u
    rw [Equiv.swap_apply_of_ne_of_ne zero_ne_one hi0.symm, Equiv.swap_apply_left]
  · change Equiv.swap 0 u (Equiv.swap 1 u⁻¹ u) = 0
    rw [Equiv.swap_apply_of_ne_of_ne h1 hi, Equiv.swap_apply_right]
  · change Equiv.swap 0 u (Equiv.swap 1 u⁻¹ 1) = u⁻¹
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi0 hi.symm]
  · change Equiv.swap 0 u (Equiv.swap 1 u⁻¹ u⁻¹) = 1
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne one_ne_zero h1.symm]
  · intro x hx0 hxu hx1 hxi
    change Equiv.swap 0 u (Equiv.swap 1 u⁻¹ x) = x
    rw [Equiv.swap_apply_of_ne_of_ne hx1 hxi, Equiv.swap_apply_of_ne_of_ne hx0 hxu]

private theorem swapped_cyclic {e : F ≃ F} {s : F → F} {u : F} (he : Moves e u)
    (hs : Swaps s u) (hu : Generator u) : CyclicOn (fun i => e (s i)) := by
  obtain ⟨s0, su, s1, si, sx⟩ := hs
  have hi1 : (1 : F) ≠ u⁻¹ := fun h => generator_ne_one hu (inv_eq_one.mp h.symm)
  have e1 : e 1 = u := by
    rw [he.2.2 1 one_ne_zero hi1, mul_one]
  intro Q hQ
  have hQ' : ∀ i, Q i ↔ Q (e (s i)) := hQ
  have q0 : Q 0 ↔ Q (e u) := by
    have h := hQ' 0
    rwa [s0] at h
  have qu : Q u ↔ Q 1 := by
    have h := hQ' u
    rwa [su, he.1] at h
  have q1 : Q 1 ↔ Q 0 := by
    have h := hQ' 1
    rwa [s1, he.2.1] at h
  have qi : Q u⁻¹ ↔ Q u := by
    have h := hQ' u⁻¹
    rwa [si, e1] at h
  apply moves_cyclic he hu Q
  intro i
  by_cases h0 : i = 0
  · rw [h0, he.1]
    exact q1.symm
  by_cases h1 : i = 1
  · rw [h1, e1]
    exact qu.symm
  by_cases hiu : i = u
  · rw [hiu]
    exact qu.trans (q1.trans q0)
  by_cases hii : i = u⁻¹
  · rw [hii, he.2.1]
    exact qi.trans (qu.trans q1)
  have h := hQ' i
  rwa [sx i h0 hiu h1 hii] at h

private theorem corner_inj {u : F} (hu : Generator u) :
    Function.Injective (fun v : Bool × Bool => corner u v.1 v.2) := by
  have h0u : (0 : F) ≠ u := hu.1.symm
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0i : (0 : F) ≠ u⁻¹ := (inv_ne_zero hu.1).symm
  have hu1 : u ≠ 1 := generator_ne_one hu
  have hui : u ≠ u⁻¹ := generator_ne_inv hu
  have h1i : (1 : F) ≠ u⁻¹ := fun h => hu1 (inv_eq_one.mp h.symm)
  rintro ⟨b, d⟩ ⟨b', d'⟩ h
  cases b <;> cases d <;> cases b' <;> cases d' <;> dsimp only [corner] at h <;>
    first
    | rfl
    | exact (h0u h).elim
    | exact (h0u h.symm).elim
    | exact (h01 h).elim
    | exact (h01 h.symm).elim
    | exact (h0i h).elim
    | exact (h0i h.symm).elim
    | exact (hu1 h).elim
    | exact (hu1 h.symm).elim
    | exact (hui h).elim
    | exact (hui h.symm).elim
    | exact (h1i h).elim
    | exact (h1i h.symm).elim

private theorem sphere_pattern {u : F} (hu : Generator u) :
    ∃ p : Pattern F Empty, Placed p u Empty.elim := by
  obtain ⟨e, he⟩ := exists_moves u hu.1
  exact ⟨{ nxt := e
           sw := id
           idx := fun v => v.1.elim
           idx_inj := fun v => v.1.elim
           swap := fun v => v.1.elim
           other := fun _ h => (h rfl).elim
           apart := fun v => v.1.elim
           step := moves_step he hu
           cycle := moves_cyclic he hu
           new_cycle := moves_cyclic he hu },
    he, fun v => v.elim, fun v => v.1.elim⟩

private theorem torus_pattern {u : F} (hu : Generator u) :
    ∃ p : Pattern F Bool, Placed p u id := by
  obtain ⟨e, he⟩ := exists_moves u hu.1
  obtain ⟨s, hs⟩ := exists_swaps hu
  have hu1 := generator_ne_one hu
  have hui := generator_ne_inv hu
  have h1i : (1 : F) ≠ u⁻¹ := fun h => hu1 (inv_eq_one.mp h.symm)
  refine ⟨{ nxt := e
            sw := s
            idx := fun v => corner u v.1 v.2
            idx_inj := corner_inj hu
            swap := ?_
            other := ?_
            apart := ?_
            step := moves_step he hu
            cycle := moves_cyclic he hu
            new_cycle := swapped_cyclic he hs hu },
    he, Function.injective_id, fun _ => rfl⟩
  · rintro ⟨b, d⟩
    cases b <;> cases d
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
    · exact hs.2.2.2.1
  · intro i hi
    by_contra h
    exact hi (hs.2.2.2.2 i
      (fun k => h ⟨(false, false), k.symm⟩) (fun k => h ⟨(false, true), k.symm⟩)
      (fun k => h ⟨(true, false), k.symm⟩) (fun k => h ⟨(true, true), k.symm⟩))
  · rintro ⟨b, d⟩
    cases b <;> cases d
    · change e 0 ≠ u
      rw [he.1]
      exact hu1.symm
    · change e u ≠ 0
      rw [he.2.2 u hu.1 hui]
      exact mul_ne_zero hu.1 hu.1
    · change e 1 ≠ u⁻¹
      rw [he.2.2 1 one_ne_zero h1i, mul_one]
      exact hui
    · change e u⁻¹ ≠ 1
      rw [he.2.1]
      exact zero_ne_one

theorem patterns {F : Type} [Field F] [Fintype F] (u : F) (hu : Generator u) :
    (∃ p : Pattern F Empty, Placed p u Empty.elim) ∧
      (∃ p : Pattern F Bool, Placed p u id) :=
  ⟨sphere_pattern hu, torus_pattern hu⟩

end TwinTrade

#print axioms TwinTrade.patterns
