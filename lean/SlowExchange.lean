import SlowDefs

/-!
# Exchange: making a prescribed set positive at unit price per vertex

`exchange`: given the two-class flip interface `hf`, any proper labelling `f` of `S` by naturals
can be replaced by a proper labelling that is positive on `N ⊆ S`, at total cost at most
`∑ f + |N|`.
-/

namespace Slow
open Finset

private theorem exchange_arith {g b d kt F n' z n : ℕ} (h1 : g + b = kt + d)
    (hs : kt ≤ F + n') (hc : d ≤ b + z) (hn : z + n' = n) : g ≤ F + n := by
  omega

/-- One flip. `k` is a proper labelling of the nonzero part of `f`, already lowered by one;
restore it as `k + 1`, then flip the zero class of `f` against the zero class of `k`. -/
private theorem exchange_step {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hf : ∀ {A B Z : Finset V}, Free G A → Free G B → Disjoint A B → Z ⊆ A →
      ∃ C D : Finset V, C ∪ D = A ∪ B ∧ Disjoint C D ∧ Free G C ∧ Free G D ∧ Z ⊆ D ∧
        D.card ≤ B.card + Z.card)
    (S N : Finset V) (hN : N ⊆ S) (f : V → ℕ) (hp : Proper G S f) (k : V → ℕ)
    (hk : Proper G (S.filter (fun x => ¬ f x = 0)) k)
    (hpos : ∀ x ∈ N, ¬ f x = 0 → 0 < k x)
    (hsum : (∑ x ∈ S.filter (fun x => ¬ f x = 0), k x) + (S.filter (fun x => ¬ f x = 0)).card
      ≤ (∑ x ∈ S, f x) + (N.filter (fun x => ¬ f x = 0)).card) :
    ∃ g : V → ℕ, Proper G S g ∧ (∀ x ∈ N, 0 < g x) ∧
      (∑ x ∈ S, g x) ≤ (∑ x ∈ S, f x) + N.card := by
  have hA : Free G (S.filter (fun x => f x = 0)) := by
    intro x hx y hy hxy
    rw [mem_filter] at hx hy
    exact hp x hx.1 y hy.1 hxy (hx.2.trans hy.2.symm)
  have hB : Free G (S.filter (fun x => ¬ f x = 0 ∧ k x = 0)) := by
    intro x hx y hy hxy
    rw [mem_filter] at hx hy
    exact hk x (mem_filter.mpr ⟨hx.1, hx.2.1⟩) y (mem_filter.mpr ⟨hy.1, hy.2.1⟩) hxy
      (hx.2.2.trans hy.2.2.symm)
  have hAB : Disjoint (S.filter (fun x => f x = 0))
      (S.filter (fun x => ¬ f x = 0 ∧ k x = 0)) := by
    rw [disjoint_left]
    intro x hx hy
    rw [mem_filter] at hx hy
    exact hy.2.1 hx.2
  have hZ : N.filter (fun x => f x = 0) ⊆ S.filter (fun x => f x = 0) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hN hx.1, hx.2⟩
  obtain ⟨C, D, hCD, hdis, hC, hD, hZD, hcard⟩ := hf hA hB hAB hZ
  have hmem : ∀ x, x ∈ C ∨ x ∈ D ↔ x ∈ S ∧ (f x = 0 ∨ k x = 0) := by
    intro x
    rw [← mem_union, hCD, mem_union, mem_filter, mem_filter]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2.2⟩
    · rintro ⟨hS, h | h⟩
      · exact Or.inl ⟨hS, h⟩
      · by_cases h0 : f x = 0
        · exact Or.inl ⟨hS, h0⟩
        · exact Or.inr ⟨hS, h0, h⟩
  have hout : ∀ x ∈ S, x ∉ C → x ∉ D → ¬ f x = 0 ∧ ¬ k x = 0 := by
    intro x hx hxC hxD
    have h : ¬ (x ∈ S ∧ (f x = 0 ∨ k x = 0)) := fun h => ((hmem x).mpr h).elim hxC hxD
    exact ⟨fun h0 => h ⟨hx, Or.inl h0⟩, fun h0 => h ⟨hx, Or.inr h0⟩⟩
  refine ⟨fun x => if x ∈ C then 0 else if x ∈ D then 1 else k x + 1, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    show (if x ∈ C then 0 else if x ∈ D then 1 else k x + 1)
      ≠ (if y ∈ C then 0 else if y ∈ D then 1 else k y + 1)
    by_cases hxC : x ∈ C
    · by_cases hyC : y ∈ C
      · exact absurd hxy (hC x hxC y hyC)
      · rw [ite_eq_left hxC, ite_eq_right hyC]
        by_cases hyD : y ∈ D
        · rw [ite_eq_left hyD]
          omega
        · rw [ite_eq_right hyD]
          omega
    · rw [ite_eq_right hxC]
      by_cases hyC : y ∈ C
      · rw [ite_eq_left hyC]
        by_cases hxD : x ∈ D
        · rw [ite_eq_left hxD]
          omega
        · rw [ite_eq_right hxD]
          omega
      · rw [ite_eq_right hyC]
        by_cases hxD : x ∈ D
        · by_cases hyD : y ∈ D
          · exact absurd hxy (hD x hxD y hyD)
          · rw [ite_eq_left hxD, ite_eq_right hyD]
            have h2 := (hout y hy hyC hyD).2
            omega
        · rw [ite_eq_right hxD]
          by_cases hyD : y ∈ D
          · rw [ite_eq_left hyD]
            have h2 := (hout x hx hxC hxD).2
            omega
          · rw [ite_eq_right hyD]
            have h2 := hk x (mem_filter.mpr ⟨hx, (hout x hx hxC hxD).1⟩) y
              (mem_filter.mpr ⟨hy, (hout y hy hyC hyD).1⟩) hxy
            omega
  · intro x hx
    show 0 < (if x ∈ C then 0 else if x ∈ D then 1 else k x + 1)
    have hxC : x ∉ C := by
      intro hxC
      by_cases h0 : f x = 0
      · exact (disjoint_left.mp hdis) hxC (hZD (mem_filter.mpr ⟨hx, h0⟩))
      · have h1 := ((hmem x).mp (Or.inl hxC)).2
        have h2 := hpos x hx h0
        rcases h1 with h1 | h1
        · exact h0 h1
        · omega
    rw [ite_eq_right hxC]
    by_cases hxD : x ∈ D
    · rw [ite_eq_left hxD]
      omega
    · rw [ite_eq_right hxD]
      omega
  · show (∑ x ∈ S, (if x ∈ C then 0 else if x ∈ D then 1 else k x + 1))
      ≤ (∑ x ∈ S, f x) + N.card
    have key : ∀ x ∈ S,
        (if x ∈ C then 0 else if x ∈ D then 1 else k x + 1)
            + (if ¬ f x = 0 ∧ k x = 0 then 1 else 0)
          = (if ¬ f x = 0 then k x + 1 else 0) + (if x ∈ D then 1 else 0) := by
      intro x hx
      by_cases hxC : x ∈ C
      · have hxD : x ∉ D := disjoint_left.mp hdis hxC
        have h1 := ((hmem x).mp (Or.inl hxC)).2
        by_cases h0 : f x = 0
        · have hnB : ¬ (¬ f x = 0 ∧ k x = 0) := fun h => h.1 h0
          rw [ite_eq_left hxC, ite_eq_right hxD, ite_eq_right hnB, ite_eq_right (not_not_intro h0)]
        · have h2 : k x = 0 := h1.resolve_left h0
          have hB' : ¬ f x = 0 ∧ k x = 0 := ⟨h0, h2⟩
          rw [ite_eq_left hxC, ite_eq_right hxD, ite_eq_left hB', ite_eq_left h0]
          omega
      · by_cases hxD : x ∈ D
        · have h1 := ((hmem x).mp (Or.inr hxD)).2
          by_cases h0 : f x = 0
          · have hnB : ¬ (¬ f x = 0 ∧ k x = 0) := fun h => h.1 h0
            rw [ite_eq_right hxC, ite_eq_left hxD, ite_eq_left hxD, ite_eq_right hnB, ite_eq_right (not_not_intro h0),
              Nat.add_comm 1 0]
          · have h2 : k x = 0 := h1.resolve_left h0
            have hB' : ¬ f x = 0 ∧ k x = 0 := ⟨h0, h2⟩
            rw [ite_eq_right hxC, ite_eq_left hxD, ite_eq_left hxD, ite_eq_left hB', ite_eq_left h0]
            omega
        · have h0 := (hout x hx hxC hxD).1
          have hnB : ¬ (¬ f x = 0 ∧ k x = 0) := fun h => (hout x hx hxC hxD).2 h.2
          rw [ite_eq_right hxC, ite_eq_right hxD, ite_eq_right hxD, ite_eq_right hnB, ite_eq_left h0]
    have h1 : (∑ x ∈ S, (if x ∈ C then 0 else if x ∈ D then 1 else k x + 1))
          + (∑ x ∈ S, (if ¬ f x = 0 ∧ k x = 0 then (1 : ℕ) else 0))
        = (∑ x ∈ S, (if ¬ f x = 0 then k x + 1 else 0))
          + ∑ x ∈ S, (if x ∈ D then (1 : ℕ) else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl key
    have hBc : (∑ x ∈ S, (if ¬ f x = 0 ∧ k x = 0 then (1 : ℕ) else 0))
        = (S.filter (fun x => ¬ f x = 0 ∧ k x = 0)).card := by
      rw [card_eq_sum_ones, sum_filter]
    have hDS : D ⊆ S := fun x hx => ((hmem x).mp (Or.inr hx)).1
    have hDc : (∑ x ∈ S, (if x ∈ D then (1 : ℕ) else 0)) = D.card := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hDS, ← card_eq_sum_ones]
    have hU : (∑ x ∈ S, (if ¬ f x = 0 then k x + 1 else 0))
        = (∑ x ∈ S.filter (fun x => ¬ f x = 0), k x)
          + (S.filter (fun x => ¬ f x = 0)).card := by
      rw [← sum_filter, sum_add_distrib, card_eq_sum_ones]
    have hNc : (N.filter (fun x => f x = 0)).card + (N.filter (fun x => ¬ f x = 0)).card
        = N.card := card_filter_add_card_filter_not _
    rw [hBc, hDc, hU] at h1
    exact exchange_arith h1 hsum hcard hNc

private theorem exchange_aux {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hf : ∀ {A B Z : Finset V}, Free G A → Free G B → Disjoint A B → Z ⊆ A →
      ∃ C D : Finset V, C ∪ D = A ∪ B ∧ Disjoint C D ∧ Free G C ∧ Free G D ∧ Z ⊆ D ∧
        D.card ≤ B.card + Z.card)
    (n : ℕ) : ∀ (S N : Finset V) (f : V → ℕ), N ⊆ S → Proper G S f → (∀ x ∈ S, f x < n) →
      ∃ g : V → ℕ, Proper G S g ∧ (∀ x ∈ N, 0 < g x) ∧
        (∑ x ∈ S, g x) ≤ (∑ x ∈ S, f x) + N.card := by
  induction n with
  | zero =>
    intro S N f hN hp hb
    refine ⟨f, hp, ?_, Nat.le_add_right _ _⟩
    intro x hx
    exact absurd (hb x (hN hx)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro S N f hN hp hb
    have hN' : N.filter (fun x => ¬ f x = 0) ⊆ S.filter (fun x => ¬ f x = 0) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hN hx.1, hx.2⟩
    have hp' : Proper G (S.filter (fun x => ¬ f x = 0)) (fun x => f x - 1) := by
      intro x hx y hy hxy
      rw [mem_filter] at hx hy
      have h := hp x hx.1 y hy.1 hxy
      have hx0 := hx.2
      have hy0 := hy.2
      show f x - 1 ≠ f y - 1
      omega
    have hb' : ∀ x ∈ S.filter (fun x => ¬ f x = 0), f x - 1 < n := by
      intro x hx
      rw [mem_filter] at hx
      have h := hb x hx.1
      have hx0 := hx.2
      omega
    obtain ⟨k, hk, hkpos, hksum⟩ :=
      ih (S.filter (fun x => ¬ f x = 0)) (N.filter (fun x => ¬ f x = 0)) (fun x => f x - 1)
        hN' hp' hb'
    refine exchange_step G hf S N hN f hp k hk ?_ ?_
    · intro x hx h0
      exact hkpos x (mem_filter.mpr ⟨hx, h0⟩)
    · have hksum' : (∑ x ∈ S.filter (fun x => ¬ f x = 0), k x)
          ≤ (∑ x ∈ S.filter (fun x => ¬ f x = 0), (f x - 1))
            + (N.filter (fun x => ¬ f x = 0)).card := hksum
      have e1 : (∑ x ∈ S, f x) = ∑ x ∈ S.filter (fun x => ¬ f x = 0), f x := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro x _
        by_cases h0 : f x = 0
        · rw [ite_eq_right (not_not_intro h0)]
          exact h0
        · rw [ite_eq_left h0]
      have e2 : (∑ x ∈ S.filter (fun x => ¬ f x = 0), f x)
          = (∑ x ∈ S.filter (fun x => ¬ f x = 0), (f x - 1))
            + (S.filter (fun x => ¬ f x = 0)).card := by
        rw [card_eq_sum_ones, ← sum_add_distrib]
        refine sum_congr rfl ?_
        intro x hx
        rw [mem_filter] at hx
        have hx0 := hx.2
        omega
      omega

theorem exchange {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hf : ∀ {A B Z : Finset V}, Free G A → Free G B → Disjoint A B → Z ⊆ A → ∃ C D : Finset V, C ∪ D = A ∪ B ∧ Disjoint C D ∧ Free G C ∧ Free G D ∧ Z ⊆ D ∧ D.card ≤ B.card + Z.card) (S N : Finset V) (hN : N ⊆ S) (f : V → ℕ) (hp : Proper G S f) : ∃ g : V → ℕ, Proper G S g ∧ (∀ x ∈ N, 0 < g x) ∧ (∑ x ∈ S, g x) ≤ (∑ x ∈ S, f x) + N.card := by
  refine exchange_aux G hf ((∑ x ∈ S, f x) + 1) S N f hN hp ?_
  intro x hx
  have h := add_sum_erase S f hx
  omega

end Slow

#print axioms Slow.exchange
