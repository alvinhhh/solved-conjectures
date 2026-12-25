import RingCycleModel
import Mathlib.Data.Fin.VecNotation

/-! The square of the cycle on fifteen vertices. -/
namespace RingCycle

/-- Two of the fifteen positions are adjacent when they differ by one or two modulo fifteen. -/
def ring : SimpleGraph (Fin 15) where
  Adj a b := (a.val + 1) % 15 = b.val ∨ (a.val + 2) % 15 = b.val ∨
    (b.val + 1) % 15 = a.val ∨ (b.val + 2) % 15 = a.val
  symm := ⟨fun a b h => by omega⟩
  loopless := ⟨fun a h => by omega⟩

theorem ring_adj {a b : Fin 15} : ring.Adj a b ↔
    (a.val + 1) % 15 = b.val ∨ (a.val + 2) % 15 = b.val ∨
      (b.val + 1) % 15 = a.val ∨ (b.val + 2) % 15 = a.val := Iff.rfl

theorem ring_connected : ring.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have h : ∀ (k : ℕ) (hk : k < 15), ring.Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [ring_adj]
      left
      exact Nat.mod_eq_of_lt hk
  exact fun w => h w.val w.isLt

/-- A nonempty set of at most three vertices without isolated vertices has a center. -/
theorem exists_center {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (ht : Total G D) (hn : D.Nonempty) (hc : D.card ≤ 3) :
    ∃ c ∈ D, ∀ d ∈ D, d = c ∨ G.Adj c d := by
  classical
  obtain ⟨v, hv⟩ := hn
  obtain ⟨w, hw, hvw⟩ := ht v hv
  by_cases h : ∀ d ∈ D, d = v ∨ G.Adj v d
  · exact ⟨v, hv, h⟩
  obtain ⟨u, hu, hnu⟩ : ∃ u ∈ D, ¬ (u = v ∨ G.Adj v u) := by
    by_contra hx
    exact h fun d hd => by_contra fun hd' => hx ⟨d, hd, hd'⟩
  have huv : u ≠ v := fun he => hnu (Or.inl he)
  have hvu : ¬ G.Adj v u := fun he => hnu (Or.inr he)
  have huw : u ≠ w := fun he => hvu (he ▸ hvw)
  have hall : ∀ d ∈ D, d = u ∨ d = v ∨ d = w := by
    have hs : ({u, v, w} : Finset V) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({u, v, w} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw.ne, rfl⟩
    intro d hd
    rw [← Finset.eq_of_subset_of_card_le hs (by omega)] at hd
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  have hwu : G.Adj w u := by
    obtain ⟨e, he, hue⟩ := ht u hu
    rcases hall e he with rfl | rfl | rfl
    · exact absurd hue (G.irrefl)
    · exact absurd hue.symm hvu
    · exact hue.symm
  refine ⟨w, hw, fun d hd => ?_⟩
  rcases hall d hd with rfl | rfl | rfl
  · exact Or.inr hwu
  · exact Or.inr hvw.symm
  · exact Or.inl rfl

/-- Steps from the center to the six vertices of the surviving cycle. -/
private def offset : Fin 6 → ℕ := ![5, 7, 9, 10, 8, 6]

private theorem offset_range : ∀ i, 5 ≤ offset i ∧ offset i ≤ 10 := by decide

private theorem offset_injective : ∀ i j, offset i = offset j → i = j := by decide

private theorem offset_step : ∀ i j : Fin 6, j.val = (i.val + 1) % 6 →
    offset j = offset i + 1 ∨ offset j = offset i + 2 ∨
      offset i = offset j + 1 ∨ offset i = offset j + 2 := by decide

private def survivor (c : Fin 15) (i : Fin 6) : Fin 15 :=
  ⟨(c.val + offset i) % 15, Nat.mod_lt _ (by omega)⟩

private theorem survivor_injective (c : Fin 15) : Function.Injective (survivor c) := by
  intro i j h
  have hv : (c.val + offset i) % 15 = (c.val + offset j) % 15 := congrArg Fin.val h
  have hi := offset_range i
  have hj := offset_range j
  exact offset_injective i j (by omega)

private theorem survivor_step (c : Fin 15) (i j : Fin 6) (h : j.val = (i.val + 1) % 6) :
    ring.Adj (survivor c i) (survivor c j) := by
  have hs := offset_step i j h
  rw [ring_adj]
  change ((c.val + offset i) % 15 + 1) % 15 = (c.val + offset j) % 15 ∨
    ((c.val + offset i) % 15 + 2) % 15 = (c.val + offset j) % 15 ∨
    ((c.val + offset j) % 15 + 1) % 15 = (c.val + offset i) % 15 ∨
    ((c.val + offset j) % 15 + 2) % 15 = (c.val + offset i) % 15
  omega

private theorem survivor_far (c d : Fin 15) (i : Fin 6) (hd : d = c ∨ ring.Adj c d) :
    ¬ (survivor c i = d ∨ ring.Adj d (survivor c i)) := by
  have hi := offset_range i
  rw [ring_adj] at hd
  rw [ring_adj, Fin.ext_iff]
  rw [Fin.ext_iff] at hd
  change ¬ ((c.val + offset i) % 15 = d.val ∨ _ = (c.val + offset i) % 15 ∨
    _ = (c.val + offset i) % 15 ∨ ((c.val + offset i) % 15 + 1) % 15 = _ ∨
    ((c.val + offset i) % 15 + 2) % 15 = _)
  generalize offset i = k at *
  omega

/-- A total set of at most three vertices leaves a cycle of length six. -/
theorem cycle_survives {D : Finset (Fin 15)} (ht : Total ring D) (hc : D.card ≤ 3) :
    ContainsCycle ring (closedNeighborhood ring D)ᶜ 6 := by
  obtain ⟨c, h⟩ : ∃ c, ∀ d ∈ D, d = c ∨ ring.Adj c d := by
    rcases D.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, fun d hd => absurd hd (Finset.notMem_empty d)⟩
    · obtain ⟨c, _, h⟩ := exists_center ht hn hc
      exact ⟨c, h⟩
  refine ⟨survivor c, survivor_injective c, ?_, survivor_step c⟩
  rintro i ⟨d, hd, hi⟩
  exact survivor_far c d i (h d hd) hi

/-- Every total 6-cycle isolating set of the ring has at least four vertices. -/
theorem four_le_card {D : Finset (Fin 15)} (h : TotalIsolating ring 6 D) : 4 ≤ D.card := by
  by_contra hc
  exact h.2 (cycle_survives h.1 (by omega))

/-- Four vertices suffice, since only five positions remain. -/
theorem four_isolating : TotalIsolating ring 6 {0, 1, 3, 5} := by
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, by rw [ring_adj]; decide⟩
    · exact ⟨0, by simp, by rw [ring_adj]; decide⟩
    · exact ⟨1, by simp, by rw [ring_adj]; decide⟩
    · exact ⟨3, by simp, by rw [ring_adj]; decide⟩
  · rintro ⟨c, hinj, hc, _⟩
    have hr : ∀ i, 8 ≤ (c i).val ∧ (c i).val ≤ 12 := by
      intro i
      have h0 : ∀ d ∈ ({0, 1, 3, 5} : Finset (Fin 15)), ¬ (c i = d ∨ ring.Adj d (c i)) :=
        fun d hd hx => hc i ⟨d, hd, hx⟩
      have a0 := h0 0 (by simp)
      have a1 := h0 1 (by simp)
      have a5 := h0 5 (by simp)
      rw [ring_adj, Fin.ext_iff] at a0 a1 a5
      change ¬ ((c i).val = 0 ∨ (0 + 1) % 15 = (c i).val ∨ (0 + 2) % 15 = (c i).val ∨
        ((c i).val + 1) % 15 = 0 ∨ ((c i).val + 2) % 15 = 0) at a0
      change ¬ ((c i).val = 1 ∨ (1 + 1) % 15 = (c i).val ∨ (1 + 2) % 15 = (c i).val ∨
        ((c i).val + 1) % 15 = 1 ∨ ((c i).val + 2) % 15 = 1) at a1
      change ¬ ((c i).val = 5 ∨ (5 + 1) % 15 = (c i).val ∨ (5 + 2) % 15 = (c i).val ∨
        ((c i).val + 1) % 15 = 5 ∨ ((c i).val + 2) % 15 = 5) at a5
      omega
    have hf : Function.Injective
        (fun i : Fin 6 => (⟨(c i).val - 8, by have := hr i; omega⟩ : Fin 5)) := by
      intro i j hij
      have hv : (c i).val - 8 = (c j).val - 8 := congrArg Fin.val hij
      have hi := hr i
      have hj := hr j
      exact hinj (Fin.ext (by omega))
    have := Fintype.card_le_of_injective _ hf
    simp only [Fintype.card_fin] at this
    omega

/-- The total 6-cycle isolation number of the ring is exactly four. -/
theorem ring_isolation : isolationNumber ring 6 = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0, 1, 3, 5}, four_isolating, by decide⟩
  · obtain ⟨D, hD, hk⟩ := Nat.sInf_mem
      (s := {k | ∃ D : Finset (Fin 15), TotalIsolating ring 6 D ∧ D.card = k})
      ⟨_, {0, 1, 3, 5}, four_isolating, rfl⟩
    exact (four_le_card hD).trans hk.le

end RingCycle

#print axioms RingCycle.ring
#print axioms RingCycle.ring_adj
#print axioms RingCycle.ring_connected
#print axioms RingCycle.exists_center
#print axioms RingCycle.cycle_survives
#print axioms RingCycle.four_le_card
#print axioms RingCycle.four_isolating
#print axioms RingCycle.ring_isolation
