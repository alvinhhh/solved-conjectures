import RoomProbeModel

/-!
# Completing a row

A row within the cap can be completed to a genuine ranking that keeps every revealed entry,
puts a chosen unrevealed agent among the first `h + 1` ranks and puts the partner at rank at
least `n + h`.
-/

namespace RoomProbe

private def shiftFin {N : Nat} (base m : Nat) (hN : base + m ≤ N) (i : Fin m) : Fin N :=
  ⟨base + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt base) hN⟩

/-- A window of `m` consecutive values contains a value outside any set of fewer than `m`
values. -/
theorem exists_fresh {N : Nat} (U : Finset (Fin N)) (base m : Nat) (hN : base + m ≤ N)
    (hU : U.card < m) : ∃ r : Fin N, base ≤ r.val ∧ r.val < base + m ∧ r ∉ U := by
  apply Classical.byContradiction
  intro H
  have hall : ∀ i : Fin m, shiftFin base m hN i ∈ U := by
    intro i
    apply Classical.byContradiction
    intro hi
    exact H ⟨shiftFin base m hN i, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt base, hi⟩
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m))) (t := U)
    (shiftFin base m hN) (fun i _ => Finset.mem_coe.mpr (hall i))
    (fun i _ j _ hij => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij)))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem injOn_update {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β)
    (s : Finset α) (x : α) (r : β) (hg : Set.InjOn g ↑s)
    (hr : r ∉ s.image g) : Set.InjOn (Function.update g x r) ↑(insert x s) := by
  intro y hy z hz hyz
  have hy2 := Finset.mem_insert.mp (Finset.mem_coe.mp hy)
  have hz2 := Finset.mem_insert.mp (Finset.mem_coe.mp hz)
  by_cases hyx : y = x
  · by_cases hzx : z = x
    · rw [hyx, hzx]
    · exfalso
      rw [hyx, Function.update_self, Function.update_of_ne hzx] at hyz
      exact hr (Finset.mem_image.mpr ⟨z, hz2.resolve_left hzx, hyz.symm⟩)
  · by_cases hzx : z = x
    · exfalso
      rw [hzx, Function.update_self, Function.update_of_ne hyx] at hyz
      exact hr (Finset.mem_image.mpr ⟨y, hy2.resolve_left hyx, hyz⟩)
    · rw [Function.update_of_ne hyx, Function.update_of_ne hzx] at hyz
      exact hg (Finset.mem_coe.mpr (hy2.resolve_left hyx))
        (Finset.mem_coe.mpr (hz2.resolve_left hzx)) hyz

/-- A partial injection on a set of agents extends to a bijection of the agent set. -/
theorem extend_to_equiv {n : Nat} (g : Agent n → Agent n) (s : Finset (Agent n))
    (hg : Set.InjOn g ↑s) : ∃ e : Agent n ≃ Agent n, ∀ i ∈ s, e i = g i := by
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Agent n)
    (t := (Finset.univ : Finset (Agent n))) Finset.card_univ.symm (s := s) (f := g)
    (Finset.subset_univ _) hg
  exact ⟨e.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), fun i hi => he i hi⟩

/-- Completion of a row within the cap.  `f` is any genuine row of agent `a`, `R` a set of
at most `h` names whose entries must be kept, `v ∉ R` an agent to be moved among the first
`h + 1` ranks, and `p` the partner, which is either unrevealed or already at rank at least
`n + h`. -/
theorem row_completion {n : Nat} (h : Nat) (hh : 8 * h ≤ n) (hn : 8 ≤ n)
    (f : Agent n ≃ Agent n) (a p v : Agent n) (R : Finset (Agent n)) (hR : R.card ≤ h)
    (hva : v ≠ a) (hvR : v ∉ R) (hpa : p ≠ a) (hpv : p ≠ v)
    (hp : p ∈ R → n + h ≤ (f p).val) :
    ∃ g : Agent n ≃ Agent n, g a = f a ∧ (∀ b ∈ R, g b = f b) ∧
      n + h ≤ (g p).val ∧ (g v).val ≤ h + 1 := by
  have hU1 : ((insert a R).image f).card < h + 2 := by
    have h1 := Finset.card_image_le (s := insert a R) (f := f)
    have h2 := Finset.card_insert_le a R
    omega
  obtain ⟨rv, -, hrv, hrvU⟩ := exists_fresh ((insert a R).image f) 0 (h + 2) (by omega) hU1
  have hinj1 : Set.InjOn (⇑f) ↑(insert a R) := fun x _ y _ hxy => f.injective hxy
  have hinj2 := injOn_update (⇑f) (insert a R) v rv hinj1 hrvU
  have hav : a ≠ v := Ne.symm hva
  by_cases hpR : p ∈ R
  · obtain ⟨e, he⟩ := extend_to_equiv (Function.update (⇑f) v rv) (insert v (insert a R)) hinj2
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · rw [he a (Finset.mem_insert_of_mem (Finset.mem_insert_self a R)),
        Function.update_of_ne hav]
    · intro b hb
      have hbv : b ≠ v := fun hbv => hvR (hbv ▸ hb)
      rw [he b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)),
        Function.update_of_ne hbv]
    · rw [he p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpR)),
        Function.update_of_ne hpv]
      exact hp hpR
    · rw [he v (Finset.mem_insert_self v _), Function.update_self]
      omega
  · have hU2 : ((insert v (insert a R)).image (Function.update (⇑f) v rv)).card < n - h := by
      have h1 := Finset.card_image_le (s := insert v (insert a R))
        (f := Function.update (⇑f) v rv)
      have h2 := Finset.card_insert_le v (insert a R)
      have h3 := Finset.card_insert_le a R
      omega
    obtain ⟨rp, hrp, -, hrpU⟩ :=
      exists_fresh ((insert v (insert a R)).image (Function.update (⇑f) v rv)) (n + h) (n - h)
        (by omega) hU2
    have hinj3 := injOn_update (Function.update (⇑f) v rv) (insert v (insert a R)) p rp
      hinj2 hrpU
    obtain ⟨e, he⟩ := extend_to_equiv (Function.update (Function.update (⇑f) v rv) p rp)
      (insert p (insert v (insert a R))) hinj3
    have hap : a ≠ p := Ne.symm hpa
    have hvp : v ≠ p := Ne.symm hpv
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · rw [he a (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self a R))),
        Function.update_of_ne hap, Function.update_of_ne hav]
    · intro b hb
      have hbv : b ≠ v := fun hbv => hvR (hbv ▸ hb)
      have hbp : b ≠ p := fun hbp => hpR (hbp ▸ hb)
      rw [he b (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))),
        Function.update_of_ne hbp, Function.update_of_ne hbv]
    · rw [he p (Finset.mem_insert_self p _), Function.update_self]
      exact hrp
    · rw [he v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)),
        Function.update_of_ne hvp, Function.update_self]
      omega

end RoomProbe

#print axioms RoomProbe.exists_fresh
#print axioms RoomProbe.extend_to_equiv
#print axioms RoomProbe.row_completion
