/-!
# One interval of the normalized Rees switch

The indices of the cycle are 1 through r. Group coordinates here are natural
representatives. Both margins and the symbol identities hold before reduction
modulo q. All lists retain multiplicities.
-/

namespace ReesPressure

abbrev SwitchPoint := Nat × Nat
abbrev SwitchCell := SwitchPoint × SwitchPoint

/-- The first index used at coordinate a. For a unit step all r indices occur. -/
def switchStart (s : Nat) : Nat := if s = 1 then 1 else 2

/-- The s points contributing the symbols that change, in order. -/
def switchRun (s a k : Nat) : SwitchPoint :=
  (if k = 0 then switchStart s else 1, a + k)

/-- Points on the cycle at the base coordinate, starting with the first run point. -/
def switchBase (s a k : Nat) : SwitchPoint := (switchStart s + k, a)

/-- One copy of each point to remove from the distinguished diagonal blocks. -/
def switchPoints (r s a : Nat) : List SwitchPoint :=
  (List.range s).map (switchRun s a) ++
  (List.range (r - switchStart s)).map (fun k => switchBase s a (k + 1))

def switchDelete (r s a : Nat) : List SwitchCell :=
  (switchPoints r s a).map fun p => (p, p)

/-- The run advances by one, its last row uses the wrap, and the remaining
rows at coordinate a take the preceding column. -/
def switchAdd (r s a : Nat) : List SwitchCell :=
  (List.range (s - 1)).map (fun k => (switchRun s a k, switchRun s a (k + 1))) ++
  (switchRun s a (s - 1), (r, a)) ::
  (List.range (r - switchStart s)).map (fun k => (switchBase s a (k + 1), switchBase s a k))

def switchLabel (r s i j : Nat) : Nat := if i = 1 ∧ j = r then s else 0

def switchSymbol (r s : Nat) (e : SwitchCell) : Nat :=
  e.1.2 + switchLabel r s e.1.1 e.2.1 + e.2.2

def switchSupported (r s : Nat) (e : SwitchCell) : Prop :=
  let i := e.1.1
  let j := e.2.1
  ((i = j ∨ i = j + 1) ∧ switchLabel r s i j = 0) ∨
    (i = 1 ∧ j = r ∧ switchLabel r s i j = s)

def switchBounds (r s a : Nat) (p : SwitchPoint) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ r ∧ a ≤ p.2 ∧ p.2 < a + s

variable {r s a : Nat}

private theorem start_bounds (s : Nat) : 1 ≤ switchStart s ∧ switchStart s ≤ 2 := by
  unfold switchStart
  split <;> omega

private theorem run_last (hs : 1 ≤ s) (a : Nat) :
    (switchRun s a (s - 1)).1 = 1 := by
  simp only [switchRun, switchStart]
  split
  · split <;> omega
  · rfl

private theorem map_range_last {α : Type} (f : Nat → α) (hs : 1 ≤ s) :
    (List.range s).map f = (List.range (s - 1)).map f ++ [f (s - 1)] := by
  cases s with
  | zero => omega
  | succ k => rw [List.range_succ, List.map_append]; rfl

private theorem map_range_first {α : Type} (f : Nat → α) (hs : 1 ≤ s) :
    (List.range s).map f = f 0 :: (List.range (s - 1)).map (fun k => f (k + 1)) := by
  cases s with
  | zero => omega
  | succ k => rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

private theorem perm_range {α : Type} (f : Nat → α) (m : Nat) :
    (f m :: (List.range m).map f).Perm
      (f 0 :: (List.range m).map (fun k => f (k + 1))) := by
  have h := map_range_first f (s := m + 1) (by omega)
  rw [map_range_last f (by omega)] at h
  exact (List.perm_append_singleton (f m) ((List.range m).map f)).symm.trans
    (List.Perm.of_eq h)

private theorem delete_fst (r s a : Nat) :
    (switchDelete r s a).map Prod.fst = switchPoints r s a := by
  simp [switchDelete, Function.comp_def]

private theorem delete_snd (r s a : Nat) :
    (switchDelete r s a).map Prod.snd = switchPoints r s a := by
  simp [switchDelete, Function.comp_def]

theorem switch_rows (r : Nat) (hs : 1 ≤ s) (a : Nat) :
    (switchAdd r s a).map Prod.fst = (switchDelete r s a).map Prod.fst := by
  rw [delete_fst]
  simp only [switchAdd, switchPoints, List.map_append, List.map_cons, List.map_map,
    Function.comp_def, map_range_last (switchRun s a) hs, List.append_assoc,
    List.cons_append, List.nil_append]

theorem switch_columns (hr : 2 ≤ r) (hs : 1 ≤ s) (a : Nat) :
    ((switchAdd r s a).map Prod.snd).Perm ((switchDelete r s a).map Prod.snd) := by
  have hb := start_bounds s
  have last : (r, a) = switchBase s a (r - switchStart s) := by
    unfold switchBase
    exact Prod.ext (by dsimp; omega) rfl
  rw [delete_snd]
  simp only [switchAdd, switchPoints, List.map_append, List.map_cons, List.map_map,
    Function.comp_def, map_range_first (switchRun s a) hs, List.cons_append, last]
  exact ((perm_range (switchBase s a) (r - switchStart s)).append_left _).trans
    List.perm_middle

/-- For s > 1 the first index occurs only above a. At s = 1 only the
second alternative occurs, with first index 1. -/
theorem switch_points_iff (hr : 2 ≤ r) (hs : 1 ≤ s) (a : Nat) (p : SwitchPoint) :
    p ∈ switchPoints r s a ↔
      (p.1 = 1 ∧ a < p.2 ∧ p.2 < a + s) ∨
      (switchStart s ≤ p.1 ∧ p.1 ≤ r ∧ p.2 = a) := by
  have hb := start_bounds s
  constructor
  · intro hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp hk
      simp only [switchRun]
      split <;> omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp hk
      right
      exact ⟨Nat.le_add_right _ _, Nat.add_le_of_le_sub' (Nat.le_trans hb.2 hr) hk', rfl⟩
  · rintro (h | h)
    · refine List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨p.2 - a, List.mem_range.mpr (by omega), ?_⟩))
      apply Prod.ext
      · simp only [switchRun]
        split <;> omega
      · dsimp [switchRun]
        omega
    · by_cases he : p.1 = switchStart s
      · refine List.mem_append.mpr (.inl (List.mem_map.mpr
          ⟨0, List.mem_range.mpr (by omega), ?_⟩))
        exact Prod.ext he.symm h.2.2.symm
      · refine List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨p.1 - switchStart s - 1, List.mem_range.mpr (by omega), ?_⟩))
        exact Prod.ext (by dsimp [switchBase]; omega) h.2.2.symm

theorem switch_points_nodup (r s a : Nat) : (switchPoints r s a).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range),
    List.pairwise_map.mpr (List.Pairwise.imp ?_ List.nodup_range), ?_⟩
  · intro i j hij he
    have h := congrArg Prod.snd he
    dsimp [switchRun] at h
    omega
  · intro i j hij he
    have h := congrArg Prod.fst he
    dsimp [switchBase] at h
    omega
  · intro p hp q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    intro he
    have h := congrArg Prod.fst he
    have hb := start_bounds s
    simp only [switchRun, switchBase] at h
    split at h <;> omega

theorem switch_point_bounds (hr : 2 ≤ r) (hs : 1 ≤ s) {p : SwitchPoint}
    (hp : p ∈ switchPoints r s a) : switchBounds r s a p := by
  have hb := start_bounds s
  unfold switchBounds
  rcases (switch_points_iff hr hs a p).mp hp with h | h <;> omega

theorem switch_delete_diagonal (hr : 2 ≤ r) (hs : 1 ≤ s) {e : SwitchCell}
    (he : e ∈ switchDelete r s a) : e.1 = e.2 ∧ switchBounds r s a e.1 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact ⟨rfl, switch_point_bounds hr hs hp⟩

theorem switch_add_bounds (hr : 2 ≤ r) (hs : 1 ≤ s) {e : SwitchCell}
    (he : e ∈ switchAdd r s a) : switchBounds r s a e.1 ∧ switchBounds r s a e.2 := by
  constructor
  · apply switch_point_bounds hr hs
    rw [← delete_fst, ← switch_rows r hs a]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · apply switch_point_bounds hr hs
    rw [← delete_snd, ← (switch_columns hr hs a).mem_iff]
    exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- Ordered, nonoverlapping intervals cannot use the same diagonal point. -/
theorem switch_points_disjoint (hr : 2 ≤ r) (hs : 1 ≤ s) {b : Nat} (hab : a + s ≤ b)
    {p : SwitchPoint} (hp : p ∈ switchPoints r s a) : p ∉ switchPoints r s b := by
  intro hq
  have lt := (switch_point_bounds hr hs hp).2.2.2
  have ge := (switch_point_bounds hr hs hq).2.2.1
  omega

private theorem run_zero (hr : 2 ≤ r) (s a k : Nat) :
    switchLabel r s (switchRun s a k).1 (switchRun s a (k + 1)).1 = 0 := by
  change switchLabel r s (switchRun s a k).1 1 = 0
  exact ite_eq_right (fun h => by omega)

private theorem base_zero (r s a k : Nat) :
    switchLabel r s (switchBase s a (k + 1)).1 (switchBase s a k).1 = 0 := by
  have hb := start_bounds s
  unfold switchLabel
  apply ite_eq_right
  simp only [switchBase]
  omega

private theorem wrap_label (hs : 1 ≤ s) (r a : Nat) :
    switchLabel r s (switchRun s a (s - 1)).1 r = s := by
  exact ite_eq_left ⟨run_last hs a, rfl⟩

theorem switch_add_supported (hr : 2 ≤ r) (hs : 1 ≤ s) {e : SwitchCell}
    (he : e ∈ switchAdd r s a) : switchSupported r s e := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    refine Or.inl ⟨?_, run_zero hr s a k⟩
    have hb := start_bounds s
    change (switchRun s a k).1 = 1 ∨ (switchRun s a k).1 = 2
    simp only [switchRun]
    split <;> omega
  · rcases List.mem_cons.mp h with heq | ht
    · subst e
      exact Or.inr ⟨run_last hs a, rfl, wrap_label hs r a⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
      exact Or.inl ⟨Or.inr rfl, base_zero r s a k⟩

/-- There is exactly one nonzero label, including when either list of zeros is empty. -/
theorem switch_add_labels (hr : 2 ≤ r) (hs : 1 ≤ s) (a : Nat) :
    (switchAdd r s a).map (fun e => switchLabel r s e.1.1 e.2.1) =
      List.replicate (s - 1) 0 ++ s :: List.replicate (r - switchStart s) 0 := by
  simp only [switchAdd, List.map_append, List.map_cons, List.map_map, Function.comp_def,
    run_zero hr, wrap_label hs, base_zero, List.map_const', List.length_range]

private theorem diagonal_symbol (hr : 2 ≤ r) (s : Nat) (p : SwitchPoint) :
    switchSymbol r s (p, p) = 2 * p.2 := by
  have hz : switchLabel r s p.1 p.1 = 0 := ite_eq_right (fun h => by omega)
  simp only [switchSymbol, hz]
  omega

private theorem run_symbol (hr : 2 ≤ r) (s a k : Nat) :
    switchSymbol r s (switchRun s a k, switchRun s a (k + 1)) = 2 * (a + k) + 1 := by
  simp only [switchSymbol, run_zero hr]
  dsimp [switchRun]
  omega

private theorem base_symbol (r s a k : Nat) :
    switchSymbol r s (switchBase s a (k + 1), switchBase s a k) = 2 * a := by
  simp only [switchSymbol, base_zero]
  dsimp [switchBase]
  omega

private theorem wrap_symbol (hs : 1 ≤ s) (r a : Nat) :
    switchSymbol r s (switchRun s a (s - 1), (r, a)) = 2 * (a + (s - 1)) + 1 := by
  simp only [switchSymbol, wrap_label hs]
  dsimp [switchRun]
  omega

private theorem delete_symbols (hr : 2 ≤ r) (s a : Nat) :
    (switchDelete r s a).map (switchSymbol r s) =
      (List.range s).map (fun k => 2 * (a + k)) ++ List.replicate (r - switchStart s) (2 * a) := by
  simp only [switchDelete, switchPoints, List.map_append, List.map_map, Function.comp_def,
    diagonal_symbol hr, switchRun, switchBase, List.map_const', List.length_range]

private theorem add_symbols (hr : 2 ≤ r) (hs : 1 ≤ s) (a : Nat) :
    (switchAdd r s a).map (switchSymbol r s) =
      (List.range s).map (fun k => 2 * (a + k) + 1) ++
      List.replicate (r - switchStart s) (2 * a) := by
  rw [map_range_last (fun k => 2 * (a + k) + 1) hs]
  simp only [switchAdd, List.map_append, List.map_cons, List.map_map, Function.comp_def,
    run_symbol hr, wrap_symbol hs, base_symbol, List.map_const', List.length_range,
    List.append_assoc, List.cons_append, List.nil_append]

/-- Exactly one even symbol changes in the unit step. -/
theorem switch_unit_symbols (hr : 2 ≤ r) (a : Nat) :
    (switchDelete r 1 a).map (switchSymbol r 1) = 2 * a :: List.replicate (r - 1) (2 * a) ∧
    (switchAdd r 1 a).map (switchSymbol r 1) = (2 * a + 1) :: List.replicate (r - 1) (2 * a) :=
  ⟨delete_symbols hr 1 a, add_symbols hr (s := 1) (by decide) a⟩

/-- The identical suffix consists of exactly r - 2 copies of the base even symbol.
The two prefixes are the s consecutive even and odd symbols of this interval. -/
theorem switch_larger_symbols (hr : 2 ≤ r) (hs : 2 ≤ s) (a : Nat) :
    (switchDelete r s a).map (switchSymbol r s) =
      (List.range s).map (fun k => 2 * (a + k)) ++ List.replicate (r - 2) (2 * a) ∧
    (switchAdd r s a).map (switchSymbol r s) =
      (List.range s).map (fun k => 2 * (a + k) + 1) ++ List.replicate (r - 2) (2 * a) := by
  have h : switchStart s = 2 := ite_eq_right (by omega)
  rw [delete_symbols hr, add_symbols hr (by omega), h]
  exact ⟨rfl, rfl⟩

/-- When a + s ≤ q / 2 these are already representatives below q. -/
theorem switch_symbol_bounds (hr : 2 ≤ r) (hs : 1 ≤ s) {e : SwitchCell}
    (he : e ∈ switchDelete r s a ∨ e ∈ switchAdd r s a) :
    2 * a ≤ switchSymbol r s e ∧ switchSymbol r s e < 2 * (a + s) := by
  rcases he with hd | ha
  · have h := List.mem_map_of_mem (f := switchSymbol r s) hd
    rw [delete_symbols hr] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, heq⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp hk
      omega
    · have := List.eq_of_mem_replicate h
      omega
  · have h := List.mem_map_of_mem (f := switchSymbol r s) ha
    rw [add_symbols hr hs] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, heq⟩ := List.mem_map.mp h
      have hk' := List.mem_range.mp hk
      omega
    · have := List.eq_of_mem_replicate h
      omega

end ReesPressure

#print axioms ReesPressure.switch_rows
#print axioms ReesPressure.switch_columns
#print axioms ReesPressure.switch_points_iff
#print axioms ReesPressure.switch_points_nodup
#print axioms ReesPressure.switch_point_bounds
#print axioms ReesPressure.switch_delete_diagonal
#print axioms ReesPressure.switch_add_bounds
#print axioms ReesPressure.switch_points_disjoint
#print axioms ReesPressure.switch_add_supported
#print axioms ReesPressure.switch_add_labels
#print axioms ReesPressure.switch_unit_symbols
#print axioms ReesPressure.switch_larger_symbols
#print axioms ReesPressure.switch_symbol_bounds

#print axioms ReesPressure.SwitchPoint
#print axioms ReesPressure.SwitchCell
#print axioms ReesPressure.switchStart
#print axioms ReesPressure.switchRun
#print axioms ReesPressure.switchBase
#print axioms ReesPressure.switchPoints
#print axioms ReesPressure.switchDelete
#print axioms ReesPressure.switchAdd
#print axioms ReesPressure.switchLabel
#print axioms ReesPressure.switchSymbol
#print axioms ReesPressure.switchSupported
#print axioms ReesPressure.switchBounds
