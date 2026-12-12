import WheelPair

/-! After a complete stage, at most the two preceding classes can have
period below the new cut. Among the other classes only one can have
period less than that cut plus the preceding smaller period. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


def past (S : Finset (Template α)) (s : ℕ) := S.filter (fun u => u.1.1 < s)
def recent (S : Finset (Template α)) (s : ℕ) := S.filter (fun u => s ≤ u.1.1)

omit [LinearOrder α] in
theorem was : t ∈ live (past S s) j ↔ t ∈ live S j ∧ t.1.1 < s := by
  simp only [isLive,past,mem_filter]
  tauto

omit [LinearOrder α] in
theorem now : t ∈ live (recent S s) j ↔ t ∈ live S j ∧ s ≤ t.1.1 := by
  simp only [isLive,recent,mem_filter]
  tauto

structure Previous (S : Finset (Template α)) (s y : ℕ) : Prop where
  base : y ≤ s
  cut : s = 0 ∨ 2 ≤ s
  cap : ∀ j, s ≤ j → (live (past S s) j).card ≤ 2
  old : ∀ j, s ≤ j → ∀ t ∈ live (past S s) j, y ≤ t.1.1 ∧ t.1.1+y ≤ s
  total : ∀ j, s ≤ j → ∀ u ∈ live (past S s) j, ∀ v ∈ live (past S s) j,
    u ≠ v → u.1.1+v.1.1 = s
  extra : ∀ j, s ≤ j → ∀ u ∈ live (recent S s) j, ∀ v ∈ live (recent S s) j,
    u ≠ v → v.1.1 ≤ u.1.1 → s+y ≤ u.1.1

omit [LinearOrder α] in
theorem first (S : Finset (Template α)) : Previous S 0 0 := by
  have e : ∀ j, live (past S 0) j = ∅ := fun _ =>
    eq_empty_of_forall_notMem fun _ h => Nat.not_lt_zero _ (was.mp h).2
  refine ⟨le_rfl,Or.inl rfl,?_,?_,?_,?_⟩
  · simp [e]
  · simp [e]
  · simp [e]
  · intros; exact Nat.zero_le _

theorem Pair.previous (a : Pair w n S i u v) (h : Family w n S)
    (lt : i < u.1.1+v.1.1) : Previous S (u.1.1+v.1.1) v.1.1 := by
  have up := (h.ok _ (isLive.mp a.left).1).basic.pos
  have vp := (h.ok _ (isLive.mp a.right).1).basic.pos
  have ord := a.ord
  let k := u.1.1+v.1.1
  have old (j : ℕ) (le : k ≤ j) (t : Template α) (ht : t ∈ live (past S k) j) :
      t = u ∨ t = v := by
    by_contra! ne
    obtain ⟨ht,small⟩ := was.mp ht
    obtain ⟨ht,_,et⟩ := isLive.mp ht
    exact Nat.not_lt.mpr (a.restrict h ht ((lt.le.trans le).trans_lt et)
      ne.1.symm ne.2.symm).2.1 small
  refine ⟨by omega,Or.inr (by omega),?_,?_,?_,?_⟩
  · intro j le
    have sub : live (past S k) j ⊆ {u,v} :=
      fun t ht => mem_insert.mpr ((old _ le _ ht).imp_right mem_singleton.mpr)
    have b := card_le_card sub
    rw [card_pair a.ne] at b
    exact b
  · intro j le t ht
    rcases old _ le _ ht with rfl|rfl <;> omega
  · intro j le z hz t ht ne
    rcases old _ le _ hz with h1|h1 <;> rcases old _ le _ ht with h2|h2 <;>
      rw [h1,h2] at ne ⊢ <;> first | exact (ne rfl).elim | omega
  · intro j le z hz t ht ne ord'
    obtain ⟨hz,sz⟩ := now.mp hz
    obtain ⟨ht,st⟩ := now.mp ht
    obtain ⟨hz,_,ez⟩ := isLive.mp hz
    obtain ⟨ht,_,et⟩ := isLive.mp ht
    by_contra! small
    have restr := (a.restrict h ht ((lt.le.trans le).trans_lt et)
      (by intro e; rw [← e] at st; omega) (by intro e; rw [← e] at st; omega)).2.2
    have big := restr (by omega) _ hz ((lt.le.trans le).trans_lt ez)
      (by intro e; rw [← e] at sz; omega) (by intro e; rw [← e] at sz; omega) ne.symm
    omega

theorem Prefix.next (g : Prefix w n S H) (a : Pair w n S i u v)
    (pre : Previous S s y) (lo : s ≤ i) (hi : i < H) :
    s ≤ u.1.1 ∧ y ≤ v.1.1 ∧ (v.1.1+y ≤ s ∨ s+y ≤ u.1.1) := by
  have ord := a.ord
  have su : s ≤ u.1.1 := by
    by_contra! lt
    have eq := pre.total i lo _ (was.mpr ⟨a.left,lt⟩) _
      (was.mpr ⟨a.right,ord.trans_lt lt⟩) a.ne
    have b := g.below hi a
    omega
  refine ⟨su,?_⟩
  rcases lt_or_ge v.1.1 s with lt|ge
  · have o := pre.old i lo _ (was.mpr ⟨a.right,lt⟩)
    exact ⟨o.1,Or.inl o.2⟩
  · have ext := pre.extra i lo _ (now.mpr ⟨a.left,su⟩) _ (now.mpr ⟨a.right,ge⟩) a.ne ord
    exact ⟨pre.base.trans ge,Or.inr ext⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.past
#print axioms RationalPower.Wheels.recent
#print axioms RationalPower.Wheels.was
#print axioms RationalPower.Wheels.now
#print axioms RationalPower.Wheels.Previous
#print axioms RationalPower.Wheels.first
#print axioms RationalPower.Wheels.Pair.previous
#print axioms RationalPower.Wheels.Prefix.next
