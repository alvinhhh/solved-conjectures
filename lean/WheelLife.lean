import WheelStop

/-! A class can remain active only until the suffix budget runs out.
For two already active classes we add their remaining lifetimes. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


omit [LinearOrder α] in
theorem suffix_sum (j n : ℕ) (S : Finset (Template α)) (hn : ∀ u ∈ S, u.1.2 ≤ n) :
    isum j (n+1) (active (entries S)) =
      ∑ u ∈ S, ((u.1.2 - max u.1.1 j : ℕ) : ℝ) := by
  simp only [isum,active,tally,live,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have le := hn _ hu
  rw [← sum_filter]
  have eq : (Ico j (n+1)).filter (fun k => u.1.1 ≤ k ∧ k < u.1.2) =
      Ico (max u.1.1 j) u.1.2 := by
    ext k
    simp only [mem_filter,mem_Ico,max_le_iff]
    omega
  rw [eq]
  simp

theorem Prefix.lifetime (g : Prefix w n S H) (ha : A + (Fac w n H).card = n+1)
    (hu : u ∈ S) (lt : H < u.1.2) : u.1.2 ≤ A := by
  have gu := g.family.ok _ hu
  have l : max u.1.1 H < u.1.2 := max_lt gu.start lt
  have h := (g.tail ha).2 (max u.1.1 H) (mem_Icc.mpr
    ⟨le_max_right _ _,(l.le.trans gu.bound).trans (Nat.le_succ _)⟩)
  rw [suffix_sum _ _ _ (fun t ht => (g.family.ok _ ht).bound)] at h
  have sub := single_le_sum (f:=fun z : Template α =>
    ((z.1.2 - max z.1.1 (max u.1.1 H) : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) hu
  have z := Nat.cast_le (α:=ℝ) |>.mp (sub.trans h)
  omega

theorem Prefix.two_lives (g : Prefix w n S H) (ha : A + (Fac w n H).card = n+1)
    (hu : u ∈ live S H) (hv : v ∈ live S H) (ne : u ≠ v) :
    u.1.2 + v.1.2 ≤ A + H := by
  obtain ⟨hu,pu,eu⟩ := isLive.mp hu
  obtain ⟨hv,pv,ev⟩ := isLive.mp hv
  have hh := (g.tail ha).1
  have h := (g.tail ha).2 H (mem_Icc.mpr ⟨le_rfl,g.bound.trans (Nat.le_succ _)⟩)
  rw [suffix_sum _ _ _ (fun t ht => (g.family.ok _ ht).bound)] at h
  have sub : ({u,v} : Finset (Template α)) ⊆ S := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hu
    · rw [mem_singleton.mp ht]
      exact hv
  have z := (sum_le_sum_of_subset_of_nonneg (f:=fun z : Template α =>
    ((z.1.2 - max z.1.1 H : ℕ) : ℝ)) sub (fun _ _ _ => Nat.cast_nonneg _)).trans h
  rw [sum_pair ne,← Nat.cast_add,Nat.cast_le] at z
  omega

end RationalPower.Wheels

#print axioms RationalPower.Wheels.suffix_sum
#print axioms RationalPower.Wheels.Prefix.lifetime
#print axioms RationalPower.Wheels.Prefix.two_lives
