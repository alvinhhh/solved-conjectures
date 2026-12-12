import WheelReserve

/-! In a gap before the next pair there is at most one active class
at a unit increase. The period singled out by the next pair is live as
soon as its order is reached, even if it was absent at the start. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


variable {φ : ℝ} {X Y : ℕ}

theorem small_index (h : 5*(Y : ℝ) ≤ 2*mid j) : Y ≤ j := by
  by_contra! lt
  have g : (j : ℝ) + 1 ≤ Y := by exact_mod_cast (Nat.succ_le_of_lt lt)
  unfold mid at h
  linarith only [h,g,Nat.cast_nonneg (α:=ℝ) j]

theorem Prefix.gap (g : Prefix w n S H) (hp : 1 < φ) (he : φ^2 = φ+1)
    (pre : Previous S s y) (bd : X ≤ H)
    (skip : ∀ j, s ≤ j → j < X → ∀ u v, ¬ Pair w n S j u v)
    (selected : ∀ j, j < X → Y ≤ j → ∃ u ∈ live S j, u.1.1 = Y) :
    GapData φ (slope w n) (bill (entries S) charge) s X Y := by
  refine ⟨entries (past S s),entries (recent S s),?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ht,st⟩ := mem_filter.mp (mem_toList.mp ht)
    exact ⟨(g.family.ok t ht).basic.pos,st⟩
  · intro j hj
    obtain ⟨le,lt⟩ := mem_Ico.mp hj
    refine ⟨(partition S s j charge).le,?_⟩
    have dist : 5*(Y : ℝ) ≤ 2*mid j → ∃ u ∈ live S j, u.1.1 = Y :=
      fun h => selected j lt (small_index h)
    have hjH := lt.trans_le bd
    rcases le_or_gt 2 (slope w n j) with big|small
    · have cap := g.family.rank_bill j (mem_Ico.mpr ⟨Nat.zero_le _,
        Nat.lt_succ_of_le (hjH.le.trans g.bound)⟩)
      rw [count_live] at cap
      exact budget_many hp he pre le big cap dist
    · have few : (live S j).card ≤ 1 := by
        by_contra! two
        obtain ⟨u,v,a⟩ := multiple two small
        exact skip j le lt u v a
      exact budget_one hp he le (g.growth hjH) few dist

def Pending (w : ℕ → α) (n : ℕ) (S : Finset (Template α)) (s H i : ℕ) :=
  s ≤ i ∧ i < H ∧ ∃ u v, Pair w n S i u v

theorem Prefix.gaps (g : Prefix w n S H) (hp : 1 < φ) (he : φ^2 = φ+1)
    (pre : Previous S s y) :
    GapData φ (slope w n) (bill (entries S) charge) s H H ∨
    ∃ i u v, s ≤ i ∧ i < H ∧ Pair w n S i u v ∧
      GapData φ (slope w n) (bill (entries S) charge) s u.1.1 v.1.1 := by
  by_cases ex : ∃ i, Pending w n S s H i
  · right
    obtain ⟨lo,hi,u,v,a⟩ := Nat.find_spec ex
    obtain ⟨_,px,_⟩ := isLive.mp a.left
    obtain ⟨hv,_,ev⟩ := isLive.mp a.right
    refine ⟨Nat.find ex,u,v,lo,hi,a,g.gap hp he pre (px.trans hi.le) ?_ ?_⟩
    · intro j le lt t z h
      have below := lt.trans_le px
      exact Nat.find_min ex below ⟨le,below.trans hi,t,z,h⟩
    · intro j lt lv
      exact ⟨v,isLive.mpr ⟨hv,lv,(lt.trans_le px).trans ev⟩,rfl⟩
  · left
    exact g.gap hp he pre le_rfl
      (fun j le lt u v h => ex ⟨j,le,lt,u,v,h⟩)
      (fun _ lt le => (Nat.not_lt.mpr le lt).elim)

end RationalPower.Wheels

#print axioms RationalPower.Wheels.small_index
#print axioms RationalPower.Wheels.Prefix.gap
#print axioms RationalPower.Wheels.Pending
#print axioms RationalPower.Wheels.Prefix.gaps
