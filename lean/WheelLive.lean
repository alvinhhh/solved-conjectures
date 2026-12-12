import WheelTable
import WheelShort
import PowerProfile
import PowerEnding
import PowerSchedule

/-! Active periods are charged once per shift class, including when several
classes have the same period and ending index. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


def live (S : Finset (Template α)) (j : ℕ) : Finset (Template α) :=
  S.filter fun u => u.1.1 ≤ j ∧ j < u.1.2

def entries (S : Finset (Template α)) := S.toList.map Prod.fst

omit [LinearOrder α] in
theorem isLive : u ∈ live S j ↔ u ∈ S ∧ u.1.1 ≤ j ∧ j < u.1.2 := mem_filter

omit [LinearOrder α] in
theorem tally (S : Finset (Template α)) (f : ℕ → ℕ → ℝ) (j : ℕ) :
    bill (entries S) f j = ∑ u ∈ live S j, f j u.1.1 := by
  rw [entries,bill,List.map_map,sum_map_toList,live,sum_filter]
  rfl

omit [LinearOrder α] in
theorem count_live (S : Finset (Template α)) (j : ℕ) :
    active (entries S) j = ((live S j).card : ℝ) := by
  simp [active,tally]

theorem Family.rank (h : Family w n S) (hj : j ≤ n) :
    (Fac w n j).card + (live S j).card ≤ (Fac w n (j+1)).card + 1 := by
  apply active_rank w n j hj (live S j) (fun u => u.1.1) Prod.snd
  · exact fun u hu => (h.ok _ (isLive.mp hu).1).basic.primitive
  · exact fun u hu v hv => h.diff _ (isLive.mp hu).1 _ (isLive.mp hv).1
  · exact fun u hu => (h.ok _ (isLive.mp hu).1).visible _ (isLive.mp hu).2.2
  · exact fun u hu => (isLive.mp hu).2.1

theorem Family.rank_bill (h : Family w n S) (j : ℕ) (hj : j ∈ Ico 0 (n+1)) :
    active (entries S) j ≤ 1 + slope w n j := by
  have hh := h.rank (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
  have hc : ((Fac w n j).card : ℝ) + (live S j).card ≤ (Fac w n (j+1)).card + 1 := by
    exact_mod_cast hh
  rw [count_live,slope]
  linarith only [hc]

theorem Family.vanish (h : Family w n S) (i : ℕ) (hi : i ∈ Ico H (n+1))
    (neg : slope w n i < 0) (j : ℕ) (hj : j ∈ Ico i (n+1)) :
    active (entries S) j = 0 := by
  have em : live S j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hu,_,hu'⟩ := isLive.mp hu
    have gu := h.ok _ hu
    have le := visible_size (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
      gu.basic.pos gu.basic.per (gu.visible i ((mem_Ico.mp hj).1.trans_lt hu'))
    exact (not_lt.mpr (sub_nonneg.mpr (Nat.cast_le.mpr le))) neg
  rw [count_live,em,card_empty,Nat.cast_zero]

theorem network (w : ℕ → α) (h : j ≤ n) :
    Network j (Fac w n j) (Fac w n (j+1)) := by
  obtain ⟨a,b,_⟩ := graph w n j h
  exact ⟨a,b⟩

theorem Family.route (h : Family w n S) (hu : u ∈ S) (lt : j < u.1.2) :
    Route j (Fac w n (j+1)) u.2 u.1.1 :=
  ⟨(h.ok u hu).basic,(h.ok u hu).visible j lt⟩

structure Pair (w : ℕ → α) (n : ℕ) (S : Finset (Template α))
    (j : ℕ) (u v : Template α) : Prop where
  small : (Fac w n (j+1)).card ≤ (Fac w n j).card+1
  left : u ∈ live S j
  right : v ∈ live S j
  ne : u ≠ v
  ord : v.1.1 ≤ u.1.1

theorem Pair.restrict (a : Pair w n S j u v) (h : Family w n S)
    (hz : z ∈ S) (lt : j < z.1.2) (uz : u ≠ z) (vz : v ≠ z) :
    j < u.1.1+v.1.1 ∧ u.1.1+v.1.1 ≤ z.1.1 ∧
    (z.1.1 < u.1.1+v.1.1+v.1.1 → ∀ t ∈ S, j < t.1.2 → u ≠ t → v ≠ t → z ≠ t →
      u.1.1+v.1.1+v.1.1 ≤ t.1.1) := by
  obtain ⟨hu,sx,ex⟩ := isLive.mp a.left
  obtain ⟨hv,_,ey⟩ := isLive.mp a.right
  have g := network w (ex.le.trans (h.ok u hu).bound)
  obtain ⟨e,f,c⟩ := g.visibility a.small (h.route hu ex) (h.route hv ey)
    (h.diff _ hu _ hv a.ne) a.ord sx (h.route hz lt) (h.diff _ hu _ hz uz) (h.diff _ hv _ hz vz)
  exact ⟨e,f,fun ls t ht et ut vt zt => c ls (h.route ht et)
    (h.diff _ hu _ ht ut) (h.diff _ hv _ ht vt) (h.diff _ hz _ ht zt)⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.live
#print axioms RationalPower.Wheels.entries
#print axioms RationalPower.Wheels.isLive
#print axioms RationalPower.Wheels.tally
#print axioms RationalPower.Wheels.count_live
#print axioms RationalPower.Wheels.Family.rank
#print axioms RationalPower.Wheels.Family.rank_bill
#print axioms RationalPower.Wheels.Family.vanish
#print axioms RationalPower.Wheels.network
#print axioms RationalPower.Wheels.Family.route
#print axioms RationalPower.Wheels.Pair
#print axioms RationalPower.Wheels.Pair.restrict
