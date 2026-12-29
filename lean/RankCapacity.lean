import RankSlotBound
import RankMissing
import RankCost

/-! Losses caused by a single committee member. In ordinary columns
we only need the estimate when every B candidate in the column is absent. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open Finset RankCuts

variable {s : ℕ} {P : Poll s}

def Allowed (W : Finset (Name s)) : Zone → Prop
  | some (some i) => i ∈ unused category W
  | _ => True

theorem pool_dest {v : Voter s} (h : zone v = none) : dest v = v.1 := by
  rcases v with ⟨⟨j,b⟩,_| (⟨k,x⟩|z)⟩ <;> simp [zone, place] at h
  rfl

theorem pool_spot {v : Voter s} (h : zone v = none) : v.2 = none := by
  rcases v with ⟨⟨j,b⟩,_| (⟨k,x⟩|z)⟩ <;> simp [zone, place] at h
  rfl

theorem Layout.pool_next (h : Layout P) {d : ℕ} (hd : d ≤ finish s)
    (j : Row s) (T : Finset (Voter s))
    (ht : ∀ v ∈ T, zone v = none ∧ Top P v d (nextName j)) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv u hu
  obtain ⟨hvz,hvtop⟩ := ht v hv
  obtain ⟨huz,hutop⟩ := ht u hu
  have he (w : Voter s) (hw : zone w = none) (hw' : Top P w d (nextName j)) :
      j = w.1 := ((h.next (Nat.le_succ_of_le hd) w j).mp hw').1.trans (pool_dest hw)
  exact Prod.ext ((he v hvz hvtop).symm.trans (he u huz hutop))
    ((pool_spot hvz).trans (pool_spot huz).symm)

theorem Layout.test_bound (h : Layout P) {d : ℕ} (hd : d ≤ finish s)
    (t : Test s) (T : Finset (Voter s)) (g : Zone)
    (ht : ∀ v ∈ T, zone v = g ∧ Top P v d (testName t)) :
    T.card ≤ cap s t.1 g := by
  refine (card_le_card ?_).trans (fans_card t g)
  intro v hv
  obtain ⟨hz,hv'⟩ := ht v hv
  rw [← hz]
  exact ((h.probe (Nat.le_succ_of_le hd) v t).mp hv').1

theorem Layout.pad_bound (h : Layout P) {d : ℕ} (hd : d ≤ finish s)
    (u : Voter s) (i : Fin (finish s + 1)) (T : Finset (Voter s))
    (ht : ∀ v ∈ T, Top P v d (.inr (u,i))) : T.card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  have ho := h.pad_owner (Nat.le_succ_of_le hd)
  exact (ho v u i (ht v hv)).symm.trans (ho w u i (ht w hw))

private theorem cap_le {W : Finset (Name s)} {t : Test s} (hc : testName t ∈ W)
    {g : Zone} (hg : Allowed W g) {r : Cut} (hr : stage (side t.1) ≤ stage r) :
    cap s t.1 g ≤ cost s r g (category (testName t)) := by
  rcases t with ⟨i|(_|_),a⟩
  · rcases g with _ | (_ | j)
    · exact le_rfl
    · exact le_rfl
    · have hne : j ≠ i := by
        rintro rfl
        exact unused_no_b (W := W) (i := j) hg hc rfl
      simp [cap, hne, category, testName, family, cost]
  all_goals
    rcases g with _ | (_ | j) <;> cases r <;>
      simp [cap, side, special, category, testName, family, cost, stage] at hr ⊢

/-- It is enough to charge voters in the pool and in missing rows. -/
theorem Layout.capacity (h : Layout P) (hs : 1 ≤ s)
    {W : Finset (Name s)} (r : Cut) {g : Zone} (hg : Allowed W g)
    {c : Name s} (hc : c ∈ W) (T : Finset (Voter s))
    (ht : ∀ v ∈ T, zone v = g ∧ (g = none ∨ v.1 ∈ missing W) ∧
      Top P v (limit s r) c) : T.card ≤ cost s r g (category c) := by
  have hd := limit_le s r
  by_cases hn : T.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨hz,hm,ha⟩ := ht v hv
    rcases c with (j | (j | t)) | ⟨u,i⟩
    · obtain ⟨hrow,hpos⟩ := (h.row (Nat.le_succ_of_le hd) v j).mp ha
      rcases hm with hp | hmiss
      · simp [rowPos, hz, hp, Nat.not_lt.mpr hd] at hpos
      · exact ((mem_filter.mp hmiss).2 (hrow ▸ hc)).elim
    · obtain ⟨hj,hpos⟩ := (h.next (Nat.le_succ_of_le hd) v j).mp ha
      rcases g with _ | (_ | k)
      · exact (h.pool_next hd j T fun w hw => ⟨(ht w hw).1, (ht w hw).2.2⟩).trans
          (show 1 ≤ 29*s by omega)
      · simp [nextPos, hz, Nat.not_lt.mpr hd] at hpos
      · apply False.elim
        apply unused_no_b (W := W) (i := k) hg hc
        change Family.B j.1 = Family.B k
        rw [hj, ordinary_dest v k hz]
    · have hz' := (h.test_cut t v r).mp ha
      exact (h.test_bound hd t T g fun w hw => ⟨(ht w hw).1, (ht w hw).2.2⟩).trans
        (cap_le (W := W) (t := t) hc hg hz'.2)
    · have hp := h.pad_bound hd u i T fun w hw => (ht w hw).2.2
      cases g <;> simp only [category, cost] <;> omega
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

end RankElection
