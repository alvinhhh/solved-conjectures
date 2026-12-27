import SevenBlocks

/-! The conditional row moments determine every positive mass in the drawn
case. For omitted triples they determine just the mass of the isolated triple. -/

namespace SevenCoupons
noncomputable section
open Finset

def OmitForm (p : Law) : Prop :=
  ∃ x, Isolated p x ∧ p x = 1 / 2

def DrawForm (p : Law) : Prop :=
  ∃ x, Isolated p x ∧ p x = 1 / 3 ∧ ∀ y, 0 < p y → y ≠ x → p y = 1 / 6

theorem apart_of_isolated (p : Law) (hp : Distribution p) (x : Triple)
    (hi : Isolated p x) : avg p (apart x) = 1 - p x := by
  have h : avg p (apart x) = avg p (fun y => 1 - mass x y) := by
    apply avg_active _ _ _ hp
    intro y hy
    by_cases ha : y = x
    · subst y
      simp [apart, meet_self, mass]
    · simp [apart, hi _ hy ha, mass, Ne.symm ha]
  rw [h, avg_sub, avg_const p hp.total, avg_mass]

theorem apart_of_neighbor (p : Law) (hp : Distribution p) (x y : Triple)
    (hi : Isolated p x) (hy : 0 < p y) (hne : y ≠ x) :
    avg p (apart y) = p x := by
  have hd := hi y hy hne
  rw [← avg_mass p x]
  apply avg_active _ _ _ hp
  intro z hz
  by_cases h : z = x
  · subst z
    simp [apart, mass, meet_comm y x, hd]
  · have hb := complement_meet x y z hd (hi z hz h)
    have hn : meet y z ≠ 0 := by omega
    simp [apart, mass, hn, Ne.symm h]

theorem balanced_isolated (p : Law) (hp : Distribution p) (hs : NoSingle p)
    (ha : ∀ x, 0 < p x → 0 < avg p (apart x)) :
    ∃ x, 0 < p x ∧ Isolated p x := by
  obtain ⟨x,hx,_⟩ := avg_exists p (fun _ => 1) hp (by rw [avg_const p hp.total]; norm_num)
  obtain ⟨y,hy,hh⟩ := avg_exists p (apart x) hp (ha x hx)
  have hd : meet x y = 0 := by
    by_contra h
    simp [apart,h] at hh
  rcases isolate p hs x y hx hy hd with h|h
  · exact ⟨x,hx,h⟩
  · exact ⟨y,hy,h⟩

theorem feature_pairs (x y : Triple) (h : meet x y ≠ 1) :
    feature eta x y = 1 - 2 * apart x y ∧
    feature alpha x y = 18 * mass x y - 9 * apart x y := by
  have hd := meet_le x y
  have hb := full_meet x y
  rcases show meet x y = 0 ∨ meet x y = 2 ∨ meet x y = 3 by omega with hh|hh|hh
  · have hn : x ≠ y := fun he => by rw [← hb] at he; omega
    norm_num [feature, apart, mass, hh, eta, alpha, hn]
  · have hn : x ≠ y := fun he => by rw [← hb] at he; omega
    norm_num [feature, apart, mass, hh, eta, alpha, hn]
  · have he := hb.mp hh
    subst y
    norm_num [feature, apart, mass, meet_self, eta, alpha]

theorem omit_necessary (p : Law) (hp : Distribution p) (he : cube p omitted = 3 / 4) :
    OmitForm p := by
  have hs := omit_no_single p hp he
  have ha : ∀ x, 0 < p x → avg p (apart x) = 1 / 2 := by
    intro x hx
    have h := avg_active p (feature eta x) (fun y => 1 - 2 * apart x y) hp
      (fun y hy => (feature_pairs _ _ (hs x y hx hy)).1)
    rw [((equality_omit p hp he).2 x hx).1, avg_sub, avg_scale, avg_const p hp.total] at h
    linarith
  obtain ⟨x,hx,hi⟩ := balanced_isolated p hp hs (by
    intro x hx; rw [ha x hx]; norm_num)
  exact ⟨x,hi,by linarith only [ha x hx, apart_of_isolated p hp x hi]⟩

theorem draw_necessary (p : Law) (hp : Distribution p) (he : cube p drawn = 1 / 3) :
    DrawForm p := by
  have hs := draw_no_single p hp he
  have ha : ∀ x, 0 < p x → avg p (apart x) = 2 * p x := by
    intro x hx
    have h := avg_active p (feature alpha x) (fun y => 18 * mass x y - 9 * apart x y)
      hp (fun y hy => (feature_pairs _ _ (hs x y hx hy)).2)
    rw [(equality_draw p hp he).2 x hx, avg_sub, avg_scale, avg_scale, avg_mass] at h
    linarith
  obtain ⟨x,hx,hi⟩ := balanced_isolated p hp hs (by
    intro x hx; rw [ha x hx]; exact mul_pos (by norm_num) hx)
  have hpx : p x = 1 / 3 := by linarith only [ha x hx, apart_of_isolated p hp x hi]
  refine ⟨x,hi,hpx,?_⟩
  intro y hy hne
  linarith only [ha y hy, hpx, apart_of_neighbor p hp x y hi hy hne]

end
end SevenCoupons
