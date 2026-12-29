import TrapBundle
import TrapLoad
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace RootGame
open Finset
set_option maxHeartbeats 900000

variable {V : Type*} {g : V → V → Prop} {w : V → ℝ} {x y : V}
  {A B C D P Q W R : Finset V}

structure Arm (g : V → V → Prop) (A : Finset V) (x : V) : Prop where
  root : x ∈ A
  connected : Joined g A
  exit : ∀ i ∈ A, ∀ j, g i j → j ∈ A ∨ i = x

/-- Blocks and paths need only supply these elementary incidence properties. -/
structure Road (g : V → V → Prop) (A B D : Finset V) (x u v : V)
    (P Q W : Finset V) : Prop where
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  jp : Joined g P
  jq : Joined g Q
  jw : Joined g W
  xp : x ∈ P
  xq : x ∈ Q
  up : u ∈ P
  uw : u ∈ W
  vq : v ∈ Q
  vw : v ∈ W
  ax : ∀ i ∈ A, i ∈ P ∨ i ∈ Q → i = x
  bu : ∀ i ∈ B, i ∈ P ∨ i ∈ W → i = u
  dv : ∀ i ∈ D, i ∈ Q ∨ i ∈ W → i = v
  aw : Disjoint A W
  bq : Disjoint B Q
  dp : Disjoint D P
  triple : ∀ i ∈ P, i ∈ Q → i ∉ W

variable {u v : V}
theorem Road.next (h : Road g A B D x u v P Q W) :
    Road g B D A u v x W P Q :=
  ⟨h.bd, h.ab.symm, h.ad.symm, h.jw, h.jp, h.jq, h.uw, h.up, h.vw, h.vq, h.xp, h.xq,
   fun i hi hh ↦ h.bu i hi hh.symm, fun i hi hh ↦ h.dv i hi hh.symm,
   h.ax, h.bq, h.dp, h.aw, fun i iw ip iq ↦ h.triple i ip iq iw⟩

variable [DecidableEq V]

theorem glue (ha : Joined g A) (hb : Joined g B) (xa : x ∈ A) (xb : x ∈ B) :
    Joined g (A ∪ B) := by
  intro p step i hi pi j hj
  have l : ∀ k ∈ A, p k → ∀ t ∈ A, p t :=
    ha p (fun k hk t ht ↦ step k (mem_union_left B hk) t (mem_union_left B ht))
  have r : ∀ k ∈ B, p k → ∀ t ∈ B, p t :=
    hb p (fun k hk t ht ↦ step k (mem_union_right A hk) t (mem_union_right A ht))
  have px : p x := (mem_union.mp hi).elim (fun h ↦ l i h pi x xa) (fun h ↦ r i h pi x xb)
  exact (mem_union.mp hj).elim (l x xa px j) (r x xb px j)

theorem join_side (hp : Joined g (insert y R)) (hy : y ∈ A)
    (ha : Joined g A) (hx : x ∈ A) (hj : Joined g P) (hx' : x ∈ P)
    (hu : u ∈ P) (hb : Arm g B u) : Joined g (R ∪ A ∪ P ∪ B) := by
  have l := glue hp ha (mem_insert_self _ _) hy
  rw [insert_union, insert_eq_of_mem (mem_union_right R hy)] at l
  exact glue (glue l hj (mem_union_right R hx) hx') hb.connected (mem_union_right _ hu) hb.root

def mark (x : V) (A : Finset V) : ℝ := if x ∈ A then 1 else 0

theorem mark_bounds (x : V) (A : Finset V) : 0 ≤ mark x A ∧ mark x A ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem hit {t : V} (h : t ∈ A) : mark t A = 1 := by simp [mark, h]
theorem miss {t : V} (h : t ∉ A) : mark t A = 0 := by simp [mark, h]

/-- The graph attack returns four connected sets and a lottery on them. -/
def FourAttack (g : V → V → Prop) (w : V → ℝ) : Prop :=
  ∃ (S : Fin 4 → Finset V) (p : Fin 4 → ℝ),
    (∀ i, Joined g (S i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ t, ∑ i, mark t (S i) ≤ 2 ∧
        (84 / 125 : ℝ) ≤ ∑ i, p i * mass w (S i) * (1 - mark t (S i))

theorem collision (h : Road g A B D x u v P Q W)
    (ca : C ⊆ A) (nc : x ∉ C) (rc : R ⊆ C) (t : V) :
    mark t C + mark t (R ∪ (A \ C) ∪ P ∪ B) +
      mark t ((C \ R) ∪ (A \ C) ∪ Q ∪ D) + mark t (B ∪ W ∪ D) ≤ 2 := by
  have bound (X : Finset V) := (mark_bounds t X).2
  have m (X Y Z : Finset V) (hx : t ∉ X) :
      mark t X + mark t Y + mark t Z ≤ 2 := by
    rw [miss hx]
    linarith only [bound Y, bound Z]
  by_cases hc : t ∈ C
  · have ha := ca hc
    have ne : t ≠ x := fun e ↦ nc (e ▸ hc)
    have np : t ∉ P := fun e ↦ ne (h.ax t ha (.inl e))
    have nq : t ∉ Q := fun e ↦ ne (h.ax t ha (.inr e))
    have nb := disjoint_left.mp h.ab ha
    have nd := disjoint_left.mp h.ad ha
    have nw := disjoint_left.mp h.aw ha
    by_cases hr : t ∈ R <;> norm_num [mark, hc, hr, np, nq, nb, nd, nw]
  rw [miss hc, zero_add]
  by_cases ha : t ∈ A
  · have nw : t ∉ B ∪ W ∪ D := by
      simp [disjoint_left.mp h.ab ha, disjoint_left.mp h.ad ha, disjoint_left.mp h.aw ha]
    rw [miss nw]
    linarith only [bound (R ∪ (A \ C) ∪ P ∪ B), bound ((C \ R) ∪ (A \ C) ∪ Q ∪ D)]
  have nr : t ∉ R := fun q ↦ hc (rc q)
  by_cases hb : t ∈ B
  · have nt : t ∉ (C \ R) ∪ (A \ C) ∪ Q ∪ D := by
      simp [hc, ha, disjoint_left.mp h.bq hb, disjoint_left.mp h.bd hb]
    rw [miss nt]
    linarith only [bound (R ∪ (A \ C) ∪ P ∪ B), bound (B ∪ W ∪ D)]
  by_cases hd : t ∈ D
  · exact m _ _ _ (by simp [nr, ha, hb, disjoint_left.mp h.dp hd])
  by_cases hp : t ∈ P
  · by_cases hq : t ∈ Q
    · have nw : t ∉ B ∪ W ∪ D := by simp [hb, hd, h.triple t hp hq]
      rw [miss nw]
      linarith only [bound (R ∪ (A \ C) ∪ P ∪ B), bound ((C \ R) ∪ (A \ C) ∪ Q ∪ D)]
    · have nt : t ∉ (C \ R) ∪ (A \ C) ∪ Q ∪ D := by simp [hc, ha, hq, hd]
      rw [miss nt]
      linarith only [bound (R ∪ (A \ C) ∪ P ∪ B), bound (B ∪ W ∪ D)]
  · exact m _ _ _ (by simp [nr, ha, hp, hb])

theorem side_mass (hw : ∀ t, 0 ≤ w t) (ha : Disjoint A B) (ra : R ⊆ A) :
    mass w B + mass w R ≤ mass w (R ∪ (A \ C) ∪ P ∪ B) := by
  have dis : Disjoint R B := disjoint_left.mpr fun _ r ↦ disjoint_left.mp ha (ra r)
  rw [add_comm, ← grow_mass w dis]
  apply mono_mass hw
  exact union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
    subset_union_right

theorem attack (hw : ∀ t, 0 ≤ w t) (h : Road g A B D x u v P Q W)
    (a : Arm g A x) (b : Arm g B u) (d : Arm g D v)
    (mb : 247 / 250 ≤ mass w B) (md : 247 / 250 ≤ mass w D)
    (split : Fork g w A x y C R) : FourAttack g w := by
  obtain ⟨⟨ya, ca, nc, ny, jc, _, big⟩, ja, ⟨rc, jr, jt⟩, lr, ur, _⟩ := split
  let S : Fin 4 → Finset V := ![C, R ∪ (A \ C) ∪ P ∪ B,
    (C \ R) ∪ (A \ C) ∪ Q ∪ D, B ∪ W ∪ D]
  have yh := mem_sdiff.mpr ⟨ya, ny⟩
  have xh := mem_sdiff.mpr ⟨a.root, nc⟩
  have j : ∀ i, Joined g (S i) := by
    intro i
    fin_cases i
    · exact jc
    · exact join_side jr yh ja xh h.jp h.xp h.up b
    · exact join_side jt yh ja xh h.jq h.xq h.vq d
    · exact glue (glue b.connected h.jw b.root h.uw) d.connected (mem_union_right B h.vw) d.root
  have h1 : 247 / 250 + mass w R ≤ mass w (S 1) :=
    le_trans (add_le_add mb le_rfl) (side_mass (C := C) (P := P) hw h.ab (rc.trans ca))
  have h2 : 247 / 250 + (97 / 100 - mass w R) ≤ mass w (S 2) := by
    refine le_trans ?_ (side_mass (C := C) (P := Q) (R := C \ R) hw h.ad
      (fun _ h' ↦ ca (mem_sdiff.mp h').1))
    linarith [split_mass w rc]
  have h3 : 2 * (247 / 250) ≤ mass w (S 3) := by
    have sub : B ∪ D ⊆ S 3 :=
      union_subset (subset_union_left.trans subset_union_left) subset_union_right
    have low := mono_mass hw sub
    rw [grow_mass w h.bd] at low
    linarith
  obtain ⟨p, hp, one, prize⟩ := four (fun i ↦ mass w (S i)) (mass w R) lr ur big.le h1 h2 h3
  refine ⟨S, p, j, hp, one, ?_⟩
  intro t
  have load : ∑ i, mark t (S i) ≤ 2 := by
    rw [Fin.sum_univ_four]
    exact collision h ca nc rc t
  exact ⟨load, prize (fun i ↦ mark t (S i)) (fun i ↦ (mark_bounds t (S i)).1) load⟩

end RootGame
end
