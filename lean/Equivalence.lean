import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine rank under coordinate equivalences for Krotov's Corollary 1

Theorem 1 and Proposition 1 of arXiv:2207.00105v2 give the code in Corollary 1.
We answer Remark 1 for that family, for every choice of column representatives.
Three disjoint sets of columns spanning the X-space give the additive factorization.
The affine argument takes values in the quotient by the direction of the affine span.
-/

noncomputable section
open Classical Module

namespace Krotov

variable {m : ℕ} {F : Type*} [Field F]

abbrev Vec (F : Type*) (m : ℕ) := Fin m → F
abbrev Space (F : Type*) (m : ℕ) := Vec F m × Vec F m

def nx (i : Fin m) : Fin m :=
  ⟨if i.val + 1 < m then i.val + 1 else 0, by split <;> omega⟩

def pr (i : Fin m) : Fin m :=
  ⟨if i.val = 0 then m - 1 else i.val - 1, by split <;> omega⟩

@[simp] lemma pr_nx (i : Fin m) : pr (nx i) = i := by
  apply Fin.ext
  by_cases h : i.val + 1 < m
  · simp [pr, nx, h]
  · simp [pr, nx, h]
    omega

lemma nx_inj : Function.Injective (nx (m := m)) :=
  Function.LeftInverse.injective pr_nx

lemma nx_ne (hm : 3 ≤ m) (i : Fin m) : nx i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nx] at this
  split_ifs at this <;> omega

lemma nx_nx_ne (hm : 3 ≤ m) (i : Fin m) : nx (nx i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nx] at this
  split_ifs at this <;> omega

/-- The switched strip with direction i and nonzero next coordinate. -/
def Strip (x : Vec F m) (i : Fin m) : Prop :=
  x (nx i) ≠ 0 ∧ ∀ j, j ≠ i → j ≠ nx i → x j = 0

lemma strip_unique (hm : 3 ≤ m) {x : Vec F m} {i j : Fin m}
    (hi : Strip x i) (hj : Strip x j) : i = j := by
  by_contra hij
  have h : nx i = j := by
    by_contra h
    exact hi.1 (hj.2 _ h (nx_inj.ne hij))
  subst j
  exact hj.1 (hi.2 _ (nx_nx_ne hm i) (nx_ne hm (nx i)))

def g (x : Vec F m) : Vec F m :=
  fun i => if Strip x i then x (nx i) else 0

def U (F : Type*) [Field F] (m : ℕ) : Set (Space F m) :=
  Set.range fun x => (x, g x)

lemma g_on {x : Vec F m} {i : Fin m} (h : Strip x i) : g x i = x (nx i) :=
  ite_eq_left h

lemma g_off (hm : 3 ≤ m) {x : Vec F m} {i j : Fin m}
    (hi : Strip x i) (hj : j ≠ i) : g x j = 0 :=
  ite_eq_right (fun h => hj (strip_unique hm h hi))

@[simp] lemma g_zero : g (0 : Vec F m) = 0 := by
  funext i
  simp [g]

lemma g_smul (s : F) (x : Vec F m) : g (s • x) = s • g x := by
  by_cases hs : s = 0
  · simp [hs]
  funext i
  have h : Strip (s • x) i ↔ Strip x i := by
    simp [Strip, mul_eq_zero, hs]
  simp [g, h, mul_ite]

def e (i : Fin m) : Vec F m := fun j => if j = i then 1 else 0

@[simp] lemma e_at (i : Fin m) : (e i : Vec F m) i = 1 := by simp [e]
lemma e_off {i j : Fin m} (h : j ≠ i) : (e i : Vec F m) j = 0 := by simp [e, h]

lemma g_dense (hm : 3 ≤ m) {x : Vec F m} (hx : ∀ j, x j ≠ 0) : g x = 0 := by
  funext i
  exact ite_eq_right (fun h : Strip x i =>
    hx _ (h.2 _ (nx_nx_ne hm i) (nx_ne hm (nx i))))

lemma parameter (hq : 2 < Nat.card F) : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  by_contra h
  have hs : Set.univ ⊆ ({0, 1} : Set F) := by
    intro a _
    by_cases ha : a = 0
    · simp [ha]
    · have ha' : a = 1 := by
        by_contra hn
        exact h ⟨a, ha, hn⟩
      simp [ha']
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_univ, Set.ncard_pair zero_ne_one] at hc
  exact (not_le.mpr hq) hc
end Krotov

/-! Three disjoint sets of columns each spanning the horizontal space. -/

namespace Krotov

variable {F J : Type*} [Field F] [Fintype J] {m : ℕ}
abbrev MatrixCols (F J : Type*) (m : ℕ) := J → Space F m

variable (M : MatrixCols F J m)

def syn : (J → F) →ₗ[F] Space F m where
  toFun w := ∑ j, w j • M j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [Finset.smul_sum, smul_smul]

@[simp] lemma syn_single (j : J) (a : F) :
    syn M (Pi.single j a) = a • M j := by
  simp [syn, Pi.single_apply, ite_smul]

/-- Each projective point occurs. Neither uniqueness nor a fixed scaling is needed. -/
def Covers : Prop := ∀ x : Vec F m, x ≠ 0 → ∃ j, ∃ a : F, a • M j = (x, g x)

def plain : Set J := {j | (M j).2 = 0}

/-- The slope t is the ratio of Xᵢ to Yᵢ on a moved column with Y supported at i. -/
def marked (s : Set F) : Set J :=
  {j | ∃ i, (M j).2 i ≠ 0 ∧ (∀ k, k ≠ i → (M j).2 k = 0) ∧
    ∃ t ∈ s, (M j).1 i = t * (M j).2 i}

omit [Fintype J] in
lemma moved {s : Set F} {j : J} (h : j ∈ marked M s) : j ∉ plain M := by
  obtain ⟨i, hi, -⟩ := h
  intro hp
  exact hi (congrFun (show (M j).2 = 0 from hp) i)

omit [Fintype J] in
lemma separate {s t : Set F} (h : Disjoint s t) :
    Disjoint (marked M s) (marked M t) := by
  rw [Set.disjoint_left] at *
  rintro j ⟨i, hi, hz, a, ha, hax⟩ ⟨k, hk, _, b, hb, hbx⟩
  have he : k = i := Classical.byContradiction fun hn => hk (hz k hn)
  subst k
  have hab := mul_right_cancel₀ hi (hax.symm.trans hbx)
  exact h ha (hab.symm ▸ hb)

def words (F : Type*) [Field F] (s : Set J) : Submodule F (J → F) where
  carrier := {w | ∀ j, j ∉ s → w j = 0}
  add_mem' := by
    intro x y hx hy j hj
    simp [hx j hj, hy j hj]
  zero_mem' := by intro j _; rfl
  smul_mem' := by
    intro a w hw j hj
    simp [hw j hj]

omit [Fintype J] in
lemma single_mem {j : J} {s : Set J} (hj : j ∈ s) (a : F) :
    Pi.single j a ∈ words F s := by
  intro k hk
  exact Pi.single_eq_of_ne (show k ≠ j by rintro rfl; contradiction) _

def reach (s : Set J) : Submodule F (Space F m) := (words F s).map (syn M)

lemma horiz {s : Set J} (h : ∀ i, (e i, 0) ∈ reach M s) (x : Vec F m) :
    (x, 0) ∈ reach M s := by
  have hsum : (∑ i, x i • (e i, 0) : Space F m) = (x, 0) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, e, mul_ite]
    · simp [Prod.snd_sum]
  rw [← hsum]
  exact (reach M s).sum_mem fun i _ => (reach M s).smul_mem _ (h i)

variable {M}

lemma dense_lift (hm : 3 ≤ m) (hM : Covers M) (x : Vec F m) (hx : ∀ i, x i ≠ 0) :
    (x, 0) ∈ reach M (plain M) := by
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨j,a,h⟩ := hM x (fun hz => hx i (congrFun hz i))
  rw [g_dense hm hx] at h
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx i (by simpa using congrArg (fun z : Space F m => z.1 i) h.symm)
  have hj : j ∈ plain M := by
    have hy : a • (M j).2 = 0 := congrArg Prod.snd h
    exact (smul_eq_zero.mp hy).resolve_left ha
  exact ⟨_, single_mem hj a, (syn_single M j a).trans h⟩

lemma plain_lift (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M) (x : Vec F m) :
    (x, 0) ∈ reach M (plain M) := by
  obtain ⟨a, ha, ha'⟩ := parameter (F := F) (by omega)
  apply horiz M _ x
  intro i
  let z : Vec F m := fun j => if j = i then a else 1
  have hz : ∀ j, z j ≠ 0 := by
    intro j
    unfold z
    split <;> simp [ha]
  have h := (reach M (plain M)).sub_mem (dense_lift hm hM z hz)
    (dense_lift hm hM (fun _ => 1) (fun _ => one_ne_zero))
  have hd : z - (fun _ => (1 : F)) = (a - 1) • e i := by
    funext j
    by_cases hj : j = i <;> simp [z, e, hj]
  rw [Prod.mk_sub_mk, hd, sub_zero] at h
  have hs := (reach M (plain M)).smul_mem (a - 1)⁻¹ h
  simpa [Prod.smul_mk, inv_smul_smul₀ (sub_ne_zero.mpr ha')] using hs

lemma marked_point (hm : 3 ≤ m) (hM : Covers M) (i : Fin m) {s : Set F}
    {t : F} (ht : t ∈ s) :
    (t • e i + e (nx i), e i) ∈ reach M (marked M s) := by
  let x : Vec F m := t • e i + e (nx i)
  have hx : x (nx i) = 1 := by simp [x, e_off (nx_ne hm i)]
  have hi : x i = t := by simp [x, e_off (nx_ne hm i).symm]
  have hs : Strip x i := by
    refine ⟨by rw [hx]; exact one_ne_zero, ?_⟩
    intro k hk hk'
    simp [x, e_off hk, e_off hk']
  have hg : g x = e i := by
    funext k
    by_cases hk : k = i
    · subst k
      rw [g_on hs, hx, e_at]
    · rw [g_off hm hs hk, e_off hk]
  obtain ⟨j, a, h⟩ := hM x (by
    intro hz
    exact one_ne_zero (hx.symm.trans (congrFun hz _)))
  rw [hg] at h
  have hy (k : Fin m) : a * (M j).2 k = e i k :=
    congrArg (fun z : Space F m => z.2 k) h
  have hyi := hy i
  rw [e_at] at hyi
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hyi
  have hj : j ∈ marked M s := by
    refine ⟨i, right_ne_zero_of_mul_eq_one hyi, ?_, t, ht, ?_⟩
    · intro k hk
      exact (mul_eq_zero.mp ((hy k).trans (e_off hk))).resolve_left ha
    · apply mul_left_cancel₀ ha
      rw [mul_left_comm, hyi, mul_one]
      exact (congrArg (fun z : Space F m => z.1 i) h).trans hi
  exact ⟨_, single_mem hj a, (syn_single M j a).trans h⟩

lemma marked_lift (hm : 3 ≤ m) (hM : Covers M) {s : Set F}
    {a b : F} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (x : Vec F m) :
    (x, 0) ∈ reach M (marked M s) := by
  apply horiz M _ x
  intro i
  have h := (reach M (marked M s)).sub_mem (marked_point hm hM i ha)
    (marked_point hm hM i hb)
  rw [Prod.mk_sub_mk, add_sub_add_right_eq_sub, ← sub_smul, sub_self] at h
  have hs := (reach M (marked M s)).smul_mem (a - b)⁻¹ h
  simpa [Prod.smul_mk, inv_smul_smul₀ (sub_ne_zero.mpr hab)] using hs

lemma pairs (hq : 4 ≤ Nat.card F) :
    ∃ s t : Set F, Disjoint s t ∧
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b) := by
  obtain ⟨a,ha,ha'⟩ := parameter (F := F) (by omega)
  have hex : ∃ b : F, b ∉ ({a,0,1} : Set F) := by
    by_contra! hn
    have h := Set.ncard_le_ncard (show Set.univ ⊆ ({a,0,1} : Set F) from fun b _ => hn b)
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem (by simp [ha,ha']),
      Set.ncard_pair zero_ne_one] at h
    omega
  obtain ⟨b,hb⟩ := hex
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
  refine ⟨{0,1},{a,b},?_,⟨0,by simp,1,by simp,zero_ne_one⟩,
    ⟨a,by simp,b,by simp,Ne.symm hb.1⟩⟩
  rw [Set.disjoint_left]
  simp [Ne.symm ha, Ne.symm ha', Ne.symm hb.2.1, Ne.symm hb.2.2]

end Krotov

namespace Krotov

variable {F J G : Type*} [Field F] [Fintype J] {m : ℕ} [AddCommGroup G]
variable (M : MatrixCols F J m)

/-- The second tile has X-component 1 precisely at the positions where Y is 1. -/
def bump (y : Vec F m) : Vec F m := fun i => if y i = 1 then 1 else 0

@[simp] lemma bump_zero : bump (0 : Vec F m) = 0 := by funext i; simp [bump]

lemma bump_axis (i : Fin m) (a : F) (ha : a ≠ 1) : bump (a • (e i : Vec F m)) = 0 := by
  funext j
  by_cases h : j = i <;> simp [bump,e,h,ha]

@[simp] lemma bump_unit (i : Fin m) : bump (e i : Vec F m) = e i := by
  funext j
  by_cases h : j = i <;> simp [bump,e,h]

def code : Set (J → F) := {w | (syn M w).1 = bump (syn M w).2}

@[simp] lemma zero_code : 0 ∈ code M := by simp [code]

def total (f : J → F → G) (w : J → F) := ∑ j, f j (w j)

structure Check (f : J → F → G) : Prop where
  norm : ∀ j, f j 0 = 0
  van : ∀ w ∈ code M, total f w = 0

variable {M} {f : J → F → G}

lemma Check.single (hf : Check M f) (j : J) (a : F) :
    total f (Pi.single j a) = f j a := by
  unfold total
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    rw [Pi.single_eq_of_ne hk, hf.norm]

lemma Check.plus (hf : Check M f) {s t : Set J} {u v : J → F}
    (hu : u ∈ words F s) (hv : v ∈ words F t) (hst : Disjoint s t) :
    total f (u+v) = total f u + total f v := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ s
  · simp [hv j (Set.disjoint_left.mp hst hj), hf.norm]
  · simp [hu j hj, hf.norm]

lemma Check.compare (hf : Check M f) {s t : Set J} {u v : J → F}
    (hu : u ∈ words F s) (hv : v ∈ words F t) (hst : Disjoint s t)
    {x y : Vec F m} (h : syn M u = (x,y)) (h' : syn M v = (bump y - x,0)) :
    total f u = - total f v := by
  have hc : u + v ∈ code M := by
    simp [code,h,h']
  exact eq_neg_of_add_eq_zero_left ((hf.plus hu hv hst).symm.trans (hf.van _ hc))

omit [Fintype J] in
lemma moved_sub (M : MatrixCols F J m) (s : Set F) :
    words F (marked M s) ≤ words F (plain M)ᶜ := by
  intro w hw j hj
  exact hw j (fun h => hj (moved M h))

/-- Comparing two disjoint moved pairs to a plain lift forces an additive law. -/
lemma additive_readout (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M)
    (hf : Check M f) :
    ∃ A : Vec F m →+ G,
      (∀ w ∈ words F (plain M)ᶜ, total f w = A ((syn M w).1 - bump (syn M w).2)) ∧
      (∀ w ∈ words F (plain M), total f w = A (syn M w).1) := by
  have lifts (x : Vec F m) : ∃ w ∈ words F (plain M), syn M w = (-x,0) :=
    plain_lift hm hq hM (-x)
  choose d hd hdx using lifts
  let B : Vec F m → G := fun x => - total f (d x)
  have readB (w : J → F) (hw : w ∈ words F (plain M)ᶜ) :
      total f w = B ((syn M w).1 - bump (syn M w).2) := by
    apply hf.compare hw (hd _) disjoint_compl_left (x := (syn M w).1) (y := (syn M w).2) rfl
    rw [hdx, neg_sub]
  have read0 (w : J → F) (hw : w ∈ words F (plain M)ᶜ)
      {x : Vec F m} (hx : syn M w = (x,0)) : total f w = B x := by
    simpa [hx] using readB w hw
  obtain ⟨s,t,hst,⟨a,ha,b,hb,hab⟩,⟨c,hc,r,hr,hcr⟩⟩ := pairs hq
  have addB (x y : Vec F m) : B (x+y) = B x + B y := by
    obtain ⟨u,hu,hx⟩ := marked_lift hm hM ha hb hab x
    obtain ⟨v,hv,hy⟩ := marked_lift hm hM hc hr hcr y
    have hu' := moved_sub M s hu
    have hv' := moved_sub M t hv
    rw [← read0 u hu' hx, ← read0 v hv' hy, ← hf.plus hu hv (separate M hst)]
    exact (read0 _ ((words F (plain M)ᶜ).add_mem hu' hv') (by simp [hx,hy])).symm
  let A : Vec F m →+ G := AddMonoidHom.mk' B addB
  refine ⟨A, readB, ?_⟩
  intro w hw
  have hz : (syn M w).2 = 0 := by
    simp only [syn, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sum, Prod.smul_snd]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j ∈ plain M
    · rw [show (M j).2 = 0 from h, smul_zero]
    · rw [hw j h, zero_smul]
  obtain ⟨u,hu,hx⟩ := marked_lift hm hM ha hb hab (-(syn M w).1)
  have hu' := moved_sub M s hu
  have he := hf.compare hw hu' disjoint_compl_right (x := (syn M w).1) (y := 0)
    (by rw [← hz]) (by simpa using hx)
  rw [he, show total f u = A (-(syn M w).1) from read0 _ hu' hx, map_neg, neg_neg]

lemma bump_killed (A : Vec F m →+ G) (ha : ∀ i, A (e i) = 0) (y : Vec F m) :
    A (bump y) = 0 := by
  have h : bump y = ∑ i, if y i = 1 then (e i : Vec F m) else 0 := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · by_cases hj : y j = 1 <;> simp [bump,hj]
    · intro k hk
      split <;> simp [e_off hk.symm]
  rw [h,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  split <;> simp [ha]

/-- Two disjoint moved columns with Y-coefficients a and 1−a activate the exceptional
value only in their sum. Hence each individual horizontal basis vector is killed. -/
lemma kill_axes (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M)
    (hf : Check M f) (A : Vec F m →+ G)
    (hA : ∀ w ∈ words F (plain M)ᶜ, total f w = A ((syn M w).1 - bump (syn M w).2))
    (i : Fin m) : A (e i) = 0 := by
  obtain ⟨a,ha,ha'⟩ := parameter (F := F) (by omega)
  have hb : (1-a) ≠ 1 := by simpa using ha
  obtain ⟨u,hu,hx⟩ := marked_point hm hM i (Set.mem_singleton (0 : F))
  obtain ⟨v,hv,hy⟩ := marked_point hm hM i (Set.mem_singleton (1 : F))
  let U := a • u
  let W := (1-a) • v
  have hu' : U ∈ words F (marked M {0}) := (words F _).smul_mem a hu
  have hv' : W ∈ words F (marked M {1}) := (words F _).smul_mem (1-a) hv
  have hU := moved_sub M _ hu'
  have hW := moved_sub M _ hv'
  have hs : (syn M U).2 = a • e i := by simp [U,hx]
  have ht : (syn M W).2 = (1-a) • e i := by simp [W,hy]
  have H := hf.plus hu' hv' (separate M (by simp))
  rw [hA _ ((words F (plain M)ᶜ).add_mem hU hW), hA _ hU, hA _ hW,
    map_add, Prod.snd_add, Prod.fst_add, hs, ht, bump_axis i a ha', bump_axis i _ hb,
    ← add_smul, show a + (1-a) = 1 by abel, one_smul, bump_unit, sub_zero, sub_zero,
    map_sub, map_add] at H
  exact sub_eq_self.mp H

/-- Classification of all normalized separable checks with abelian values. -/
theorem factor (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M)
    (hf : Check M f) :
    ∃ A : Vec F m →+ G, (∀ i, A (e i) = 0) ∧ ∀ j a, f j a = A (a • (M j).1) := by
  obtain ⟨A,hA,hP⟩ := additive_readout hm hq hM hf
  have hz := kill_axes hm hq hM hf A hA
  refine ⟨A,hz,?_⟩
  intro j a
  rw [← hf.single]
  by_cases hj : j ∈ plain M
  · rw [hP _ (single_mem hj a), syn_single, Prod.smul_fst]
  · rw [hA _ (single_mem (Set.mem_compl hj) a), map_sub, bump_killed A hz,
      sub_zero, syn_single, Prod.smul_fst]

lemma eval_total (M : MatrixCols F J m) (A : Vec F m →+ G) (w : J → F) :
    total (fun j a => A (a • (M j).1)) w = A (syn M w).1 := by
  simp [total,syn,Prod.fst_sum,map_sum]

lemma make_check (M : MatrixCols F J m) (A : Vec F m →+ G) (ha : ∀ i, A (e i) = 0) :
    Check M (fun j a => A (a • (M j).1)) := by
  refine ⟨fun j => by simp, ?_⟩
  intro w hw
  rw [eval_total, show (syn M w).1 = bump (syn M w).2 from hw, bump_killed A ha]

end Krotov

namespace Krotov

variable {F J : Type*} [Field F] [Fintype J] {m : ℕ}
variable {M : MatrixCols F J m}

/-- An arbitrary position permutation with independent symbol permutations. -/
def relabel (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (w : J → F) : J → F :=
  fun k => π (σ.symm k) (w (σ.symm k))

lemma relabel_sub (σ : Equiv.Perm J) (π : J → Equiv.Perm F) (w : J → F) :
    relabel σ π w - relabel σ π 0 =
      ∑ j, (π j (w j) - π j 0) • Pi.single (σ j) (1 : F) := by
  funext k
  rw [Finset.sum_apply, Fintype.sum_eq_single (σ.symm k)]
  · simp [relabel]
  · intro j hj
    have h : k ≠ σ j := by
      rintro rfl
      simp at hj
    simp [Pi.single_eq_of_ne h]

lemma rigid {G : Type*} [AddCommGroup G] {f : J → F → G}
    (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M) (hf : Check M f)
    (hroot : ∀ j a, a ≠ 0 → f j a = 0 → ∀ b, f j b = 0) :
    ∀ j a, f j a = 0 := by
  obtain ⟨A,ha,h⟩ := factor hm hq hM hf
  have line (i : Fin m) (t : F) : A (t • e i) = 0 := by
    have hi : (e i : Vec F m) ≠ 0 := fun hz =>
      one_ne_zero ((e_at i).symm.trans (congrFun hz i))
    obtain ⟨j,a,hj⟩ := hM _ hi
    have hx : a • (M j).1 = e i := congrArg Prod.fst hj
    have hn : a ≠ 0 := by
      intro hz
      exact hi (by simpa [hz] using hx.symm)
    have hz : f j a = 0 := by rw [h,hx,ha]
    rw [← hx, smul_smul, ← h, hroot j a hn hz]
  have hzero (x : Vec F m) : A x = 0 := by
    have hex : (∑ i, x i • e i : Vec F m) = x := by
      funext j
      simp [Finset.sum_apply,e,mul_ite]
    rw [← hex,map_sum]
    exact Finset.sum_eq_zero (fun i _ => line i _)
  intro j a
  rw [h,hzero]

/-- The quotient map after relabelling gives a check whose summands are either
identically zero or injective. Rigidity forces the entire quotient to vanish. -/
theorem full_rank (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M)
    (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    affineSpan F (relabel σ π '' code M) = ⊤ := by
  let S := affineSpan F (relabel σ π '' code M)
  have hS (w : J → F) (hw : w ∈ code M) : relabel σ π w ∈ S :=
    subset_affineSpan F _ ⟨w,hw,rfl⟩
  have hz := hS 0 (zero_code M)
  let P := S.direction
  let f : J → F → ((J → F) ⧸ P) :=
    fun j a => (π j a - π j 0) • P.mkQ (Pi.single (σ j) 1)
  have hsum (w : J → F) :
      total f w = P.mkQ (relabel σ π w - relabel σ π 0) := by
    rw [relabel_sub, map_sum]
    simp [total, f]
  have hf : Check M f := by
    refine ⟨fun j => by simp [f], ?_⟩
    intro w hw
    rw [hsum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact AffineSubspace.vsub_mem_direction (hS w hw) hz
  have hroot (j : J) (a : F) (ha : a ≠ 0) (h : f j a = 0) (b : F) : f j b = 0 := by
    unfold f at *
    have he := (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ((π j).injective.ne ha))
    rw [he,smul_zero]
  have hall := rigid hm hq hM hf hroot
  have htop : P = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    let w : J → F := fun j => (π j).symm ((x + relabel σ π 0) (σ j))
    have hw : relabel σ π w = x + relabel σ π 0 := by
      funext k
      simp [relabel, w]
    have h : total f w = 0 := Finset.sum_eq_zero fun j _ => hall j _
    rwa [hsum,hw,add_sub_cancel_right,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty (s := S) ⟨_, hz⟩).mp htop

end Krotov

namespace Krotov

variable {F J : Type*} [Field F] [Fintype J] {m : ℕ}
variable (M : MatrixCols F J m) (p : ℕ) [Fact p.Prime]

/-- Functions on individual symbols, with the normalization included in the carrier. -/
def checks : Submodule (ZMod p) (J → F → ZMod p) where
  carrier := {f | Check M f}
  zero_mem' := ⟨fun _ => rfl, fun w _ => by simp [total]⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro j
      simp [hf.norm, hg.norm]
    · intro w hw
      change (∑ j, (f j (w j) + g j (w j))) = 0
      rw [Finset.sum_add_distrib]
      exact (congrArg₂ (· + ·) (hf.van w hw) (hg.van w hw)).trans (zero_add _)
  smul_mem' := by
    intro a f hf
    constructor
    · intro j
      simp [hf.norm]
    · intro w hw
      change (∑ j, a • f j (w j)) = 0
      rw [← Finset.smul_sum]
      exact (congrArg (a • ·) (hf.van w hw)).trans (smul_zero _)

variable [Algebra (ZMod p) F]

/-- Evaluation on the m horizontal basis vectors, linear over the prime field. -/
def onAxes (F : Type*) [Field F] (m p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] :
    (Vec F m →ₗ[ZMod p] ZMod p) →ₗ[ZMod p] Vec (ZMod p) m where
  toFun A i := A (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma axes_onto : Function.Surjective (onAxes F m p) := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1 : F) ≠ 0)
  intro y
  refine ⟨∑ i, y i • l.comp (LinearMap.proj i), ?_⟩
  funext j
  change (∑ i, y i • l.comp (LinearMap.proj i) : Vec F m →ₗ[ZMod p] ZMod p) (e j) = y j
  rw [LinearMap.sum_apply, Fintype.sum_eq_single j]
  · simp [hl]
  · intro i hi
    simp [e_off hi]

def pull : (onAxes F m p).ker →ₗ[ZMod p] checks M p where
  toFun A := ⟨fun j a => A.val (a • (M j).1), make_check M A.val.toAddMonoidHom
    (fun i => congrFun (LinearMap.mem_ker.mp A.property) i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {M}

lemma pull_bijective (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M) :
    Function.Bijective (pull M p) := by
  constructor
  · intro A B hAB
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨j,a,h⟩ := hM x hx
    have hx' : a • (M j).1 = x := congrArg Prod.fst h
    rw [← hx']
    exact congrFun (congrFun (congrArg Subtype.val hAB) j) a
  · intro f
    obtain ⟨A,ha,h⟩ := factor hm hq hM (show Check M f.val from f.property)
    refine ⟨⟨A.toZModLinearMap p, LinearMap.mem_ker.mpr (funext ha)⟩, ?_⟩
    exact Subtype.ext (funext fun j => funext fun a => (h j a).symm)

lemma dim_checks [Finite F] (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M) :
    finrank (ZMod p) (checks M p) = m * (finrank (ZMod p) F - 1) := by
  let E := LinearEquiv.ofBijective (pull M p) (pull_bijective p hm hq hM)
  have h := (onAxes F m p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (axes_onto p), finrank_top, Module.finrank_linearMap_self,
    Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← E.finrank_eq, Nat.mul_sub, Nat.mul_one]
  omega

omit [Algebra (ZMod p) F] in
theorem prime_dimension [Finite F] [CharP F p] {s : ℕ} (hs : Nat.card F = p ^ s)
    (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F) (hM : Covers M) :
    finrank (ZMod p) (checks M p) = m * (s - 1) := by
  let := ZMod.algebra F p
  have he : finrank (ZMod p) F = s := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
    exact h.symm.trans hs
  rw [dim_checks p hm hq hM,he]

end Krotov

namespace Krotov

variable {F J : Type*} [Field F] [Fintype J] {m : ℕ}
variable {M : MatrixCols F J m}

/-- Nonzero multiples of the columns enumerate the nonzero part of the first tile once. -/
def Representatives (M : MatrixCols F J m) : Prop :=
  Set.BijOn (fun z : J × F => z.2 • M z.1)
    (Set.univ ×ˢ ({0} : Set F)ᶜ) (U F m \ {0})

omit [Fintype J] in
lemma Representatives.covers (h : Representatives M) : Covers M := by
  intro x hx
  have hu : (x, g x) ∈ U F m \ {0} :=
    ⟨⟨x,rfl⟩,fun he => hx (congrArg Prod.fst (show (x,g x) = 0 from he))⟩
  obtain ⟨⟨j,a⟩,_,ha⟩ := h.2.2 hu
  exact ⟨j,a,ha⟩

universe u

open Submodule in
/-- The column hypothesis is inhabited for every finite field and every m. -/
theorem representatives_exist (F : Type u) [Field F] [Finite F] (m : ℕ) :
    ∃ J : Type u, Nonempty (Fintype J) ∧ ∃ M : MatrixCols F J m, Representatives M := by
  let X := {P : Submodule F (Space F m) | ∃ x ∈ U F m, x ≠ 0 ∧ F ∙ x = P}
  have hex (P : X) : ∃ x ∈ U F m, x ≠ 0 ∧ F ∙ x = P.val := P.property
  choose r hr hn hp using hex
  have hinj : Function.Injective r := by
    intro P Q he
    exact Subtype.ext (by rw [← hp P, ← hp Q, he])
  let := Finite.of_injective r hinj
  refine ⟨X, ⟨Fintype.ofFinite X⟩, r, ?_, ?_, ?_⟩
  · rintro ⟨P,c⟩ ⟨_,hc⟩
    refine ⟨?_, smul_ne_zero (show c ≠ 0 from hc) (hn P)⟩
    obtain ⟨x,hx⟩ := hr P
    change c • r P ∈ U F m
    rw [← hx]
    exact ⟨c • x, by simp [g_smul]⟩
  · rintro ⟨P,c⟩ ⟨_,hc⟩ ⟨Q,d⟩ ⟨_,hd⟩ he
    change c • r P = d • r Q at he
    have gen (R : X) (a : F) (ha : a ≠ 0) : F ∙ (a • r R) = R.val :=
      (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) _).trans (hp R)
    have heq : P = Q := Subtype.ext (by rw [← gen P c hc, ← gen Q d hd, he])
    subst Q
    exact Prod.ext rfl (smul_left_injective F (hn P) he)
  · rintro x ⟨hx,hz⟩
    let P : X := ⟨F ∙ x,x,hx,hz,rfl⟩
    have hm : x ∈ F ∙ r P := by rw [hp]; exact mem_span_singleton_self x
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
    have hc0 : c ≠ 0 := by
      intro he
      exact hz (show x = 0 by rw [← hc, he, zero_smul])
    exact ⟨(P,c), ⟨Set.mem_univ _,hc0⟩, hc⟩

lemma Representatives.length [Finite F] (h : Representatives M) (hq : 4 ≤ Nat.card F) :
    Fintype.card J = (Nat.card F ^ m - 1) / (Nat.card F - 1) := by
  have hz : 0 ∈ U F m := ⟨0, Prod.ext rfl g_zero⟩
  have hu : (U F m).ncard = Nat.card F ^ m := by
    unfold U
    have hinj : Function.Injective (fun x : Vec F m => (x, g x)) :=
      fun _ _ h => congrArg Prod.fst h
    rw [Set.ncard_range_of_injective hinj]
    simp [Vec, Nat.card_fun]
  have hn := Set.BijOn.ncard_eq h
  rw [Set.ncard_prod, Set.ncard_univ, Set.ncard_compl, Set.ncard_singleton,
    Set.ncard_sdiff_singleton_of_mem hz, hu, Nat.card_eq_fintype_card (α := J)] at hn
  rw [← hn,Nat.mul_div_cancel _ (by omega)]

/-- Krotov, arXiv:2207.00105v2, Remark 1, restricted to the entire Corollary 1 family.
The affine rank is the dimension of the direction of the affine span. -/
theorem theoremA [Finite F] (p s : ℕ) [Fact p.Prime] [CharP F p]
    (hs : Nat.card F = p ^ s) (hm : 3 ≤ m) (hq : 4 ≤ Nat.card F)
    (hM : Representatives M) (σ : Equiv.Perm J) (π : J → Equiv.Perm F) :
    Fintype.card J = (Nat.card F ^ m - 1) / (Nat.card F - 1) ∧
    affineSpan F (relabel σ π '' code M) = ⊤ ∧
    finrank F (affineSpan F (relabel σ π '' code M)).direction = Fintype.card J ∧
    finrank (ZMod p) (checks M p) = m * (s - 1) := by
  have h := full_rank hm hq hM.covers σ π
  refine ⟨hM.length hq,h,?_,prime_dimension p hs hm hq hM.covers⟩
  rw [h,AffineSubspace.direction_top,finrank_top,Module.finrank_pi]

end Krotov

set_option pp.fullNames true
#print axioms Krotov.representatives_exist
#print axioms Krotov.factor
#print axioms Krotov.full_rank
#print axioms Krotov.prime_dimension
#print axioms Krotov.theoremA
