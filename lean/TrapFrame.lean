import TrapGame
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {g : V → V → Prop} {w : V → ℝ} {x u v i : V}
    {A B D P Q W S : Finset V} {z : ℝ}

structure Part (g : V → V → Prop) (w : V → ℝ) (z : ℝ) (A : Finset V) (x : V)
    : Prop extends Arm g A x where
  low : 1 - 2*z ≤ mass w A
  high : mass w A ≤ 1 + z

variable [DecidableEq V]

def observed (x u v : V) (S : Finset V) := mark x S + mark u S + mark v S

def collapsed (w : V → ℝ) (A B D : Finset V) (x u v : V) (S : Finset V) :=
  mass w (S \ (A ∪ B ∪ D)) + (mass w A * mark x S +
      mass w B * mark u S + mass w D * mark v S)

theorem observed_count (x u v : V) (S : Finset V) : Count3 (observed x u v S) := by
  unfold Count3 observed mark
  split_ifs <;> norm_num

theorem observed_raw (x u v : V) : Raw (observed x u v) :=
  ((Raw.dot x).add (Raw.dot u)).add (Raw.dot v)

theorem collapsed_raw (hw : ∀ i, 0 ≤ w i) (A B D : Finset V) (x u v : V) :
    Raw (collapsed w A B D x u v) :=
  (Raw.outside hw _).add ((((Raw.dot x).scale (positive_mass hw A)).add
    ((Raw.dot u).scale (positive_mass hw B))).add
    ((Raw.dot v).scale (positive_mass hw D)))

omit [DecidableEq V] in
theorem Part.lower (a : Part g w z A x) (hu : z ≤ 3/500) : 247/250 ≤ mass w A := by
  linarith only [a.low,hu]

theorem Part.loss (a : Part g w z A x) (hw : ∀ i, 0 ≤ w i)
    (hj : Joined g S) (large : ¬S ⊆ A) {k : ℝ} (lo : k ≤ mass w A) :
    mass w (S ∩ A) ≤ mass w A * mark x S ∧
    k*(1-mark x S) ≤ mass w A - mass w (S ∩ A) ∧ k*mark x S ≤ mass w A * mark x S := by
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_right lo (mark_bounds x S).1⟩
  · by_cases hx : x ∈ S
    · rw [hit hx, mul_one]
      exact mono_mass hw inter_subset_right
    have dis : Disjoint S A := by
      by_contra n
      exact large (a.toArm.single hj hx n)
    rw [miss hx, mul_zero, disjoint_iff_inter_eq_empty.mp dis]
    simp [mass]
  · by_cases hx : x ∈ S
    · rw [hit hx, sub_self, mul_zero]
      exact sub_nonneg.mpr (mono_mass hw inter_subset_right)
    have dis : Disjoint S A := by
      by_contra n
      exact large (a.toArm.single hj hx n)
    rw [miss hx, disjoint_iff_inter_eq_empty.mp dis]
    simpa only [mass, sum_empty, sub_zero, mul_one] using lo

theorem Road.whole (h : Road g A B D x u v P Q W) (w : V → ℝ) :
    mass w (A ∪ B ∪ D) = mass w A + mass w B + mass w D := by
  rw [grow_mass w (disjoint_union_left.mpr ⟨h.ad,h.bd⟩), grow_mass w h.ab]

theorem Road.portions (h : Road g A B D x u v P Q W) (w : V → ℝ) (S : Finset V) :
    mass w (S \ (A ∪ B ∪ D)) + (mass w (S ∩ A) + mass w (S ∩ B) +
      mass w (S ∩ D)) = mass w S := by
  have ab : Disjoint (S ∩ A) (S ∩ B) := h.ab.mono inter_subset_right inter_subset_right
  have ad : Disjoint (S ∩ A) (S ∩ D) := h.ad.mono inter_subset_right inter_subset_right
  have bd : Disjoint (S ∩ B) (S ∩ D) := h.bd.mono inter_subset_right inter_subset_right
  have E : S ∩ (A ∪ B ∪ D) = S ∩ A ∪ S ∩ B ∪ S ∩ D := by
    ext
    simp only [mem_inter, mem_union]
    tauto
  have p := portion w S (A ∪ B ∪ D)
  rw [E, grow_mass w (disjoint_union_left.mpr ⟨ad,bd⟩), grow_mass w ab] at p
  exact p

variable [Fintype V]

theorem observed_full (x u v : V) : observed x u v univ = 3 := by
  norm_num [observed, mark]

theorem Road.collapsed_full (h : Road g A B D x u v P Q W) (total : mass w univ = 3) :
    collapsed w A B D x u v univ = 3 := by
  unfold collapsed
  rw [hit (mem_univ x), hit (mem_univ u), hit (mem_univ v), mul_one, mul_one, mul_one,
      ← h.whole, away, total]

theorem Road.budget (h : Road g A B D x u v P Q W) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (S : Finset V) :
    mass w S + (mass w A - mass w (S ∩ A)) +
      (mass w B - mass w (S ∩ B)) + (mass w D - mass w (S ∩ D)) ≤ 3 := by
  have left := away w (A ∪ B ∪ D)
  rw [h.whole, total] at left
  have sub : S \ (A ∪ B ∪ D) ⊆ univ \ (A ∪ B ∪ D) :=
    fun i hi ↦ mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
  linarith only [left, h.portions w S, mono_mass hw sub]

theorem Road.blocks (h : Road g A B D x u v P Q W) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (a : Part g w z A x) (b : Part g w z B u)
    (d : Part g w z D v) (hj : Joined g S) :
    Blocked (mass w S) (observed x u v S) (collapsed w A B D x u v S) z := by
  intro big
  obtain ⟨aa, ab, ac⟩ := a.loss hw hj (fun q ↦ big.not_ge ((mono_mass hw q).trans a.high)) a.low
  obtain ⟨ba, bb, bc⟩ := b.loss hw hj (fun q ↦ big.not_ge ((mono_mass hw q).trans b.high)) b.low
  obtain ⟨da, db, dc⟩ := d.loss hw hj (fun q ↦ big.not_ge ((mono_mass hw q).trans d.high)) d.low
  unfold observed collapsed
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ab,bb,db,h.budget hw total S]
  · linarith only [aa,ba,da,h.portions w S]
  · linarith only [ac,bc,dc,positive_mass hw (S \ (A ∪ B ∪ D))]

theorem Road.defend (h : Road g A B D x u v P Q W) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (a : Part g w z A x) (b : Part g w z B u)
    (d : Part g w z D v) {β θ U : ℝ} (hb : 0 ≤ β) (htop : β ≤ 1/3)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (bound : ∀ s r t : ℝ, 0 ≤ s → 0 ≤ r → 0 ≤ t → (r = 0 ∨ r = 1 ∨ 2 ≤ r) →
        Blocked s r t z → s * (1 - shade β θ s r t) ≤ U) :
    Defense g w U := by
  have T := collapsed_raw hw A B D x u v
  have R := observed_raw x u v
  have paid : Raw (fun S ↦ shade β θ (mass w S) (observed x u v S)
      (collapsed w A B D x u v S)) :=
    ((Raw.weight hw).scale hb).add
      (((T.scale (sub_nonneg.mpr hθ')).add (R.scale hθ)).scale (sub_nonneg.mpr htop))
  refine paid.yields ?_ ?_
  · rw [total, observed_full, h.collapsed_full total]
    unfold shade
    ring
  · intro S hj
    have count := observed_count x u v S
    obtain ⟨α,hα,eq⟩ := T
    have pos : 0 ≤ collapsed w A B D x u v S := (eq S) ▸ positive_mass hα S
    exact bound _ _ _ (positive_mass hw S) count.nonneg pos count.groups
      (h.blocks hw total a b d hj)

theorem Road.gap (h : Road g A B D x u v P Q W) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (a : Part g w z A x) (b : Part g w z B u)
    (d : Part g w z D v) (hz : 3/500 ≤ z) (hu : z ≤ 1/8) :
    Defense g w (134/125 * prize z) := by
  obtain ⟨β,θ,hb,hβ,hθ,hθ',bound⟩ := tilt_cap z hz hu
  exact h.defend hw total a b d hb hβ hθ hθ' bound

theorem Road.overlap (h : Road g A B D x u v P Q W) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (a : Part g w z A x) (b : Part g w z B u)
    (d : Part g w z D v) (hu : z ≤ 3/500) (f : ∃ y C R, Fork g w A x y C R) :
    Certificate g w := by
  obtain ⟨y,C,R,q⟩ := f
  have lucky := attack hw h a.toArm b.toArm d.toArm (b.lower hu) (d.lower hu) q
  refine ⟨84/125, by norm_num, lucky, ?_⟩
  exact h.defend hw total a b d (β := 2/7) (θ := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun s r t hs hr _ hn blocks ↦ fixed_cap s r t z hs hr hn hu blocks)

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] {g : V → V → Prop} {w : V → ℝ}
  {A B D P Q W S : Finset V} {x u v i j k : V} {z : ℝ}

theorem gate_raw (hw : ∀ i, 0 ≤ w i) (x u v i j k : V) :
    Raw (fun S ↦ gateFee (mass w S) (observed x u v S) (observed i j k S)) :=
  (((Raw.weight hw).scale (show (0 : ℝ) ≤ 11/40 by norm_num)).add
   ((observed_raw x u v).scale (show (0 : ℝ) ≤ 17/375 by norm_num))).add
   ((observed_raw i j k).scale (show (0 : ℝ) ≤ 13/1000 by norm_num))

theorem Part.inside_gate (a : Part g w z A x) (hw : ∀ t, 0 ≤ w t) (hu : z ≤ 3/500)
    (gate : Gate g w A x i) (hj : Joined g S) (sub : S ⊆ A) {r : ℝ} (ord : mark i S ≤ r) :
    mass w S ≤ 97/100 ∨ (mass w S ≤ 503/500 ∧ 1 ≤ r) := by
  by_cases h : i ∈ S
  · rw [hit h] at ord
    exact Or.inr ⟨(mono_mass hw sub).trans (by linarith only [hu,a.high]), ord⟩
  · exact Or.inl (gate.2 S sub hj h).1

theorem Part.missing (a : Part g w z A x) (sym : ∀ ⦃s t⦄, g s t → g t s)
    (hw : ∀ t, 0 ≤ w t) (hu : z ≤ 3/500) (gate : Gate g w A x i)
    (hj : Joined g S) (large : ¬S ⊆ A) :
    (247 / 250)*(1-mark x S) ≤ mass w A - mass w (S ∩ A) ∧
    (247 / 250)*(1-mark x S) + (649 / 1000)*(mark x S - mark i S) ≤
      mass w A - mass w (S ∩ A) := by
  have h := (a.loss hw hj large (a.lower hu)).2.1
  refine ⟨h, ?_⟩
  by_cases xS : x ∈ S
  · by_cases iS : i ∈ S
    · rw [hit iS, hit xS, sub_self, mul_zero, mul_zero, add_zero]
      exact sub_nonneg.mpr (mono_mass hw inter_subset_right)
    · have mh := (gate.2 (S ∩ A) inter_subset_right (a.toArm.inside sym hj)
          (fun q ↦ iS (mem_inter.mp q).1)).2 (mem_inter.mpr ⟨xS,a.root⟩)
      rw [hit xS, miss iS]
      linarith only [mh]
  · rw [miss xS] at h ⊢
    linarith only [h, (mark_bounds i S).1]

variable [Fintype V]

theorem Road.guard (h : Road g A B D x u v P Q W) (sym : ∀ ⦃s t⦄, g s t → g t s)
    (hw : ∀ t, 0 ≤ w t) (total : mass w univ = 3)
    (a : Part g w z A x) (b : Part g w z B u) (d : Part g w z D v)
    (hz : 0 ≤ z) (hu : z ≤ 3/500) (ga : Gate g w A x i)
    (gb : Gate g w B u j) (gd : Gate g w D v k) : Defense g w (134/125 * prize z) := by
  refine (gate_raw hw x u v i j k).yields ?_ ?_
  · rw [total, observed_full, observed_full]
    norm_num [gateFee]
  intro S hj
  have hs := positive_mass hw S
  have hr := observed_count x u v S
  have ht := observed_count i j k S
  refine le_trans ?_ (base_prize z hz (by linarith only [hu]))
  have pm : ∀ t : V, 0 ≤ mark t S := fun t ↦ (mark_bounds t S).1
  by_cases sa : S ⊆ A
  · exact inside_cap hs hr.nonneg ht.nonneg (a.inside_gate hw hu ga hj sa
      (by unfold observed; linarith only [pm j,pm k]))
  by_cases sb : S ⊆ B
  · exact inside_cap hs hr.nonneg ht.nonneg (b.inside_gate hw hu gb hj sb
      (by unfold observed; linarith only [pm i,pm k]))
  by_cases sd : S ⊆ D
  · exact inside_cap hs hr.nonneg ht.nonneg (d.inside_gate hw hu gd hj sd
      (by unfold observed; linarith only [pm i,pm j]))
  obtain ⟨aa,ax⟩ := a.missing sym hw hu ga hj sa
  obtain ⟨bb,bx⟩ := b.missing sym hw hu gb hj sb
  obtain ⟨dd,dx⟩ := d.missing sym hw hu gd hj sd
  refine outside_cap hs hr ht ?_ ?_
  · unfold observed
    linarith only [ax,bx,dx,h.budget hw total S]
  · unfold observed
    linarith only [aa,bb,dd,h.budget hw total S]

theorem Road.complete (h : Road g A B D x u v P Q W) (sym : ∀ ⦃s t⦄, g s t → g t s)
    (hw : ∀ t, 0 ≤ w t) (total : mass w univ = 3)
    (a : Part g w z A x) (b : Part g w z B u) (d : Part g w z D v)
    (hz : 0 ≤ z) (hu : z ≤ 1/2) (p : Lottery g w (prize z)) : Certificate g w := by
  have m : 0 ≤ prize z := by
    unfold prize
    exact div_nonneg (mul_nonneg (by linarith only [hz]) (by linarith only [hu])) (by norm_num)
  by_cases far : 1/8 ≤ z
  · refine ⟨prize z, m, p, ((Raw.weight hw).scale (show (0:ℝ) ≤ 1/3 by norm_num)).yields ?_ ?_⟩
    · rw [total]
      norm_num
    · intro S _
      rw [show (1/3:ℝ)*mass w S = mass w S/3 by ring]
      exact uniform_cap _ z (positive_mass hw S) far hu
  by_cases gap : 3/500 ≤ z
  · exact ⟨prize z,m,p,h.gap hw total a b d gap (le_of_not_ge far)⟩
  have near := le_of_not_ge gap
  rcases gate_or_fork sym hw a.root a.connected (by linarith only [near,a.high]) with ⟨i,gi⟩ | f
  · rcases gate_or_fork sym hw b.root b.connected (by linarith only [near,b.high]) with ⟨j,gj⟩ | f
    · rcases gate_or_fork sym hw d.root d.connected (by linarith only [near,d.high]) with ⟨k,gk⟩ | f
      · exact ⟨prize z,m,p,h.guard sym hw total a b d hz near gi gj gk⟩
      · exact h.next.next.overlap hw total d a b near f
    · exact h.next.overlap hw total b d a near f
  · exact h.overlap hw total a b d near f

end RootGame
end
