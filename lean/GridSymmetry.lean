import GridBase
namespace Grid
open scoped Classical
noncomputable section
variable {w h n : ℕ}

/-- A permutation with displacement at most one consists of disjoint adjacent swaps. -/
def Near (p : Points n) := ∀ i, (p i).val ≤ i.val+1 ∧ i.val ≤ (p i).val+1

theorem up_iff_near (p : Points n) : Up p ↔ Near p := by
  constructor
  · intro hp i
    constructor
    · by_contra hn
      have h := cut p.symm (fun j => j.val ≤ i.val+1) (by
        intro j hj
        by_contra he
        have a := hp i (p.symm j) (by omega)
        rw [p.apply_symm_apply] at a
        omega) (p i)
      rw [p.symm_apply_apply] at h
      omega
    · by_contra hn
      have h := cut p.symm (fun j => i.val ≤ j.val+1) (by
        intro j hj
        by_contra he
        have a := hp (p.symm j) i (by omega)
        rw [p.apply_symm_apply] at a
        omega) (p i)
      rw [p.symm_apply_apply] at h
      omega
  · intro hp i j hij
    have hi := hp i
    have hj := hp j
    have ne := p.injective.ne (show i ≠ j by omega)
    omega

def flipY (p : Points n) : Points n := p.trans Fin.revPerm
@[simp] lemma flipY_apply (p : Points n) (i : Fin n) : flipY p i = (p i).rev := rfl
@[simp] lemma flipY_twice (p : Points n) : flipY (flipY p) = p := by
  apply Equiv.ext
  intro i
  simp

lemma up_flip (p : Points n) : Up (flipY p) ↔ Down p := by
  simp only [Up, Down, flipY_apply, Fin.rev_lt_rev]

lemma inverse_oriented {p : Points n} (hp : Oriented p) : Oriented p.symm := by
  rcases hp with hp|hp
  · left
    rw [up_iff_near] at hp ⊢
    intro i
    have h := hp (p.symm i)
    rw [p.apply_symm_apply] at h
    exact h.symm
  · right
    rw [← up_flip,up_iff_near] at hp ⊢
    intro i
    have h := hp (p.symm i)
    simp only [flipY_apply, Equiv.apply_symm_apply, Fin.val_rev] at h ⊢
    omega

/-- Sorting by an upward-oriented permutation changes each label by at most one
in its own column. This is a bound on label distance, independent of row spacing. -/
lemma displacement {p : Points n} (hp : Up p) {A B : Layout w h n}
    (s : Shuffle B A) (a : Cols (ident n) A) (b : Cols p B) (c : Fin w) (i : Fin h) :
    (B (c,i)).val ≤ (A (c,i)).val+1 ∧ (A (c,i)).val ≤ (B (c,i)).val+1 := by
  obtain ⟨σ,e⟩ := s c
  constructor
  · obtain ⟨j,hj,hk⟩ := crossing σ.symm i
    have u : A (c,j) ≤ A (c,i) := (a c).monotone hj
    have v : p (B (c,i)) ≤ p (B (c,σ.symm j)) := (b c).monotone hk
    rw [e (σ.symm j),σ.apply_symm_apply] at v
    by_contra hn
    exact (hp (A (c,j)) (B (c,i)) (by omega)).not_ge v
  · obtain ⟨j,hj,hk⟩ := crossing σ i
    have u : A (c,i) ≤ A (c,σ j) := (a c).monotone hk
    have v : p (B (c,j)) ≤ p (B (c,i)) := (b c).monotone hj
    rw [e j] at v
    by_contra hn
    exact (hp (B (c,i)) (A (c,σ j)) (by omega)).not_ge v

lemma up_max {p : Points n} (hp : Up p) : Maximal w h p := by
  apply (maximal_iff w h p).mpr
  intro A a
  obtain ⟨B,s,b⟩ := sorted p A
  refine ⟨B,⟨?_,b⟩,s.symm⟩
  intro i c d cd
  have l := displacement hp s a.2 b c i
  have r := displacement hp s a.2 b d i
  have lt : A (c,i) < A (d,i) := a.1 i cd
  have ne := B.injective.ne (show (c,i) ≠ (d,i) from fun e => cd.ne (congrArg Prod.fst e))
  obtain ⟨σ,e⟩ := s c
  have ne' : B (c,i) ≠ A (d,i) := by
    rw [e]
    exact fun eq => cd.ne (congrArg Prod.fst (A.injective eq))
  change B (c,i) < B (d,i)
  omega

theorem oriented_max {p : Points n} (hp : Oriented p) : Maximal w h p := by
  rcases hp with hp|hp
  · exact up_max hp
  apply (maximal_iff w h p).mpr
  intro A a
  obtain ⟨B,b,s⟩ := (maximal_iff w h (flipY p)).mp (up_max ((up_flip p).mpr hp)) A a
  let C : Layout w h n := (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans B
  refine ⟨C,⟨fun r => b.1 r.rev,?_⟩,s.trans (Shuffle.symm ?_)⟩
  · intro c i j ij
    have hh : (p (B (c,j.rev))).rev < (p (B (c,i.rev))).rev :=
      b.2 c (Fin.rev_lt_rev.mpr ij)
    exact Fin.rev_lt_rev.mp hh
  · exact fun _ => ⟨Fin.revPerm, fun _ => rfl⟩

/-- Interchange axes and use y as the new point label. -/
def transpose {p : Points n} (A : Placements w h p) : Placements h w p.symm := by
  refine ⟨((Equiv.prodComm _ _).trans A.val).trans p, ⟨A.property.2,?_⟩⟩
  intro c i j ij
  change p.symm (p (A.val (i,c))) < p.symm (p (A.val (j,c)))
  rw [p.symm_apply_apply,p.symm_apply_apply]
  exact A.property.1 c ij

theorem transpose_count (w h : ℕ) (p : Points n) : count w h p = count h w p.symm := by
  apply Fintype.card_congr
  refine ⟨transpose, transpose, ?_, ?_⟩
  · intro A
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨c,r⟩
    exact p.symm_apply_apply _
  · intro A
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨c,r⟩
    exact p.apply_symm_apply _

theorem transpose_max {p : Points n} (m : Maximal w h p) : Maximal h w p.symm := by
  intro q
  rw [← transpose_count w h p,transpose_count h w q]
  exact m _
end
end Grid
