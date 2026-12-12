import NestedMetric

/-! A bounded-distance nearest point stays unique in each of the old and new small copies. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


variable {d f : Metric X} {e : Metric I} {a : I → X} {Q : Finset X}

theorem Join.same_kind (p : Join d f e a) (s : Spread d e a D R)
    (b : Bound d D Q) {x u v : X} (hu : u ∈ Q) (hv : v ∈ Q)
    (short : f.d x u ≤ R) (eq : f.d x v = f.d x u) (old : f.d x v = d.d x v) :
    f.d x u = d.d x u := by
  by_contra ne
  obtain ⟨i,j,n,g⟩ := p.via x u ne
  have l := s.sep i j n
  have t := d.tri (a i) x (a j)
  have k := d.tri x v (a j)
  have r := d.tri v u (a j)
  have h := b v hv u hu
  rw [d.sym (a i) x] at t
  rw [d.sym u (a j)] at r
  omega

theorem Join.old_unique (p : Join d f e a) (s : Spread d e a D R)
    (b : Bound d D Q) (uniq : UniqueShortMin d.d R Q) : UniqueShortMin f.d R Q := by
  intro x u v hu hv small least eq
  by_cases g : f.d x u = d.d x u
  · have h := p.same_kind s b hv hu (eq.trans_le small) eq.symm g
    apply uniq x u v hu hv (g.symm.trans_le small)
    · exact fun w hw => g.symm.trans_le ((least w hw).trans (p.old x w))
    exact h.symm.trans (eq.trans g)
  have l : f.d x v ≠ d.d x v := fun t => g (p.same_kind s b hu hv small eq t)
  obtain ⟨i,j,_,r⟩ := p.via x u g
  obtain ⟨k,m,_,t⟩ := p.via x v l
  have ej : j = m := by
    by_contra ne
    have v₁ := s.sep j m ne
    have v₂ := d.tri (a j) u (a m)
    have v₃ := d.tri u v (a m)
    rw [d.sym v (a m)] at v₃
    have v₄ := b u hu v hv
    omega
  subst m
  have mini (w : X) (hw : w ∈ Q) : d.d (a j) u ≤ d.d (a j) w := by
    have := (least w hw).trans (p.path x w i j)
    omega
  apply uniq (a j) u v hu hv (by omega) mini
  exact le_antisymm (by have := p.path x u k j; omega) (mini v hv)

theorem Join.new_unique (p : Join d f e a) (s : Spread d e a D R)
    {S : Finset I} (uniq : UniqueShortMin e.d R S) : UniqueShortMin f.d R (S.image a) := by
  intro x u v hu hv small least eq
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨i,g⟩ := p.exit s x y
  obtain ⟨j,l⟩ := p.exit s x z
  have ej : i = j := by
    by_contra ne
    have t := d.tri (a i) x (a j)
    rw [d.sym (a i) x] at t
    have := s.sep i j ne
    omega
  subst j
  apply congrArg a
  apply uniq i y z hy hz (by omega) _ (by omega)
  intro w hw
  have t := (least _ (mem_image_of_mem a hw)).trans (p.path x (a w) i w)
  rw [d.self] at t
  omega

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.Join.same_kind
#print axioms ReplacementPF.Nested.Join.old_unique
#print axioms ReplacementPF.Nested.Join.new_unique
