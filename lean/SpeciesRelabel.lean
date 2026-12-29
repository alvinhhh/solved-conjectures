import SpeciesIncidence

/-!
# The species of admissible networks

Relabelling transports both ends of each edge together. It does not permit
an exchange of the two sides or an independent change of the bottom labels.
-/

namespace NormalDiagram

variable {X Y Z : Type}

/-- Transport of the partition by simultaneous relabelling. -/
@[instance_reducible] def carry (e : X ≃ Y) (P : Diagram X) : Diagram Y :=
  Setoid.comap (fun p : Y × Bool => (e.symm p.1,p.2)) P

theorem carry_pair (e : X ≃ Y) (P : Diagram X) (x y : X) (c d : Bool) :
    (carry e P).r (e x,c) (e y,d) ↔ P.r (x,c) (y,d) := by
  change P.r (e.symm (e x),c) (e.symm (e y),d) ↔ _
  rw [e.symm_apply_apply,e.symm_apply_apply]

private theorem keep_carry {e : X ≃ Y} {P : Diagram X} {f : Bool → Y} {x : Y}
    (hx : Keep (carry e P) f x) : Keep P (fun c => e.symm (f c)) (e.symm x) := by
  intro y hy c hm
  have hr : Reach (Step (carry e P) f) x (e y) := by
    intro U hu hv
    refine hy (fun z => U (e z)) ?_ (by simpa using hv)
    rintro i j ⟨d,he,hne⟩ hi
    apply hu (e i) (e j) _ hi
    refine ⟨d,(carry_pair e P i j d d).mpr he,?_⟩
    change ¬ P.r (e.symm (e i),d) (e.symm (f d),d)
    rwa [e.symm_apply_apply]
  have hm' : Marked (carry e P) (e y,c) := by
    intro d
    obtain ⟨z,_,hz⟩ := hm d
    exact ⟨e z,trivial,(carry_pair e P y z c d).mpr hz⟩
  have h := hx (e y) hr c hm'
  change P.r (e.symm (e y),c) (e.symm (f c),c) at h
  rwa [e.symm_apply_apply] at h

theorem Normal.carry {P : Diagram X} (h : Normal P) (e : X ≃ Y) :
    Normal (NormalDiagram.carry e P) := by
  apply (cut_test _).mpr
  rintro f i j hi hj ⟨c,hij⟩
  exact e.symm.injective ((cut_test _).mp h _ _ _ (keep_carry hi) (keep_carry hj) ⟨c,hij⟩)

def relabel (e : X ≃ Y) (P : Form X) : Form Y :=
  ⟨carry e P.val,P.property.carry e⟩

theorem relabel_id (P : Form X) : relabel (Equiv.refl X) P = P := by
  apply Subtype.ext
  exact Setoid.ext fun _ _ => Iff.rfl

theorem relabel_comp (e : X ≃ Y) (d : Y ≃ Z) (P : Form X) :
    relabel (e.trans d) P = relabel d (relabel e P) := by
  apply Subtype.ext
  exact Setoid.ext fun _ _ => Iff.rfl

def rename (e : X ≃ Y) (G : Network X) : Network Y :=
  presentation Y (relabel e ((presentation X).symm G))

theorem rename_id (G : Network X) : rename (Equiv.refl X) G = G := by
  rw [rename,relabel_id,Equiv.apply_symm_apply]

theorem rename_comp (e : X ≃ Y) (d : Y ≃ Z) (G : Network X) :
    rename (e.trans d) G = rename d (rename e G) := by
  simp only [rename,relabel_comp,Equiv.symm_apply_apply]

theorem natural (e : X ≃ Y) (P : Form X) :
    presentation Y (relabel e P) = rename e (presentation X P) := by
  rw [rename,Equiv.symm_apply_apply]

theorem rename_side (e : X ≃ Y) (G : Network X) (x y : X) (c : Bool) :
    ((rename e G).val.side c).r (e x) (e y) ↔ (G.val.side c).r x y :=
  (carry_pair e G.val.decode x y c c).trans (G.val.same_side x y c)

theorem rename_link (e : X ≃ Y) (G : Network X) (x y : X) :
    (rename e G).val.link (e x) (e y) ↔ G.val.link x y :=
  carry_pair e G.val.decode x y false true

theorem form_eq_iff (e : X ≃ Y) (P : Form X) (Q : Form Y) :
    relabel e P = Q ↔ ∀ i j c d, Q.val.r (e i,c) (e j,d) ↔ P.val.r (i,c) (j,d) := by
  constructor
  · rintro rfl
    exact carry_pair e P.val
  · intro h
    apply Subtype.ext
    apply Setoid.ext
    rintro ⟨x,c⟩ ⟨y,d⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    exact (carry_pair e P.val i j c d).trans (h i j c d).symm

theorem network_eq_iff (e : X ≃ Y) (G : Network X) (H : Network Y) :
    rename e G = H ↔
      (∀ i j c, (H.val.side c).r (e i) (e j) ↔ (G.val.side c).r i j) ∧
      (∀ i j, H.val.link (e i) (e j) ↔ G.val.link i j) := by
  constructor
  · rintro rfl
    exact ⟨rename_side e G,rename_link e G⟩
  · rintro ⟨hs,hl⟩
    apply (presentation Y).symm.injective
    rw [rename,Equiv.symm_apply_apply,form_eq_iff]
    intro i j c d
    cases c <;> cases d
    · exact hs i j false
    · exact hl i j
    · exact hl j i
    · exact hs i j true

end NormalDiagram
