import ColourGraph

/-!
Number each copy and colour. The finite test below quantifies over
surjections and colourings on bounded initial segments of the naturals.
-/

namespace ColourPatch

variable {V U C U' C' : Type} {G : SimpleGraph V} {p : U → V}
variable {f g : U → C}

def rename (e : U' ≃ U) (d : C ≃ C') (f : U → C) : U' → C' := fun x => d (f (e x))

theorem rename_proper (e : U' ≃ U) (d : C ≃ C') (h : Proper G p f) :
    Proper G (p ∘ e) (rename e d f) := by
  intro x y he
  have q := h (e x) (e y) (d.injective he)
  exact ⟨fun a => e.injective (q.1 a), q.2⟩

theorem rename_spare (e : U' ≃ U) (d : C ≃ C') (h : Spare f) :
    Spare (rename e d f) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨d i, fun x hx => hi (e x) (d.injective hx)⟩

theorem rename_move (e : U' ≃ U) (d : C ≃ C') (h : Move G p f g) :
    Move G (p ∘ e) (rename e d f) (rename e d g) := by
  obtain ⟨hf,hg,x,hx,ho⟩ := h
  refine ⟨rename_proper e d hf, rename_proper e d hg, e.symm x, ?_, ?_⟩
  · intro he
    apply hx
    have h' : f (e (e.symm x)) = g (e (e.symm x)) := d.injective he
    simpa using h'
  · intro y hy
    have hn : e y ≠ x := fun a => hy (e.injective (a.trans (e.apply_symm_apply x).symm))
    exact congrArg d (ho _ hn)

theorem rename_walk (e : U' ≃ U) (d : C ≃ C') (h : Walk G p f g) :
    Walk G (p ∘ e) (rename e d f) (rename e d g) := by
  induction h with
  | refl => exact .refl
  | tail _ hm ih => exact .tail ih (rename_move e d hm)

theorem of_rename (e : U' ≃ U) (d : C ≃ C') (h : Connected G (p ∘ e) C') :
    Connected G p C := by
  rintro ⟨w, hw, hs⟩ f g hf hg
  have q := h ⟨_, rename_proper e d hw, rename_spare e d hs⟩ _ _
    (rename_proper e d hf) (rename_proper e d hg)
  have endpt (u : U → C) : rename e.symm d.symm (rename e d u) = u := by
    funext x
    simp [rename]
  have back : (p ∘ e) ∘ e.symm = p := by
    funext x
    simp
  have ww := rename_walk e.symm d.symm q
  rw [back, endpt, endpt] at ww
  exact ww

variable [Fintype V]

/-- All tests use at most B colours and nB labelled copies altogether. -/
def FiniteTest (G : SimpleGraph V) (B : ℕ) : Prop :=
  ∀ (m : Fin (B + 1)) (u : Fin (Fintype.card V * B + 1)) (p : Fin u.val → V),
    Function.Surjective p → Connected G p (Fin m.val)

theorem finite_to_test [DecidableEq V] {B : ℕ} (h : FiniteTest G B) : Test G B := by
  intro U C _ _ p hp hc _ hsp
  obtain ⟨w, hw, hs⟩ := hsp
  have inj : Function.Injective (fun x => (p x, w x)) := by
    intro x y he
    exact (hw x y (congrArg Prod.snd he)).1 (congrArg Prod.fst he)
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod] at hcard
  have hu := hcard.trans (Nat.mul_le_mul_left (Fintype.card V) hc)
  let e := (Fintype.equivFin U).symm
  have q := h ⟨_, Nat.lt_succ_of_le hc⟩ ⟨_, Nat.lt_succ_of_le hu⟩
    (p ∘ e) (hp.comp e.surjective)
  exact of_rename e (Fintype.equivFin C) q ⟨w,hw,hs⟩

end ColourPatch
