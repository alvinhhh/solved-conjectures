import PendantFlip
import Mathlib.Data.Fintype.Card

open Finset PendantFlip

/-! Two-clique lower bounds using the same predicate as the upper bound. -/

namespace PendantCliques

/-- Vertices below the cut lie in the first clique. -/
def block {n : ℕ} (p : ℕ) (x : Fin n) : Bool := decide (x.val < p)

/-- Red is false. Blue is true. -/
def color {n : ℕ} (p : ℕ) (x y : Fin n) : Bool := xor (block p x) (block p y)

theorem symmetric {n p : ℕ} (x y : Fin n) : color p x y = color p y x := by
  unfold color
  cases block p x <;> cases block p y <;> rfl

private theorem capacity {p q : ℕ} {α : Type} [Fintype α]
    {f : α → Fin (p+q)} (hf : Function.Injective f)
    (b : Bool) (h : ∀ i, block p (f i) = b) :
    Fintype.card α ≤ if b then p else q := by
  cases b with
  | false =>
    have hb (i : α) : p ≤ (f i).val := by
      have hi := h i
      simp [block] at hi
      exact hi
    let g (i : α) : Fin q := ⟨(f i).val - p, by have := (f i).isLt; have := hb i; omega⟩
    have inj : Function.Injective g := by
      intro i j eq
      have he := congrArg Fin.val eq
      change (f i).val - p = (f j).val - p at he
      exact hf (Fin.ext (by have := hb i; have := hb j; omega))
    simpa using Fintype.card_le_of_injective g inj
  | true =>
    have hb (i : α) : (f i).val < p := by simpa [block] using h i
    let g (i : α) : Fin p := ⟨(f i).val, hb i⟩
    have inj : Function.Injective g := fun _ _ eq => hf (Fin.ext (congrArg (fun z : Fin p => z.val) eq))
    simpa using Fintype.card_le_of_injective g inj

private theorem cancel {a b d : Bool} (h : xor a d = xor b d) : a = b := by
  cases a <;> cases b <;> cases d <;> first | rfl | contradiction

private theorem forced {a b c : Bool} (h : xor a b = c) : b = xor a c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

private theorem fit {p q : ℕ} {X : Finset (Fin (p+q))} {b : Bool}
    (h : ∀ x ∈ X, block p x = b) : X.card ≤ if b then p else q := by
  have hx : Function.Injective (fun x : X => x.val) := fun _ _ eq => Subtype.ext eq
  simpa using capacity hx b (fun i => h i.val i.property)

private theorem advance {m ℓ : ℕ} (hm : m+1 < ℓ) :
    finRotate ℓ ⟨m,by omega⟩ = ⟨m+1,hm⟩ := by
  cases ℓ with
  | zero => omega
  | succ n => exact finRotate_of_lt (show m < n by omega)

private theorem pieces {p q ℓ : ℕ} {C : Finset (Fin (p+q))} {c : Bool}
    (h : Cycle (color p) c ℓ C) :
    ∃ (b : Bool) (X Y : Finset (Fin (p+q))), C = X ∪ Y ∧ X.card = ℓ ∧ Y.card = ℓ ∧
      (∀ x ∈ X, block p x = b) ∧ (∀ y ∈ Y, block p y = xor b c) := by
  obtain ⟨hl,x,y,hx,hy,_,hc,he⟩ := h
  let b := block p (x ⟨0,by omega⟩)
  have eq (i : Fin ℓ) : block p (x (finRotate ℓ i)) = block p (x i) := by
    have hi := (symmetric (p := p) (x (finRotate ℓ i)) (y i)).trans (he i).2
    exact cancel (hi.trans (he i).1.symm)
  have constant (i : Fin ℓ) : block p (x i) = b := by
    have aux (m : ℕ) (hm : m < ℓ) : block p (x ⟨m,hm⟩) = b := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← advance hm, eq]
        exact ih (by omega)
    exact aux i.val i.isLt
  refine ⟨b,univ.image x,univ.image y,hc,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hx, card_fin]
  · rw [card_image_of_injective _ hy, card_fin]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact constant i
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have es : xor (block p (x i)) (block p (y i)) = c := (he i).1
    rw [constant] at es
    exact forced es

/-- The target is too large for either red component, and its two
bipartition classes do not fit the blue cut in either orientation. -/
theorem two_blocks {ℓ k p q : ℕ}
    (hp : p < 2*ℓ+k) (hq : q < 2*ℓ+k)
    (h₁ : p < ℓ ∨ q < ℓ+k) (h₂ : q < ℓ ∨ p < ℓ+k) :
    ¬ HasPendant (color (n := p+q) p) univ ℓ k := by
  rintro ⟨c,C,_,hcy,z,hz,T,ht,htc,hleaf⟩
  have hcard := hcy.card
  obtain ⟨b,X,Y,hC,hX,hY,hx,hy⟩ := pieces hcy
  subst C
  have hd : Disjoint (X ∪ Y) T :=
    disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (ht hb)).2 ha)
  have leaves (w) (hw : w ∈ T) : block p w = xor (block p z) c :=
    forced (hleaf w hw)
  cases c with
  | false =>
    simp only [Bool.xor_false] at hy leaves
    have hm (w) (hw : w ∈ X ∪ Y) : block p w = b :=
      (mem_union.mp hw).elim (hx w) (hy w)
    have hall (w) (hw : w ∈ X ∪ Y ∪ T) : block p w = b :=
      (mem_union.mp hw).elim (hm w) (fun h => (leaves w h).trans (hm z hz))
    have h := fit hall
    rw [card_union_of_disjoint hd, hcard, htc] at h
    split at h <;> omega
  | true =>
    simp only [Bool.xor_true] at hy leaves
    have hA := fit hx
    have hB := fit hy
    rcases mem_union.mp hz with hz|hz
    · have hall (w) (hw : w ∈ Y ∪ T) : block p w = !b :=
        (mem_union.mp hw).elim (hy w) (fun h => by rw [leaves w h, hx _ hz])
      have h := fit hall
      rw [card_union_of_disjoint (hd.mono_left subset_union_right), hY, htc] at h
      rw [hX] at hA
      cases eb : b <;> simp [eb] at h hA <;> omega
    · have hall (w) (hw : w ∈ X ∪ T) : block p w = b :=
        (mem_union.mp hw).elim (hx w) (fun h => by rw [leaves w h, hy _ hz, Bool.not_not])
      have h := fit hall
      rw [card_union_of_disjoint (hd.mono_left subset_union_left), hX, htc] at h
      rw [hY] at hB
      cases eb : b <;> simp [eb] at h hB <;> omega

theorem lower_small {ℓ k : ℕ} (h : 1 ≤ ℓ) :
    ¬ HasPendant (color (n := (2*ℓ+k-1)+(ℓ-1)) (2*ℓ+k-1)) univ ℓ k :=
  two_blocks (by omega) (by omega) (by omega) (by omega)

theorem lower_large {ℓ k : ℕ} (h : 1 ≤ ℓ) :
    ¬ HasPendant (color (n := (ℓ+k-1)+(ℓ+k-1)) (ℓ+k-1)) univ ℓ k :=
  two_blocks (by omega) (by omega) (by omega) (by omega)

#print axioms symmetric
#print axioms two_blocks
#print axioms lower_small
#print axioms lower_large

end PendantCliques
