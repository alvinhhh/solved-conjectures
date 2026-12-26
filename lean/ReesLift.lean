import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Resolutions and replacement of cells

A color specifies a transversal. The last condition says that in each row
all columns occur exactly once as the color varies.
-/

namespace ReesResolve

open Function

def Resolution {A T : Type} (op : A → A → A) (t : T → A → A) : Prop :=
  (∀ c, Bijective (t c)) ∧
  (∀ c, Bijective (fun x => op x (t c x))) ∧
  ∀ x, Bijective (fun c => t c x)

private theorem fib {A B C D : Type} {f : A → C} {g : A → B → D}
    (hf : Bijective f) (hg : ∀ x, Bijective (g x)) :
    Bijective (fun p : A × B => (f p.1, g p.1 p.2)) := by
  constructor
  · rintro ⟨x, u⟩ ⟨y, v⟩ h
    have hxy : x = y := hf.1 (congrArg Prod.fst h)
    subst y
    have huv : u = v := (hg x).1 (congrArg Prod.snd h)
    subst v
    rfl
  · rintro ⟨y, v⟩
    obtain ⟨x, rfl⟩ := hf.2 y
    obtain ⟨u, rfl⟩ := (hg x).2 v
    exact ⟨(x, u), rfl⟩

section
variable {A B C D : Type}

/-- Resolve a table formed by replacing each cell with a resolvable block.
The block transversal assigned a given inner color may depend on the cell. -/
theorem block_resolution (op : A → A → A) (t : C → A → A)
    (b : A → A → B → B → B) (s : A → A → D → B → B)
    (ht : Resolution op t) (hs : ∀ x y, Resolution (b x y) (s x y)) :
    Resolution (fun x y : A × B => (op x.1 y.1, b x.1 y.1 x.2 y.2))
      (fun (c : C × D) (x : A × B) =>
        (t c.1 x.1, s x.1 (t c.1 x.1) c.2 x.2)) := by
  refine ⟨fun c => ?_, fun c => ?_, fun x => ?_⟩
  · exact fib (ht.1 c.1) (fun i => (hs i (t c.1 i)).1 c.2)
  · exact fib (ht.2.1 c.1) (fun i => (hs i (t c.1 i)).2.1 c.2)
  · exact fib (ht.2.2 x.1) (fun j => (hs x.1 (t j x.1)).2.2 x.2)

/-- A change of coordinates preserves resolutions. -/
theorem transport_resolution (op : A → A → A) (op' : B → B → B)
    (e : A ≃ B) (he : ∀ x y, e (op x y) = op' (e x) (e y))
    (t : C → A → A) (ht : Resolution op t) :
    Resolution op' (fun c y => e (t c (e.symm y))) := by
  refine ⟨fun c => e.bijective.comp ((ht.1 c).comp e.symm.bijective), fun c => ?_,
    fun y => e.bijective.comp (ht.2.2 (e.symm y))⟩
  have hh : (fun y => op' y (e (t c (e.symm y)))) =
      e ∘ (fun x => op x (t c x)) ∘ e.symm := by
    funext y
    simp only [comp_apply, he, Equiv.apply_symm_apply]
  rw [hh]
  exact e.bijective.comp ((ht.2.1 c).comp e.symm.bijective)
end

section
variable {G : Type} [Group G]

private theorem right_bij (d : G) : Bijective (fun x => x * d) :=
  ⟨fun _ _ h => mul_right_cancel h, fun x => ⟨x * d⁻¹, by simp⟩⟩

private theorem left_bij (d : G) : Bijective (fun x => d * x) :=
  ⟨fun _ _ h => mul_left_cancel h, fun x => ⟨d⁻¹ * x, by simp⟩⟩

/-- In each block one may change the column and symbol coordinates independently. -/
theorem group_block (op : G → G → G) (col sym : G ≃ G)
    (hop : ∀ x y, op x (col y) = sym (x * y))
    (f : G → G) (hf : Bijective f) (hp : Bijective (fun x => x * f x)) :
    Resolution op (fun v x => col (f x * v)) := by
  refine ⟨fun v => col.bijective.comp ((right_bij v).comp hf), fun v => ?_,
    fun x => col.bijective.comp (left_bij (f x))⟩
  simp only [hop, ← mul_assoc]
  exact sym.bijective.comp ((right_bij v).comp hp)

/-- A quotient table with a resolution lifts when each block has these
group coordinates. The same complete mapping works throughout the kernel. -/
theorem lift_resolution {A B T : Type} (op : A → A → A) (op' : B → B → B)
    (t : T → A → A) (ht : Resolution op t) (e : A × G ≃ B)
    (col sym : A → A → G ≃ G)
    (h : ∀ a b x y, op' (e (a,x)) (e (b,col a b y)) = e (op a b,sym a b (x * y)))
    (f : G → G) (hf : Bijective f) (hp : Bijective (fun x => x * f x)) :
    ∃ s : T × G → B → B, Resolution op' s := by
  let block := fun (a b : A) (x y : G) => sym a b (x * (col a b).symm y)
  have hb : ∀ a b, Resolution (block a b) (fun v x => col a b (f x * v)) := by
    intro a b
    exact group_block _ _ (sym a b) (by intros; simp [block]) f hf hp
  have hh := block_resolution op t block _ ht hb
  have he : ∀ x y : A × G,
      e (op x.1 y.1, block x.1 y.1 x.2 y.2) = op' (e x) (e y) := by
    rintro ⟨a,x⟩ ⟨b,z⟩
    obtain ⟨y,rfl⟩ := (col a b).surjective z
    simpa [block] using (h a b x y).symm
  exact ⟨_, transport_resolution _ _ e he _ hh⟩
end

end ReesResolve

#print axioms ReesResolve.block_resolution
#print axioms ReesResolve.transport_resolution
#print axioms ReesResolve.group_block
#print axioms ReesResolve.lift_resolution

#print axioms ReesResolve.Resolution
