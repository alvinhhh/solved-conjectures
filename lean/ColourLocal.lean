import ColourTransfer

namespace ColourPatch

variable {V C : Type} [DecidableEq V] {G : SimpleGraph V}
variable {s : Finset C} {X Y : C → Finset V}

private abbrev LocalSlot (s : Finset C) (X : C → Finset V) (v : V) :=
  ↥(s.filter fun i => v ∈ X i)

private abbrev LocalCopies (s : Finset C) (X : C → Finset V) :=
  Σ v, LocalSlot s X v

private def assignSlot (e : ∀ v, LocalSlot s X v ≃ LocalSlot s Y v)
    (x : LocalCopies s X) : ↥s :=
  ⟨(e x.1 x.2).val, (Finset.mem_filter.mp (e x.1 x.2).property).1⟩

private theorem assignSlot_mem (e : ∀ v, LocalSlot s X v ≃ LocalSlot s Y v)
    (x : LocalCopies s X) : x.1 ∈ Y (assignSlot e x).val :=
  (Finset.mem_filter.mp (e x.1 x.2).property).2

private theorem assignSlot_proper (e : ∀ v, LocalSlot s X v ≃ LocalSlot s Y v)
    (hy : ∀ i ∈ s, Independent G (Y i)) :
    Proper G Sigma.fst (assignSlot e) := by
  intro x y h
  constructor
  · obtain ⟨u, a⟩ := x
    obtain ⟨v, b⟩ := y
    intro huv
    change u = v at huv
    subst v
    have hval := congrArg Subtype.val h
    have hab : a = b := (e u).injective (Subtype.ext hval)
    rw [hab]
  · have hx := assignSlot_mem e x
    rw [h] at hx
    exact hy _ (assignSlot e y).property _ hx _ (assignSlot_mem e y)

private theorem assignSlot_uses [Fintype V] [DecidableEq C]
    (e : ∀ v, LocalSlot s X v ≃ LocalSlot s Y v) :
    uses Sigma.fst (fun x => (assignSlot e x).val) = restrictTo s Y := by
  funext i
  apply Finset.ext
  intro v
  rw [mem_uses]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rw [restrictTo, ite_eq_left (assignSlot e x).property]
    exact assignSlot_mem e x
  · intro hv
    by_cases hi : i ∈ s
    · rw [restrictTo, ite_eq_left hi] at hv
      let a : LocalSlot s Y v := ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩⟩
      refine ⟨⟨v, (e v).symm a⟩, ?_, rfl⟩
      have hval := congrArg Subtype.val ((e v).apply_symm_apply a)
      exact hval
    · rw [restrictTo, ite_eq_right hi] at hv
      exact (Finset.notMem_empty v hv).elim

private theorem spare_fibre_lt {U : Type} [Fintype U] [Fintype C]
    {p : U → V} {g : U → C} (hg : Proper G p g) (hsp : Spare g) (v : V) :
    Fintype.card {x // p x = v} < Fintype.card C := by
  obtain ⟨i, hi⟩ := hsp
  apply Fintype.card_lt_of_injective_not_surjective (fun x : {x // p x = v} => g x.val)
  · intro x y h
    exact Subtype.ext ((hg x.val y.val h).1 (x.property.trans y.property.symm))
  · intro h
    obtain ⟨x, hx⟩ := h i
    exact hi x.val hx

private theorem project_local_walk {U : Type} [Fintype U] [DecidableEq C]
    {p : U → V} {f g : U → ↥s} (h : Walk G p f g) :
    Route (Independent G) s (uses p fun x => (f x).val) (uses p fun x => (g x).val) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ step ih =>
    obtain ⟨ha, hb, x, hd, hr⟩ := step
    have hm : Move G p (fun y => (a y).val) (fun y => (b y).val) :=
      ⟨fun y z he => ha y z (Subtype.ext he), fun y z he => hb y z (Subtype.ext he),
        x, fun he => hd (Subtype.ext he), fun y hy => congrArg Subtype.val (hr y hy)⟩
    exact .tail ih (project_move hm (fun y => (a y).property) (fun y => (b y).property))

theorem local_routes {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]
    {G : SimpleGraph V} {B : ℕ} (ht : Test G B) : shortRoutes (Independent G) B C := by
  intro s X Y hs hx hy hb hc hsp
  let p : LocalCopies s X → V := Sigma.fst
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨i, hi, hv⟩ := hc v
    exact ⟨⟨v, ⟨i, Finset.mem_filter.mpr ⟨hi, hv⟩⟩⟩, rfl⟩
  let d : ∀ v, LocalSlot s X v ≃ LocalSlot s X v := fun _ => Equiv.refl _
  let e : ∀ v, LocalSlot s X v ≃ LocalSlot s Y v := fun v =>
    Fintype.equivOfCardEq (by
      simp only [LocalSlot, Fintype.card_coe]
      simpa only [count, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using hb v)
  have hf : Proper G p (assignSlot d) := assignSlot_proper d hx
  have hg : Proper G p (assignSlot e) := assignSlot_proper e hy
  have spare : Spare (assignSlot e) := by
    obtain ⟨i, hi, hempty⟩ := hsp
    refine ⟨⟨i, hi⟩, ?_⟩
    intro x he
    have hv := assignSlot_mem e x
    rw [he] at hv
    change x.1 ∈ Y i at hv
    rw [hempty] at hv
    exact Finset.notMem_empty _ hv
  have hcard : Fintype.card ↥s ≤ B := by
    rw [Fintype.card_coe]
    exact hs
  have conn := ht (LocalCopies s X) ↥s p hp hcard
    (fun v => lt_of_lt_of_le (spare_fibre_lt hg spare v) hcard)
  have walk := conn ⟨assignSlot e, hg, spare⟩ (assignSlot d) (assignSlot e) hf hg
  rw [← assignSlot_uses d, ← assignSlot_uses e]
  exact project_local_walk walk

end ColourPatch
