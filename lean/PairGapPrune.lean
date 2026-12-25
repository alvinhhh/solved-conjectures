import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Finite counting in the original order on rotation labels. -/
namespace PairGap

open Finset
open scoped Classical
noncomputable section
variable {R : Type*}

def Independent (r : R → R → Prop) (s : Finset R) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬r x y

def choices (r : R → R → Prop) (s : Finset R) : Finset (Finset R) :=
  s.powerset.filter (Independent r)

theorem mem_choices {r : R → R → Prop} {s u : Finset R} :
    u ∈ choices r s ↔ u ⊆ s ∧ Independent r u := by
  simp [choices]

theorem Independent.mono {r : R → R → Prop} {s u : Finset R}
    (h : Independent r s) (hs : u ⊆ s) : Independent r u :=
  fun x hx y hy => h x (hs hx) y (hs hy)

private def code (x y : R) (u : Finset R) : Option Bool :=
  if x ∈ u then some true else if y ∈ u then some false else none

private theorem decode {x y : R} {u v : Finset R}
    (hu : x ∈ u → y ∉ u) (hv : x ∈ v → y ∉ v)
    (he : code x y u = code x y v) :
    (x ∈ u ↔ x ∈ v) ∧ (y ∈ u ↔ y ∈ v) := by
  unfold code at he
  split_ifs at he <;> simp_all

private theorem omit_two {r : R → R → Prop} (s : Finset R) {x y : R}
    (hne : x ≠ y) (hxy : r x y) :
    (choices r s).card ≤ (choices r ((s.erase x).erase y)).card * 3 := by
  let small := (s.erase x).erase y
  let f : Finset R → Finset R × Option Bool := fun u => (u ∩ small, code x y u)
  have bound : (choices r s).card ≤
      ((choices r small) ×ˢ (univ : Finset (Option Bool))).card := by
    apply card_le_card_of_injOn f
    · intro u hu
      exact mem_product.mpr ⟨mem_choices.mpr ⟨inter_subset_right,
        (mem_choices.mp hu).2.mono inter_subset_left⟩, mem_univ _⟩
    · intro u hu v hv he
      obtain ⟨us, iu⟩ := mem_choices.mp hu
      obtain ⟨vs, iv⟩ := mem_choices.mp hv
      obtain ⟨hx,hy⟩ := decode (fun h k => iu x h y k hne hxy)
        (fun h k => iv x h y k hne hxy) (congrArg Prod.snd he)
      ext z
      by_cases zx : z = x
      · exact zx ▸ hx
      by_cases zy : z = y
      · exact zy ▸ hy
      have hi : u ∩ small = v ∩ small := congrArg Prod.fst he
      have hz : z ∈ u ∩ small ↔ z ∈ v ∩ small := by rw [hi]
      simp only [small, mem_inter, mem_erase] at hz
      exact ⟨fun h => (hz.mp ⟨h, zy, zx, us h⟩).1, fun h => (hz.mpr ⟨h, zy, zx, vs h⟩).1⟩
  simpa [small, card_product] using bound

/-- Repeatedly delete both ends of a conflicting pair. All surviving labels are
independent for the original relation, including any transitive comparisons. -/
theorem prune (r : R → R → Prop) (s : Finset R) :
    ∃ g ⊆ s, Independent r g ∧ ∃ p : ℕ, g.card + 2 * p = s.card ∧
      4 ^ p * (choices r s).card ≤ 3 ^ p * 2 ^ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : Independent r s
    · refine ⟨s, Subset.rfl, hs, 0, by simp, ?_⟩
      simpa [choices] using (card_le_card (filter_subset (Independent r) s.powerset))
    unfold Independent at hs
    push Not at hs
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := hs
    let t := (s.erase x).erase y
    have ts : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
    have tc : t.card + 2 = s.card := by
      have hy' : y ∈ s.erase x := mem_erase.mpr ⟨Ne.symm hne, hy⟩
      unfold t
      have e₁ := card_erase_add_one hx
      have e₂ := card_erase_add_one hy'
      omega
    obtain ⟨g, hg, hi, p, hc, hb⟩ := ih t
      (ssubset_iff_of_subset ts |>.mpr ⟨x, hx, by simp [t]⟩)
    refine ⟨g, hg.trans ts, hi, p + 1, by omega, ?_⟩
    calc
      _ ≤ 4 ^ (p+1) * ((choices r t).card * 3) :=
        Nat.mul_le_mul_left _ (omit_two s hne hxy)
      _ = 12 * (4 ^ p * (choices r t).card) := by rw [pow_succ]; ring
      _ ≤ 12 * (3 ^ p * 2 ^ t.card) := Nat.mul_le_mul_left 12 hb
      _ = _ := by rw [← tc, pow_add, pow_succ]; ring

private theorem restrict_count (r e : R → R → Prop) (s t : Finset R)
    (imp : ∀ x ∈ s, ∀ y ∈ s, e x y → r x y) :
    (choices r s).card ≤ (choices r t).card * (choices e (s \ t)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun v => (v ∩ t, v \ t))
  · intro v hv
    obtain ⟨vs, hi⟩ := mem_choices.mp hv
    refine mem_product.mpr ⟨mem_choices.mpr ⟨inter_subset_right, hi.mono inter_subset_left⟩,
      mem_choices.mpr ⟨?_, ?_⟩⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨vs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · intro x hx y hy hne hxy
      exact hi x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne (imp x (vs (mem_sdiff.mp hx).1) y (vs (mem_sdiff.mp hy).1) hxy)
  · intro v _ w _ he
    have h₁ : v ∩ t = w ∩ t := congrArg Prod.fst he
    have h₂ : v \ t = w \ t := congrArg Prod.snd he
    ext x
    by_cases hx : x ∈ t
    · simpa [hx] using (show x ∈ v ∩ t ↔ x ∈ w ∩ t by rw [h₁])
    · simpa [hx] using (show x ∈ v \ t ↔ x ∈ w \ t by rw [h₂])

private theorem expand_count (e : R → R → Prop) {s t : Finset R}
    (sub : t ⊆ s) (free : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ∈ t ∨ y ∈ t → ¬ e x y) :
    2 ^ t.card * (choices e (s \ t)).card ≤ (choices e s).card := by
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn (fun v => v.1 ∪ v.2)
  · rintro ⟨a,b⟩ hv
    obtain ⟨ha,hb⟩ := mem_product.mp hv
    have at' : a ⊆ t := mem_powerset.mp ha
    obtain ⟨bs,ib⟩ := mem_choices.mp hb
    have allS : a ∪ b ⊆ s := union_subset (at'.trans sub) (bs.trans sdiff_subset)
    refine mem_choices.mpr ⟨allS, ?_⟩
    intro x hx y hy hne
    rcases mem_union.mp hx with xa | xb
    · exact free x (allS hx) y (allS hy) hne (.inl (at' xa))
    rcases mem_union.mp hy with ya | yb
    · exact free x (allS hx) y (allS hy) hne (.inr (at' ya))
    exact ib x xb y yb hne
  · rintro ⟨a,b⟩ hv ⟨c,d⟩ hw (he : a ∪ b = c ∪ d)
    have ha : a ⊆ t := mem_powerset.mp (mem_product.mp hv).1
    have hc : c ⊆ t := mem_powerset.mp (mem_product.mp hw).1
    have hb : b ⊆ s \ t := (mem_choices.mp (mem_product.mp hv).2).1
    have hd : d ⊆ s \ t := (mem_choices.mp (mem_product.mp hw).2).1
    apply Prod.ext
    · change a = c
      ext x
      have h := show x ∈ a ∪ b ↔ x ∈ c ∪ d by rw [he]
      simp only [mem_union] at h
      exact ⟨fun k => (h.mp (.inl k)).resolve_right (fun l => (mem_sdiff.mp (hd l)).2 (ha k)),
        fun k => (h.mpr (.inl k)).resolve_right (fun l => (mem_sdiff.mp (hb l)).2 (hc k))⟩
    · change b = d
      ext x
      have h := show x ∈ a ∪ b ↔ x ∈ c ∪ d by rw [he]
      simp only [mem_union] at h
      exact ⟨fun k => (h.mp (.inr k)).resolve_left (fun l => (mem_sdiff.mp (hb k)).2 (hc l)),
        fun k => (h.mpr (.inr k)).resolve_left (fun l => (mem_sdiff.mp (hd k)).2 (ha l))⟩

theorem prune_count (r e : R → R → Prop) {s t : Finset R}
    (imp : ∀ x ∈ s, ∀ y ∈ s, e x y → r x y)
    (sub : t ⊆ s) (free : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x ∈ t ∨ y ∈ t → ¬ e x y) :
    ∃ g ⊆ t, Independent r g ∧ ∃ p : ℕ, g.card + 2 * p = t.card ∧
      4 ^ p * (choices r s).card ≤ 3 ^ p * (choices e s).card := by
  obtain ⟨g, hg, hi, p, hc, hb⟩ := prune r t
  refine ⟨g, hg, hi, p, hc, ?_⟩
  calc
    _ ≤ 4 ^ p * ((choices r t).card * (choices e (s \ t)).card) :=
      Nat.mul_le_mul_left _ (restrict_count r e s t imp)
    _ ≤ 3 ^ p * (2 ^ t.card * (choices e (s \ t)).card) := by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hb
    _ ≤ _ := Nat.mul_le_mul_left _ (expand_count e sub free)
end
end PairGap

#print axioms PairGap.Independent
#print axioms PairGap.choices
#print axioms PairGap.mem_choices
#print axioms PairGap.Independent.mono
#print axioms PairGap.prune
#print axioms PairGap.prune_count
