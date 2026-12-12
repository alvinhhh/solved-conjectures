import WeightedPath
import RowsMachine

namespace BinomialRows.Weighted

open Finset

private noncomputable def exactTails {α : Type*} [LinearOrder α] [Fintype α]
    (k n : ℕ) (a : List α) : Finset (List α) := by
  classical
  exact (univ.image (fun s : Slice α k n => s.val.drop a.length)).filter
    (fun z => (a ++ z).length = n ∧ Least k (a ++ z))

private theorem mem_exactTails {α : Type*} [LinearOrder α] [Fintype α]
    (k n : ℕ) (a z : List α) :
    z ∈ exactTails k n a ↔ (a ++ z).length = n ∧ Least k (a ++ z) := by
  classical
  constructor
  · intro hz
    exact (mem_filter.mp hz).2
  · intro hz
    apply mem_filter.mpr
    refine ⟨?_, hz⟩
    exact mem_image.mpr ⟨⟨a ++ z, hz⟩, mem_univ _, List.drop_left⟩

private theorem exactTails_card {α : Type*} [LinearOrder α] [Fintype α]
    (k n : ℕ) (a : List α) :
    (exactTails k n a).card ≤ capacity (Fintype.card α) k n := by
  classical
  let f : ↥(exactTails k n a) → Slice α k n :=
    fun z => ⟨a ++ z.val, (mem_exactTails k n a z.val).mp z.property⟩
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact List.append_cancel_left (congrArg Subtype.val h)
  have hc := (Fintype.card_le_of_injective f hi).trans (class_upper α k n)
  simpa only [Fintype.card_coe] using hc

private theorem bounded_words_finite {α : Type*} [Fintype α] (t : ℕ) :
    ({a : List α | a.length ≤ t} : Set (List α)).Finite := by
  let f : (Σ m : Fin (t + 1), Fin m.val → α) → List α :=
    fun s => List.ofFn s.2
  apply (Set.finite_range f).subset
  intro a ha
  exact ⟨⟨⟨a.length, Nat.lt_succ_of_le ha⟩, a.get⟩, List.ofFn_get a⟩

/-- A color need only determine admissible completions of a fixed total length.
The bound on the number of colors is required separately at each cut. -/
theorem colored_path {ι α γ : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    [Fintype α] [DecidableEq γ] (r k n S : ℕ)
    (p w : ℕ → ι → List α) (C : List α → γ)
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, (p r i).length = n ∧ Least k (p r i))
    (hlen : ∀ b, b ≤ r → ∀ i j, (p b i).length = (p b j).length)
    (hc : ∀ b, b < r → (∀ i, (p b i).length ≤ n) →
      (univ.image (fun i => C (p b i))).card ≤ S)
    (heq : ∀ a a' : List α, a.length = a'.length → C a = C a' →
      ∀ z : List α, (a ++ z).length = n → (Least k (a ++ z) ↔ Least k (a' ++ z))) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      S ^ (Fintype.card ι * r) *
        capacity (Fintype.card α) k n ^ Fintype.card ι *
          (∏ b ∈ range r, ∏ i, freq (w b) i) := by
  classical
  have hext : ∀ d b, b + d ≤ r → ∀ i, ∃ z, p (b + d) i = p b i ++ z := by
    intro d
    induction d with
    | zero =>
      intro b hb i
      exact ⟨[], by simp⟩
    | succ d ih =>
      intro b hb i
      obtain ⟨z, hz⟩ := ih b (by omega) i
      refine ⟨z ++ w (b + d) i, ?_⟩
      rw [show b + (d + 1) = (b + d) + 1 by omega,
        hp (b + d) (by omega) i, hz, List.append_assoc]
  have hpre : ∀ b, b ≤ r → ∀ i, ∃ z, p r i = p b i ++ z := by
    intro b hb i
    have h := hext (r - b) b (by omega) i
    simpa only [Nat.add_sub_of_le hb] using h
  have hplen : ∀ b, b ≤ r → ∀ i, (p b i).length ≤ n := by
    intro b hb i
    obtain ⟨z, hz⟩ := hpre b hb i
    have hh := (hf i).1
    rw [hz, List.length_append] at hh
    omega
  refine path_bound r S (capacity (Fintype.card α) k n)
    (fun b i => C (p b i)) w
    (fun b i => exactTails k n (p b i)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro b hb i
    obtain ⟨z, hz⟩ := hpre b hb i
    refine ⟨z, (mem_exactTails k n (p b i) z).mpr ?_⟩
    simpa only [← hz] using hf i
  · intro i
    exact exactTails_card k n (p 0 i)
  · exact fun b hb => hc b hb (hplen b hb.le)
  · intro b hb i j hij
    ext z
    rw [mem_exactTails, mem_exactTails]
    have he : (p b i ++ z).length = (p b j ++ z).length := by
      simp only [List.length_append, hlen b hb.le i j]
    rw [← he]
    exact and_congr_right fun hz => heq _ _ (hlen b hb.le i j) hij z hz
  · intro b hb i z hz
    apply (mem_exactTails k n (p b i) (w b i ++ z)).mpr
    have hh := (mem_exactTails k n (p (b + 1) i) z).mp hz
    simpa only [hp b hb i, List.append_assoc] using hh
  · intro b hb i j
    have hnext := hlen (b + 1) (by omega) i j
    rw [hp b hb i, hp b hb j] at hnext
    simp only [List.length_append] at hnext
    have hnow := hlen b hb.le i j
    omega

theorem rows_path {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Fintype α]
    (r k n H t : ℕ) (p w : ℕ → ι → List α)
    (hn : n ≤ t) (hn' : n ≤ H - t)
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, (p r i).length = n ∧ Least k (p r i))
    (hlen : ∀ b, b ≤ r → ∀ i j, (p b i).length = (p b j).length) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      rowCount α k H t ^ (Fintype.card ι * r) *
        capacity (Fintype.card α) k n ^ Fintype.card ι *
          (∏ b ∈ range r, ∏ i, freq (w b) i) := by
  classical
  refine colored_path r k n (rowCount α k H t) p w (residual k H t) hp hf hlen ?_ ?_
  · intro b _ hplen
    change (univ.image (fun i => residual k H t (p b i))).card ≤
      (residual k H t '' {a : List α | a.length ≤ t}).ncard
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard ?_ ((bounded_words_finite (α := α) t).image _)
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨p b i, (hplen i).trans hn, rfl⟩
  · intro a a' _ heq z hz
    have hzn : z.length ≤ H - t := by
      rw [List.length_append] at hz
      omega
    have hm : z ∈ residual k H t a ↔ z ∈ residual k H t a' := by rw [heq]
    exact ⟨fun h => (hm.mp ⟨hzn, h⟩).2, fun h => (hm.mpr ⟨hzn, h⟩).2⟩

end BinomialRows.Weighted
