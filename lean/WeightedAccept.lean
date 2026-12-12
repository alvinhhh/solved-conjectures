import WeightedPath
import RowsMachine
import Mathlib.Computability.NFA

namespace BinomialRows.Weighted

open Finset

private lemma extend_run {α σ : Type*} (M : NFA α σ) {S : Set σ} {q : σ}
    {u v : List α} (hu : q ∈ M.evalFrom S u) (hv : v ∈ M.acceptsFrom {q}) :
    u ++ v ∈ M.acceptsFrom S := by
  obtain ⟨t, ht, hv'⟩ := M.mem_acceptsFrom.mp hv
  rw [M.append_mem_acceptsFrom]
  exact M.mem_acceptsFrom.mpr ⟨t, ht, M.mem_evalFrom_iff_exists.mpr ⟨q, hu, hv'⟩⟩

private noncomputable def runTails {α σ : Type*} [LinearOrder α] [Fintype α]
    (k n l : ℕ) (M : NFA α σ) (q : σ) : Finset (List α) := by
  classical
  exact (univ.image (fun s : Slice α k n => s.val.drop l)).filter
    (fun z => l + z.length = n ∧ z ∈ M.acceptsFrom {q})

private lemma mem_runTails {α σ : Type*} [LinearOrder α] [Fintype α]
    (k n : ℕ) (M : NFA α σ) (hM : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least k v))
    (u : List α) (q : σ) (hu : q ∈ M.eval u) (z : List α) :
    z ∈ runTails k n u.length M q ↔ u.length + z.length = n ∧ z ∈ M.acceptsFrom {q} := by
  classical
  constructor
  · exact fun hz => (mem_filter.mp hz).2
  · intro hz
    have hlen : (u ++ z).length = n := by rw [List.length_append, hz.1]
    have hmin : Least k (u ++ z) := (hM _ hlen).mp (extend_run M hu hz.2)
    apply mem_filter.mpr
    refine ⟨?_, hz⟩
    exact mem_image.mpr ⟨⟨u ++ z, hlen, hmin⟩, mem_univ _, List.drop_left⟩

private lemma all_nonempty {ι α : Type*} (r : ℕ)
    (T : ℕ → ι → Finset (List α)) (w : ℕ → ι → List α)
    (ht : ∀ i, [] ∈ T r i)
    (hstep : ∀ b, b < r → ∀ i, ∀ z ∈ T (b + 1) i, w b i ++ z ∈ T b i) :
    ∀ b, b ≤ r → ∀ i, (T b i).Nonempty := by
  suffices h : ∀ d b, b + d = r → ∀ i, (T b i).Nonempty from
    fun b hb => h (r - b) b (by omega)
  intro d
  induction d with
  | zero =>
    intro b hb i
    have h : b = r := by omega
    subst b
    exact ⟨[], ht i⟩
  | succ d ih =>
    intro b hb i
    obtain ⟨z, hz⟩ := ih (b + 1) (by omega) i
    exact ⟨_, hstep b (by omega) i z hz⟩

theorem run_bound {ι α σ : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Fintype α]
    [Fintype σ] (r k n : ℕ) (p w : ℕ → ι → List α) (M : NFA α σ)
    (hM : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least k v))
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, (p r i).length = n)
    (hlen : ∀ b, b ≤ r → ∀ i j, (p b i).length = (p b j).length)
    (c : ℕ → ι → σ)
    (hc : ∀ b, b ≤ r → ∀ i, c b i ∈ M.eval (p b i))
    (hstep : ∀ b, b < r → ∀ i, c (b+1) i ∈ M.evalFrom {c b i} (w b i))
    (hend : ∀ i, c r i ∈ M.accept) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      Fintype.card σ ^ (Fintype.card ι * r) * capacity (Fintype.card α) k n ^ Fintype.card ι *
      (∏ b ∈ Finset.range r, ∏ i, freq (w b) i) := by
  classical
  let T := fun b i => runTails k n (p b i).length M (c b i)
  have hmem := fun b hb i => mem_runTails k n M hM (p b i) (c b i) (hc b hb i)
  have ht : ∀ i, [] ∈ T r i := by
    intro i
    refine (hmem r le_rfl i []).mpr ⟨hf i, ?_⟩
    exact M.nil_mem_acceptsFrom.mpr ⟨c r i, Set.mem_singleton _, hend i⟩
  have hsub : ∀ b, b < r → ∀ i, ∀ z ∈ T (b + 1) i, w b i ++ z ∈ T b i := by
    intro b hb i z hz
    obtain ⟨hl, ha⟩ := (hmem (b + 1) hb i z).mp hz
    refine (hmem b hb.le i _).mpr ⟨?_, extend_run M (hstep b hb i) ha⟩
    rw [hp b hb i, List.length_append, Nat.add_assoc] at hl
    rw [List.length_append, hl]
  refine path_bound r (Fintype.card σ) (capacity (Fintype.card α) k n) c w T
    (all_nonempty r T w ht hsub) ?_ ?_ ?_ hsub ?_
  · intro i
    unfold T runTails
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ]
    exact class_upper α k n
  · intro b _
    exact card_le_univ _
  · intro b hb i j hij
    unfold T
    rw [hlen b hb.le i j, hij]
  · intro b hb i j
    have h := hlen (b + 1) hb i j
    rw [hp b hb i, hp b hb j, List.length_append, List.length_append, hlen b hb.le i j] at h
    exact Nat.add_left_cancel h

end BinomialRows.Weighted
