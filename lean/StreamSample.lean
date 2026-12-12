import StreamLocal
import StreamUnique
import StreamLayout
import WeightedAnswer

/-! Construct all the sample data for the weighted finite reduction, using
one reference letter and every other letter in parallel. -/
noncomputable section
namespace BinomialRows.Stream
open Weighted
variable {α : Type*} [LinearOrder α] [Fintype α] {z : α} {n d P r ℓ : ℕ} [Fact P.Prime]

theorem make_samples (h : Layout (Fintype.card (Other z)) d n r ℓ)
    (hp : n^(d+1) < P) :
    ∃ (u l : ℕ → Grid z d P → List α) (f : ℕ → Grid z d P → ℕ),
      Samples u l f r n d ℓ (packFactor (Fintype.card α - 1) d)
        (tailPower (Fintype.card α - 1) d) (multiplier (Fintype.card α - 1) d*r) ∧
      ∀ c, UniqueClass (d+2) (u r c) := by
  let p := Fintype.card (Other z)
  let B := blockSize p d ℓ
  let C := width d ℓ
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) h.span
  have hb : r*B ≤ n := h.cuts
  choose w hw hu using fun c : Grid z d P => unique_grid n h.order c
  let u (b) (c : Grid z d P) := takeTo n r B b (w c)
  let l (b) (c : Grid z d P) := piece n r B b (w c)
  let σ (b) (c : Grid z d P) := slot z C (u b c)
  have hcell (b : ℕ) (hi : b < r) (c : Grid z d P) :
      Contains z (σ b c*C) C (u b c) (l b c) := (hw c).cell hb hi hc le_rfl
  have hsize (b) (c : Grid z d P) : (u b c).length = cut n r B b :=
    cut_size hb (hw c).long.le b
  have step (b : ℕ) (hi : b < r) (c) : u (b+1) c = u b c ++ l b c := cut_append hb hi _
  have hslot (b) (hi : b < r) (c) : σ b c*C + C ≤ n := by
    apply (hcell b hi c).inside
    rw [← step b hi,hsize]
    exact cut_length hb _
  let f := fun b c => height n (σ b c*C) ℓ h.span c
  refine ⟨u,l,f,?_,?_⟩
  swap
  · intro c
    apply UniqueClass.initial (v:=(w c).drop (cut n r B r))
    rw [show u r c = (w c).take (cut n r B r) from rfl,List.take_append_drop]
    exact hu c
  unfold Samples
  rw [← other_size z]
  refine ⟨h.positive,h.bits,h.size,step,?_,?_,?_,?_⟩
  · intro c
    refine ⟨by rw [hsize,cut,ite_eq_right (Nat.lt_irrefl _)],?_⟩
    apply least_prefix (by omega : 1 ≤ d+2) _ ((w c).drop (cut n r B r))
    rw [show u r c = (w c).take (cut n r B r) from rfl, List.take_append_drop]
    exact (hw c).least
  · intro b _ c e
    rw [hsize,hsize]
  · intro b hi c
    apply local_estimate h.span h.order h.within h.power hp.le (u b) (l b) c
      (fun e => (hsize b e).trans (hsize b c).symm) _ (hcell b hi c) (hslot b hi c)
    intro e
    refine ⟨(w e).drop (cut n r B (b+1)),?_⟩
    rw [← step b hi,show u (b+1) e = (w e).take (cut n r B (b+1)) from rfl,
      List.take_append_drop]
    exact hw e
  · apply coded_tail h.span h.order ((Nat.le_self_pow (Nat.succ_ne_zero d) n).trans_lt hp)
      h.slots σ hslot
    intro i j hij hj c
    exact slot_strict hb (fun b hi => hcell b hi c) hc hij hj

end BinomialRows.Stream

#print axioms BinomialRows.Stream.make_samples
