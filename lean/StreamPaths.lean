import StreamThin

/-! A continuation test may depend on the cut as well as the current
color. It need only give valid completions and follow the chosen paths. -/
noncomputable section
namespace BinomialRows.Stream
open Weighted Finset
open scoped Classical

variable {ι α σ : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Fintype α]
variable {n d γ ℓ K u A r S : ℕ} {L : List α → Prop}
variable {p w : ℕ → ι → List α} {h : ℕ → ι → ℕ}

omit [Fintype ι] [Nonempty ι] [LinearOrder α] [Fintype α] in
theorem prefix_len (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, (p r i).length = n) (b : ℕ) (hb : b ≤ r) (i : ι) :
    (p b i).length ≤ n := by
  induction hb using Nat.decreasingInduction with
  | self => exact (hf i).le
  | of_succ b hb ih =>
    rw [hp b hb i,List.length_append] at ih
    omega

theorem continuation (hs : Samples p w h r n d ℓ K u A)
    (hg : (sectionWords L n).card ≤ (2^γ)^r)
    (c : ℕ → ι → σ) (R : ℕ → σ → List α → Prop)
    (hv : ∀ b, b < r → ∃ V : Finset σ, V.card ≤ S ∧ ∀ i, c b i ∈ V)
    (hsound : ∀ b, b ≤ r → ∀ i (z : List α), (p b i).length + z.length = n →
      R b (c b i) z → L (p b i ++ z))
    (hstep : ∀ b, b < r → ∀ i (z : List α), (p (b+1) i).length + z.length = n →
      R (b+1) (c (b+1) i) z → R b (c b i) (w b i ++ z))
    (hfinal : ∀ i, R r (c r i) []) :
    n ^ ((2*d+1)*(Fintype.card α - 1)) ≤ 2^γ * S * loss d (Fintype.card α-1) A K u := by
  obtain ⟨hn,hr,hsize,hp,hf,hlen,hm,ht⟩ := hs
  let T (b : ℕ) (i : ι) := ((sectionWords L n).image
    (fun a => a.drop (p b i).length)).filter
      (fun z => (p b i).length + z.length = n ∧ R b (c b i) z)
  have mem (b : ℕ) (hb : b ≤ r) (i : ι) (z : List α) :
      z ∈ T b i ↔ (p b i).length + z.length = n ∧ R b (c b i) z := by
    refine ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨?_,hz⟩⟩
    exact mem_image.mpr ⟨p b i ++ z,section_mem.mpr ⟨by rw [List.length_append,hz.1],
      hsound b hb i z hz.1 hz.2⟩,List.drop_left⟩
  have sub (b : ℕ) (hb : b < r) (i : ι) (z : List α) (hz : z ∈ T (b+1) i) :
      w b i ++ z ∈ T b i := by
    obtain ⟨hl,ha⟩ := (mem _ hb i z).mp hz
    refine (mem b hb.le i _).mpr ⟨?_,hstep b hb i z hl ha⟩
    rw [hp b hb i,List.length_append,Nat.add_assoc] at hl
    rw [List.length_append,hl]
  have nonempty (b : ℕ) (hb : b ≤ r) (i : ι) : (T b i).Nonempty := by
    induction hb using Nat.decreasingInduction with
    | self => exact ⟨[],(mem r le_rfl i []).mpr ⟨(hf i).1,hfinal i⟩⟩
    | of_succ b hb ih =>
      obtain ⟨z,hz⟩ := ih
      exact ⟨_,sub b hb i z hz⟩
  have width (b : ℕ) (hb : b < r) : (univ.image (c b)).card ≤ S := by
    obtain ⟨V,hV,hc⟩ := hv b hb
    apply le_trans _ hV
    apply card_le_card
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hc i
  have eq (b : ℕ) (hb : b < r) (i j : ι) (he : c b i = c b j) :
      T b i = T b j := by
    ext z
    rw [mem _ hb.le,mem _ hb.le,hlen b hb.le i j,he]
  have len (b : ℕ) (hb : b < r) (i j : ι) : (w b i).length = (w b j).length := by
    have he := hlen (b+1) hb i j
    rw [hp b hb i,hp b hb j,List.length_append,List.length_append,hlen b hb.le i j] at he
    exact Nat.add_left_cancel he
  have bound := path_bound r S (sectionWords L n).card c w T nonempty
    (fun _ => (card_filter_le _ _).trans card_image_le) width eq sub len
  have hr' : 0 < r := by
    by_contra! hx
    rw [show r = 0 by omega,Nat.pow_zero] at hr
    omega
  let m := Fintype.card α - 1
  have hprod := product_bound _ h r ((ℓ ^ upper_degree d) ^ m)
    ((K * n ^ lower_degree d) ^ m) ((d+2)*m) (u+3) hm (tail_sum hr' h ht)
  have hh := absorb hr' hg (Weighted.scale Fintype.card_pos bound hprod)
  have hpow : (K * n ^ lower_degree d) ^ m * 2 ^ ((d+2)*m*(u+3)) =
      (K * 2 ^ ((d+2)*(u+3)) * n ^ lower_degree d) ^ m := by
    rw [show (d+2)*m*(u+3) = (d+2)*(u+3)*m by ac_rfl, Nat.pow_mul 2 _ m, ← Nat.mul_pow]
    congr 1
    ac_rfl
  rw [hpow] at hh
  exact degree (E := upper_degree d) (D := lower_degree d) hn hsize (triangular_gap d) hh

end BinomialRows.Stream

#print axioms BinomialRows.Stream.prefix_len
#print axioms BinomialRows.Stream.continuation
