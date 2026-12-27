import SevenLevels

/-! Index triples in the four-point component by their missing points. -/
namespace SevenCoupons
noncomputable section
open Finset

def label (x : Triple) (i : Point) : Triple :=
  if h : i ∈ rest x then
    ⟨(rest x).erase i, by rw [card_erase_of_mem h,rest_four]⟩
  else x

theorem label_val (x : Triple) {i : Point} (hi : i ∈ rest x) :
    (label x i).val = (rest x).erase i := by
  simp [label,hi]

theorem label_apart (x : Triple) {i : Point} (hi : i ∈ rest x) :
    meet x (label x i) = 0 := by
  rw [← rest_iff,label_val x hi]
  exact erase_subset _ _

theorem label_other (x : Triple) {i : Point} (hi : i ∈ rest x) :
    label x i ≠ x := by
  intro he
  have h := label_apart x hi
  rw [he,meet_self] at h
  omega

theorem label_distinct (x : Triple) {i j : Point} (hi : i ∈ rest x)
    (hj : j ∈ rest x) (hne : i ≠ j) : label x i ≠ label x j := by
  intro he
  have hm : i ∈ (label x j).val := by
    rw [label_val x hj]
    exact mem_erase.mpr ⟨hne,hi⟩
  rw [← he,label_val x hi] at hm
  exact notMem_erase _ _ hm

theorem label_exists (x y : Triple) (h : meet x y = 0) :
    ∃ i ∈ rest x, label x i = y := by
  have hs := (rest_iff x y).mpr h
  have hc : (rest x \ y.val).card = 1 := by
    rw [card_sdiff_of_subset hs,rest_four,y.property]
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (show i ∈ rest x \ y.val from hi.symm ▸ mem_singleton_self _)
  refine ⟨i,hm,Subtype.ext ?_⟩
  rw [label_val x hm]
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    exact mem_erase.mpr ⟨fun h => hn (h ▸ hj),hs hj⟩
  · rw [card_erase_of_mem hm,rest_four,y.property]

theorem partition_avg (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x)
    (f : Law) :
    avg p f = p x * f x + ∑ i ∈ rest x, p (label x i) * f (label x i) := by
  let u (z : Triple) (i : Point) := mass (label x i) z * f (label x i)
  let g : Law := fun z => mass x z * f x + ∑ i ∈ rest x, u z i
  have hg : avg p f = avg p g := by
    apply avg_active _ _ _ hp
    intro z hz
    by_cases h : z = x
    · subst z
      have h0 : ∑ i ∈ rest x, u x i = 0 := by
        apply sum_eq_zero
        intro i hix
        simp [u,mass,label_other x hix]
      simp only [g,h0,add_zero]
      simp [mass]
    obtain ⟨i,hix,he⟩ := label_exists x z (hi z hz h)
    have ht : ∑ j ∈ rest x, u z j = f z := by
      rw [sum_eq_single_of_mem i hix]
      · simp [u,mass,he]
      intro j hj hji
      have hd : label x j ≠ z := he ▸ label_distinct x hj hix hji
      simp [u,mass,hd]
    simp only [g,ht]
    simp [mass,Ne.symm h]
  rw [hg]
  unfold g
  rw [avg_add,avg_times,avg_mass,avg_sum p (rest x) u]
  simp only [u,avg_times,avg_mass]

theorem partition_total (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x) :
    ∑ i ∈ rest x, p (label x i) = 1 - p x := by
  have h := partition_avg p hp x hi (fun _ => 1)
  simp only [avg_const p hp.total,mul_one] at h
  linarith

theorem label_inter (x : Triple) (s : Region) (hs : s ⊆ rest x)
    {i : Point} (hi : i ∈ rest x) :
    s ∩ (label x i).val = s.erase i := by
  rw [label_val x hi]
  ext j
  simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hs h.2⟩⟩

theorem partition_step (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x)
    (V : Value) (he : V ∅ = 0) (s : Region) (hs : s ⊆ rest x) :
    transit p V s = ∑ i ∈ rest x, p (label x i) * V (s.erase i) := by
  have h0 : s ∩ x.val = ∅ := by
    ext i
    simp only [mem_inter,notMem_empty,iff_false]
    exact fun h => (mem_sdiff.mp (hs h.1)).2 h.2
  rw [transit,partition_avg p hp x hi,h0,he,mul_zero,zero_add]
  exact sum_congr rfl fun i hin => by rw [label_inter x s hs hin]

theorem partition_loss (p : Law) (hp : Distribution p) (x : Triple) (hi : Isolated p x)
    (V : Value) (he : V ∅ = 0) (s : Region) (hs : s ⊆ rest x) :
    loss p V s = p x * V s + ∑ i ∈ s, p (label x i) * (V s - V (s.erase i)) := by
  let u : Point → ℝ := fun i => p (label x i) * (V s - V (s.erase i))
  have ha : ∑ i ∈ s, u i = ∑ i ∈ rest x, u i := by
    refine sum_subset hs ?_
    intro i _ hn
    simp [u,erase_eq_of_notMem hn]
  change loss p V s = p x * V s + ∑ i ∈ s, u i
  rw [ha,loss,partition_step p hp x hi V he s hs]
  unfold u
  simp only [mul_sub,sum_sub_distrib,← sum_mul,partition_total p hp x hi]
  ring

end
end SevenCoupons
