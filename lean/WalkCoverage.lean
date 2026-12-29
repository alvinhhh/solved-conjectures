import WalkConductance

/-! Turn bounds on the first-step solution into a uniform lower bound
on the total incoming weight. The proof uses a finite iteration. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α}
variable {m : ℕ} {q H : α → α → ℝ} {x y : α}

lemma Fixed.rest_pos (hq : G.Fixed q) (hs : G.Short) (hy : y ∈ G.N x) :
    0 < G.rest q x y := by
  have hd : (2:ℝ) ≤ G.D x := by exact_mod_cast hs.many x (G.mem_of_adj hy)
  linarith only [hd,rest_lower hq.low hy]

lemma Fixed.balance (hq : G.Fixed q) (hs : G.Short) (hy : y ∈ G.N x) :
    q x y * (1 + G.rest q x y) = G.rest q x y := by
  have h := hq.rest_pos hs hy
  exact (eq_div_iff (by linarith : 1 + G.rest q x y ≠ 0)).mp (hq.law hy)

private lemma weight_step {X Y A D c u p : ℝ}
    (hy : 0 ≤ Y) (ha : 0 ≤ A) (hd : D ≤ 16*A) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hp : 1/8 ≤ p) (he : p*(1+A) = A)
    (hs : Y ≤ X + A*((1+c)*X+u) + D) :
    Y - p*((1+7/8*c)*Y+(u+16)) ≤ X := by
  by_cases hb : 7/8*Y ≤ X
  · have h1 : Y ≤ (1+7/8*c)*Y+(u+16) := by
      linarith only [mul_nonneg hc hy,hu]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hp] : 0 ≤ p)
    linarith only [hb,h2,mul_le_mul_of_nonneg_right hp hy]
  · apply le_of_mul_le_mul_left _ (by linarith only [ha] : 0 < 1+A)
    have h1 := congrArg (fun z : ℝ => z*((1+7/8*c)*Y+(u+16))) he
    have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge hb) (mul_nonneg ha hc)
    linarith only [hs,h1,h2,hd]

/-- The coefficient of the initial uncertainty is contracted at
every step. The additive cost grows at most linearly. -/
lemma Fixed.transfer (hq : G.Fixed q) (hs : G.Short) (f : α → ℝ)
    (hn : ∀ i ∈ G.V, 0 ≤ f i)
    (he : ∀ i ∈ G.V, ∑ w ∈ G.N i, f w ≤ (G.D i:ℝ)*(1+f i)) (t : ℕ) :
    ∀ i j, j ∈ G.N i →
      f j - q i j * ((1+7*(7/8)^t)*f j + 16*t) ≤ f i := by
  induction t with
  | zero =>
    intro i j hij
    have h1 := hn i (G.mem_of_adj hij)
    have h2 := hn j (G.sub i hij)
    norm_num
    linarith only [h1,mul_le_mul_of_nonneg_right (hq.low hij) h2]
  | succ t ih =>
    intro i j hij
    let c : ℝ := 7*(7/8)^t
    have hpow : (1:ℝ)+7*(7/8)^(t+1) = 1+7/8*c := by
      unfold c
      rw [pow_succ]
      ring
    have hu : (16:ℝ)*(↑(t+1) : ℝ) = 16*t + 16 := by push_cast; ring
    rw [hpow,hu]
    have hd : (2:ℝ) ≤ G.D i := by exact_mod_cast hs.many i (G.mem_of_adj hij)
    have hd' : (G.D i:ℝ) ≤ 16 * G.rest q i j := by
      linarith only [hd,rest_lower hq.low hij]
    refine weight_step (hn j (G.sub i hij)) (hq.rest_pos hs hij).le hd'
      (by unfold c; positivity) (by positivity) (hq.low hij) (hq.balance hs hij) ?_
    have h1 := he i (G.mem_of_adj hij)
    rw [← add_sum_erase _ _ hij] at h1
    have h2 : (∑ w ∈ (G.N i).erase j, (f i - q w i * ((1+c)*f i+16*t)))
        ≤ ∑ w ∈ (G.N i).erase j, f w :=
      sum_le_sum (fun w hw => ih w i (G.flip (mem_erase.mp hw).2))
    rw [sum_sub_distrib, sum_const,nsmul_eq_mul,← sum_mul] at h2
    have h3 : (((G.N i).erase j).card:ℝ)+1 = G.D i := by
      exact_mod_cast (card_erase_add_one hij)
    unfold rest
    linarith only [h1,h2,congrArg (fun z : ℝ => z*f i) h3]

lemma Fixed.target_transfer (hq : G.Fixed q) (hs : G.Short)
    (hy : y ∈ G.V) {h : α → ℝ} {M : ℝ} (e : G.Solution y h)
    (hw : ∀ x ∈ G.V, h x ≤ M) (t : ℕ) :
    (G.mass G.V:ℝ) - G.D y ≤ G.incoming q y * ((1+7*(7/8)^t)*M+16*t) := by
  let f : α → ℝ := fun z => M - h z
  have ht := G.target_sum hy e
  have hn : ∀ i ∈ G.V, 0 ≤ f i := fun i hi => sub_nonneg.mpr (hw i hi)
  have he : ∀ i ∈ G.V, ∑ w ∈ G.N i, f w ≤ (G.D i:ℝ)*(1+f i) := by
    intro i hi
    by_cases hiy : i = y
    · subst i
      unfold f
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      change (G.D y:ℝ) * _ - _ ≤ _
      rw [e.1]
      linarith only [ht,Nat.cast_nonneg (α := ℝ) (G.mass G.V)]
    · exact (complement_sum e hi hiy).le
  have hfy : f y = M := by simp [f,e.1]
  have hh := sum_le_sum (s := G.N y)
    (fun w hw' => hq.transfer hs f hn he t w y (G.flip hw'))
  rw [hfy,sum_sub_distrib,←sum_mul] at hh
  change (∑ _ ∈ G.N y, M) - G.incoming q y * _ ≤ ∑ z ∈ G.N y, (M-h z) at hh
  rw [sum_sub_distrib] at hh
  linarith only [ht,hh]

private lemma hundredth {m d c : ℝ} (hm : 12000000 ≤ m) (hd : d ≤ 7)
    (h : 2*m-d ≤ c*((1+7*(7/8)^128)*(2*m+1)+16*(128:ℝ))) :
    1 ≤ 1.0001*c := by
  by_contra! hn
  have hsmall : 7*((7:ℝ)/8)^128 ≤ 0.000001 := by norm_num
  have hm' : 0 < 2*m+1 := by linarith
  have hc : c ≤ 0.999901 := by linarith only [hn]
  have h1 := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (1+7*((7:ℝ)/8)^128)*(2*m+1)+16*(128:ℝ))
  have h2 := mul_le_mul_of_nonneg_right hsmall hm'.le
  linarith only [h,hd,hm,h1,h2]

lemma Fixed.incoming_bound (hq : G.Fixed q) (hs : G.Short)
    (hm : G.mass G.V = 2*m) (hl : 12000000 ≤ m) (e : G.Hits H)
    (hw : G.Within H (2*(m:ℝ)+1)) (hy : y ∈ G.V) :
    1 ≤ 1.0001 * G.incoming q y := by
  by_cases hd : G.D y ≤ 7
  · have ht := hq.target_transfer hs hy (e y hy) (fun x hx => hw x hx y hy) 128
    rw [hm,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at ht
    exact hundredth (by exact_mod_cast hl) (by exact_mod_cast hd) ht
  · have hd' : (8:ℝ) ≤ G.D y := by exact_mod_cast (show 8 ≤ G.D y by omega)
    have hc : (∑ _ ∈ G.N y, (1/8 : ℝ)) ≤ G.incoming q y :=
      sum_le_sum fun _ hz => hq.low (G.flip hz)
    rw [sum_const,nsmul_eq_mul] at hc
    unfold D at hd'
    linarith only [hd',hc]

end WalkExtrema.Graph


/-! Local restrictions on the reciprocal weight at a branch. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {q : α → α → ℝ}
variable {x y u : α}

/-- A bounded directed fixed point with a lower bound at every target. -/
structure Calibrated (G : Graph α) (q : α → α → ℝ) : Prop where
  short : G.Short
  fixed : G.Fixed q
  cover : ∀ x ∈ G.V, 1 ≤ 1.0001 * G.incoming q x

def arm (G : Graph α) (q : α → α → ℝ) (x y : α) : ℝ := 1 / G.rest q x y

lemma Calibrated.arm_pos (c : G.Calibrated q) (hy : y ∈ G.N x) :
    0 < G.arm q x y :=
  one_div_pos.mpr (c.fixed.rest_pos c.short hy)

lemma Calibrated.edge_weight (c : G.Calibrated q) (hy : y ∈ G.N x) :
    q x y = 1 / (1 + G.arm q x y) := by
  have hr := c.fixed.rest_pos c.short hy
  rw [c.fixed.law hy,respond,arm]
  field_simp
  ring

lemma Calibrated.arm_pair (c : G.Calibrated q) (hne : y ≠ u) (hp : G.N x = {y,u}) :
    G.arm q x y = 1 + G.arm q u x := by
  rw [arm,rest_pair hne hp,c.edge_weight (G.flip (show u ∈ G.N x by simp [hp]))]
  simp

lemma Calibrated.cover_product (c : G.Calibrated q) (hy : y ∈ G.N x) :
    G.arm q x y * (1 + G.arm q y x) ≤
     1.0001 * (G.arm q x y + 1 + G.arm q y x) := by
  have he := c.cover x (G.mem_of_adj hy)
  have hr := c.arm_pos hy
  have hs := c.arm_pos (G.flip hy)
  have hh : G.rest q x y = 1 / G.arm q x y := by simp [arm]
  rw [← rest_add hy,hh,c.edge_weight (G.flip hy)] at he
  have he' : (0:ℝ) < 1 + G.arm q y x := by linarith
  field_simp at he
  linarith only [he]

private lemma pick_light (hy : y ∈ G.N x) (hd : 3 ≤ G.D x) {a : ℝ} (ha : 0 ≤ a)
    (hr : G.rest q x y ≤ 2*a) : ∃ w ∈ G.N x, q w x ≤ a := by
  by_contra! hn
  have hcard : ((G.N x).erase y).card + 1 = G.D x := card_erase_add_one hy
  have hne : ((G.N x).erase y).Nonempty := card_pos.mp (by omega)
  have ht : (∑ _w ∈ (G.N x).erase y, a) < G.rest q x y :=
    sum_lt_sum (fun w hw => (hn w (mem_erase.mp hw).2).le)
      (by obtain ⟨w,hw⟩ := hne; exact ⟨w,hw,hn w (mem_erase.mp hw).2⟩)
  rw [sum_const,nsmul_eq_mul] at ht
  have h2 : (2:ℝ) ≤ ((G.N x).erase y).card := by
    exact_mod_cast (show 2 ≤ ((G.N x).erase y).card by omega)
  linarith only [hr,ht,mul_le_mul_of_nonneg_right h2 ha]

private lemma Calibrated.light_contra (c : G.Calibrated q) (hu : u ∈ G.N x)
    {a b p r : ℝ} (hin : q u x ≤ a) (hout : G.rest q x u ≤ b)
    (ha : a < 1) (hr : r ≤ 1) (hi : a*(1+p) ≤ p) (ho : b ≤ r*(1+b))
    (hc : 1.0001*(p+r) < 1) : False := by
  have h1 := c.fixed.balance c.short (G.flip hu)
  have h2 := c.fixed.balance c.short hu
  have hp : G.rest q u x ≤ p := by
    have hl : 0 ≤ 1+G.rest q u x := by linarith only [c.fixed.rest_pos c.short (G.flip hu)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
    linarith only [mul_le_mul_of_nonneg_right hin hl,h1,hi]
  have hq : q x u ≤ r := by
    have hl : 0 < 1+G.rest q x u := by linarith only [c.fixed.rest_pos c.short hu]
    apply le_of_mul_le_mul_right _ hl
    linarith only [h2,ho,mul_le_mul_of_nonneg_left hout (sub_nonneg.mpr hr)]
  have he := c.cover u (G.sub x hu)
  rw [← rest_add (G.flip hu)] at he
  linarith only [he,hp,hq,hc]

lemma Calibrated.arm_bound (c : G.Calibrated q) (hy : y ∈ G.N x) (hd : 3 ≤ G.D x) :
    G.arm q x y ≤ 2 := by
  have hr := c.fixed.rest_pos c.short hy
  rw [arm,div_le_iff₀ hr]
  by_contra! hn
  obtain ⟨w,hw,hp⟩ := pick_light hy hd (by norm_num : (0:ℝ) ≤ 1/4)
    (by linarith only [hn] : G.rest q x y ≤ 2*(1/4))
  have hh : G.rest q x w ≤ 1.5 := by
    linarith only [hn,rest_add hy q,rest_add hw q,c.fixed.high (G.flip hy),c.fixed.low (G.flip hw)]
  exact c.light_contra (p := 0.34) (r := 0.6) hw hp hh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma Calibrated.arm_half (c : G.Calibrated q) (hy : y ∈ G.N x)
    (hd : 3 ≤ G.D x) (hhalf : q y x ≤ 1/2) :
    G.arm q x y ≤ 1.5 := by
  rw [arm,div_le_iff₀ (c.fixed.rest_pos c.short hy)]
  by_contra! hn
  obtain ⟨w,hw,hp⟩ := pick_light hy hd (by norm_num : (0:ℝ) ≤ 1/3)
    (by linarith only [hn] : G.rest q x y ≤ 2*(1/3))
  have hh : G.rest q x w + q w x ≤ 7/6 := by
    linarith only [hn,hhalf,rest_add hy q,rest_add hw q]
  by_cases h : q w x ≤ 0.3
  · have he : G.rest q x w ≤ 7/6 := by linarith only [hh,c.fixed.low (G.flip hw)]
    exact c.light_contra (p := 0.43) (r := 0.54) hw h he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have he : G.rest q x w ≤ 0.87 := by linarith only [hh,h]
    exact c.light_contra (p := 0.5) (r := 0.47) hw hp he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end WalkExtrema.Graph
