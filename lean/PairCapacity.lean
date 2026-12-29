import PairChains

/-! A row with j+2 arrivals still to go uses the j-th iterate on the
left half. At the midpoint we specify the value even for a jump. -/
namespace DegreeGap.Pair
noncomputable section

variable {n j i : ℕ} {x b y a : ℝ}

theorem stages_mono (h : i ≤ j) (hx : x ∈ band) : stages i x ≤ stages j x :=
  monotone_nat_of_le_succ (fun r => stage_inc r hx) h

theorem Window.restrict (g : Window j b) (h : i ≤ j) : Window i b :=
  ⟨g.low,g.hi,((stage_slope i).compare (stage_slope j) (fun _ hx => stages_mono h hx)
    g.loc).trans g.half⟩

theorem Window.level (g : Window n b) : stages n b ≤ 2-b := by
  have he := (stage_slope n).identity g.loc
  have ht := mul_le_mul_of_nonneg_right g.half ((stage_slope n).pos g.loc).le
  linarith only [he,ht]

theorem finite_basic (n : ℕ) (hx : x ∈ band) :
    x-1 ≤ value (stages n) x*x := by
  linarith only [(stage_slope n).identity hx,
    mul_nonneg ((stage_slope n).vlo hx) ((stage_slope n).range hx).1]

theorem Window.square (g : Window (n+1) b) :
    (b-1)^2 ≤ 3/4 := by
  rcases le_total b (3/2) with hl|hl
  · linarith only [mul_nonneg (sub_nonneg.mpr g.low) (sub_nonneg.mpr hl),hl]
  have ht : b-1/2 ∈ band := by constructor <;> linarith only [hl,g.hi]
  have hb := ((stage_slope n).support b ht).trans g.level
  rw [g.drop.iterate ht (by linarith)] at hb
  have hd := mul_le_mul_of_nonneg_right hb (zero_le_one.trans ht.1)
  linarith only [hd,finite_basic n ht]

def early (n : ℕ) (x : ℝ) := if x ∈ band then cut (stages n) x else 0

def piece (n : ℕ) (b x : ℝ) :=
  if x < b then early n x else if b < x then 1-early n (2*b-x) else 1/2

theorem early_range (n : ℕ) (x : ℝ) : 0 ≤ early n x ∧ early n x ≤ 1/2 := by
  unfold early
  split
  · rename_i h
    exact ⟨(stage_slope n).clo h,cut_hi _ _⟩
  · constructor <;> norm_num

theorem piece_range (n : ℕ) (b x : ℝ) : 0 ≤ piece n b x ∧ piece n b x ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := early_range n x
  obtain ⟨h₃,h₄⟩ := early_range n (2*b-x)
  unfold piece
  split_ifs <;> constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem piece_pair (n : ℕ) (b x : ℝ) : piece n b x + piece n b (2*b-x) = 1 := by
  unfold piece
  rw [sub_sub_cancel]
  split_ifs <;> linarith

theorem piece_zero (n : ℕ) (hb : 1 < b) (hx : x ≤ 1) : piece n b x = 0 := by
  rw [piece,ite_eq_left (hx.trans_lt hb),early]
  split
  · rename_i hh
    rw [le_antisymm hx hh.1]
    simp [cut,value]
  · rfl

theorem Window.left (g : Window n b) (hx : 1 ≤ x) (hx' : x < b) :
    piece n b x = value (stages n) x := by
  have hu : x ∈ band := ⟨hx,hx'.le.trans g.loc.2⟩
  rw [piece,ite_eq_left hx',early,ite_eq_left hu,g.iterate hu hx'.le]

theorem Window.first (g : Window n b) (hx : 1 ≤ x) (hx' : x ≤ b) :
    (b+x-2)*piece n b x ≤ x-1 := by
  rcases hx'.eq_or_lt with he|hl
  · subst x; simp only [piece,lt_self_iff_false,ite_false];linarith
  have hu : x ∈ band := ⟨hx,hl.le.trans g.loc.2⟩
  rw [g.left hx hl]
  have hlev := ((stage_slope n).step hu g.loc hl.le).1.trans g.level
  have hfac : b+x-2 ≤ x-stages n x := by linarith only [hlev]
  exact (mul_le_mul_of_nonneg_right hfac ((stage_slope n).vlo hu)).trans_eq
    ((mul_comm ..).trans ((stage_slope n).identity hu))

theorem Window.last (g : Window n b) (hb : 1 < b) (x : ℝ) :
    piece n b x * (2*b-x) ≤ 1 := by
  rcases le_total x 1 with hl|hl
  · rw [piece_zero n hb hl,zero_mul]; exact zero_le_one
  rcases le_total x b with hu|hu
  · have ha := g.first hl hu
    apply le_of_mul_le_mul_left _ (show 0 < b+x-2 by linarith only [hb,hl])
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*b-x by linarith only [hu,hb]),
      sq_nonneg (b-x),mul_nonneg (sub_nonneg.mpr g.low) (sub_nonneg.mpr g.hi)]
  rcases le_total (2*b-x) 1 with he|he
  · rcases le_total (2*b-x) 0 with hs|hs
    · exact (mul_nonpos_of_nonneg_of_nonpos (piece_range n b x).1 hs).trans zero_le_one
    · exact (mul_le_of_le_one_left hs (piece_range n b x).2).trans he
  rcases hu.eq_or_lt with hf|hf
  · subst x
    simp only [piece,lt_self_iff_false,ite_false];linarith only [g.hi]
  have hy : 2*b-x ∈ band := ⟨he,by linarith only [hf,g.hi]⟩
  have hp := piece_pair n b x
  rw [g.left he (show 2*b-x < b by linarith only [hf])] at hp
  linarith only [finite_basic n hy,congrArg (fun u => u*(2*b-x)) hp]

theorem Window.central (g : Window n b) (hx : 1 ≤ x) (hy : 1 ≤ 2*b-x) :
    value (stages n) (2*b-x) ≤ 1-piece n b x := by
  have h₁ : x ∈ band := ⟨hx,by linarith only [hy,g.hi]⟩
  have h₂ : 2*b-x ∈ band := ⟨hy,by linarith only [hx,g.hi]⟩
  rcases lt_trichotomy x b with h|h|h
  · have hc := finite_chord n h₁ h₂ (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
    rw [show x+1/2*(2*b-x-x)=b by ring] at hc
    rw [g.left hx h]
    linarith only [hc,g.half]
  · subst x;rw [show 2*b-b=b by ring]
    simp only [piece,lt_self_iff_false,ite_false];linarith only [g.half]
  · have he := piece_pair n b x
    rw [g.left hy (show 2*b-x < b by linarith only [h])] at he
    linarith only [he]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
noncomputable section

variable {n j i : ℕ} {x y a b : ℝ}

private theorem positive_quadratic {t r : ℝ} (ht : 0 ≤ t) (hs : t^2 ≤ 3/4) :
    0 ≤ (1+t)*r^2-t*(1+2*t)*r+t := by
  have hd : 0 ≤ 4*(1+t)-t*(1+2*t)^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hs ht]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(1+t) by linarith only [ht])
  linarith only [mul_nonneg ht hd,sq_nonneg (2*(1+t)*r-t*(1+2*t))]

private theorem past_middle {p D : ℝ} (hx : 1 ≤ x) (hb : 1 < b) (ht : (b-1)^2 ≤ 3/4)
    (he : (b+x-2)*p ≤ x-1) (hd : b*D ≤ b-x) (hs : D ≤ 2*b-x) :
    p*(2*b-x)+(1-p)*D ≤ 1 := by
  have h₀ : 0 < b+x-2 := by linarith only [hx,hb]
  have h₁ : 0 < b := zero_lt_one.trans hb
  have ha := positive_quadratic (r:=x-1) (sub_nonneg.mpr hb.le) ht
  have hk := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs)
  apply le_of_mul_le_mul_left _ (mul_pos h₁ h₀)
  linarith only [mul_le_mul_of_nonneg_left hk h₁.le,
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hb.le),ha]

theorem Window.late (g : Window (j+1) b) (hb : 1 < b)
    (hi : i ≤ j) (hx : 1 ≤ x) (ha : b ≤ a) (hs : x+a ≤ 2*b) :
    piece (j+1) b x*(2*b-x)+(1-piece (j+1) b x)*piece i b a*(2*b-x-a) ≤ 1 := by
  let D := piece i b a*(2*b-x-a)
  have hn : 0 ≤ 2*b-x-a := by linarith only [hs]
  have hu := (g.drop.restrict hi).last hb a
  have hD : b*D ≤ b-x := by
    have ht : 2*b-a ≤ b := by linarith only [ha]
    have hp : 0 < 2*b-a := by linarith only [hx,hs]
    apply le_of_mul_le_mul_right _ hp
    have hd := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (show 0 ≤ b by linarith only [hb]) hn)
    unfold D
    linarith only [hd,mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr ht)]
  have hD' : D ≤ 2*b-x :=
    (mul_le_of_le_one_left hn (piece_range i b a).2).trans
      (sub_le_self _ (zero_le_one.trans (hb.le.trans ha)))
  rw [mul_assoc (1-piece (j+1) b x)]
  exact past_middle hx hb g.square (g.first hx (by linarith only [ha,hs])) hD hD'

theorem Window.early_fee (g : Window (j+1) b) (hi : i ≤ j) (ha : 1 ≤ a) (hab : a < b)
    (hay : a ≤ y) : piece i b a*(y-a) ≤ stages (j+1) y := by
  have h₀ : a ∈ band := ⟨ha,hab.le.trans g.loc.2⟩
  rw [(g.drop.restrict hi).left ha hab]
  have hv := (stage_slope i).compare (stage_slope j) (fun _ ht => stages_mono hi ht) h₀
  have hs := (stage_slope j).support y h₀
  rw [g.drop.iterate h₀ hab.le] at hs
  exact (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hay)).trans hs

theorem Window.duo (g : Window n b) (hb : 1 < b) (hi : i < n) (hx : 1 ≤ x) (ha : 1 ≤ a)
    (hs : x+a ≤ 2*b) :
    2*b-1 ≤ x+(1-piece n b x)*(a+(1-piece i b a)*(2*b-x-a)) := by
  cases n with
  | zero => omega
  | succ j =>
    have hi' : i ≤ j := by omega
    rcases le_or_gt b a with h|h
    · linarith only [g.late hb hi' hx h hs]
    have hul : 1 ≤ 2*b-x := by linarith only [ha,hs]
    have hu : 2*b-x ∈ band := ⟨hul,by linarith only [hx,g.hi]⟩
    have he := g.early_fee hi' ha h (show a ≤ 2*b-x by linarith only [hs])
    have hc := g.central hx hul
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (piece_range (j+1) b x).2),
      mul_le_mul_of_nonneg_right hc ((stage_slope (j+1)).pos hu).le,(stage_slope (j+1)).identity hu]

end
end DegreeGap.Pair

/-! Each label has its own index. At a large allocation the charge on
one label uses the other label's current index. -/
namespace DegreeGap.Pair
noncomputable section

def blend (i e : ℕ) (b x : ℝ) := piece (if x ≤ b then i else e) b x

variable {b u x y z : ℝ} {n i e j f k l : ℕ}

theorem blend_range (i e : ℕ) (b x : ℝ) :
    0 ≤ blend i e b x ∧ blend i e b x ≤ 1 := piece_range _ _ _

theorem blend_pair (i e : ℕ) (b x : ℝ) :
    blend i e b x + blend e i b (2*b-x) = 1 := by
  rcases lt_trichotomy x b with hx|hx|hx
  · rw [blend,blend,ite_eq_left hx.le,ite_eq_right (show ¬2*b-x ≤ b by linarith only [hx])]
    exact piece_pair _ _ _
  · subst x
    simp [blend,piece,show 2*b-b=b by ring]
    norm_num
  · rw [blend,blend,ite_eq_right hx.not_ge,ite_eq_left (show 2*b-x ≤ b by linarith only [hx])]
    exact piece_pair _ _ _

theorem blend_zero (i e : ℕ) (hb : 1 < b) (hx : x ≤ 1) : blend i e b x = 0 :=
  piece_zero _ hb hx

theorem blend_fee (i e : ℕ) (hb : 1 < b) : Fee (blend i e b) :=
  ⟨blend_range i e b,blend_zero i e hb zero_le_one⟩

theorem piece_order (h : i ≤ j) (hx : x ≤ b) : piece i b x ≤ piece j b x := by
  rcases hx.eq_or_lt with he|he
  · subst x; simp [piece]
  rw [piece,piece,ite_eq_left he,ite_eq_left he,early,early]
  split
  · rename_i hu
    exact min_le_min le_rfl ((stage_slope i).compare (stage_slope j) (fun _ ht => stages_mono h ht) hu)
  · exact le_rfl

theorem Window.single (g : Window n b) (hb : 1 < b) (hi : i ≤ n) (he : e ≤ n) (x : ℝ) :
    blend i e b x * (2*b-x) ≤ 1 :=
  (g.restrict (show (if x ≤ b then i else e) ≤ n by split <;> assumption)).last hb x

/-- Dominate two mixed charges by two homogeneous charges with decreasing
indices. Only the second charge's left index must be below the first
charge's right index. -/
theorem comparison_indices (hi : i ≤ n) (he : e ≤ n) (hj : j < e) (hs : x+y ≤ 2*b) (f : ℕ) :
    ∃ p q : ℕ, p ≤ n ∧ q < p ∧ blend i e b x ≤ piece p b x ∧ blend j f b y ≤ piece q b y := by
  by_cases hx : x ≤ b
  · rw [blend,ite_eq_left hx]
    by_cases hy : y ≤ b
    · rw [blend,ite_eq_left hy]
      exact ⟨n,j,le_rfl,hj.trans_le he,piece_order hi hx,le_rfl⟩
    rw [blend,ite_eq_right hy]
    have hr := piece_order (Nat.zero_le f) (show 2*b-y ≤ b by linarith only [hy])
    exact ⟨n,0,le_rfl,by omega,piece_order hi hx,
      by linarith only [hr,piece_pair f b y,piece_pair 0 b y]⟩
  rw [blend,ite_eq_right hx,blend,ite_eq_left (show y ≤ b by linarith only [hs,hx])]
  exact ⟨e,j,he,hj,le_rfl,le_rfl⟩

theorem Window.mixed_two (g : Window n b) (hb : 1 < b)
    (hi : i ≤ n) (he : e ≤ n) (hj : j < e) (f : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : x+y ≤ 2*b) :
    2*b-1 ≤ x+(1-blend i e b x)*(y+(1-blend j f b y)*(2*b-x-y)) := by
  obtain ⟨p,q,hp,hq,h₁,h₂⟩ := comparison_indices hi he hj hs f
  refine ((g.restrict hp).duo hb hq hx hy hs).trans (add_le_add le_rfl ?_)
  have hu : 0 ≤ 2*b-x-y := by linarith only [hs]
  exact mul_le_mul (sub_le_sub_left h₁ _)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ _) hu))
    (add_nonneg (zero_le_one.trans hy) (mul_nonneg (sub_nonneg.mpr (piece_range _ _ _).2) hu))
    (sub_nonneg.mpr (blend_range _ _ _ _).2)

theorem Window.mixed_three (g : Window n b) (hb : 1 < b)
    (hi : i ≤ n) (he : e ≤ n) (hj : j < e) (hf : f ≤ n) (hk : k < f) (l : ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : x+y+z ≤ 2*b) :
    2*b-1 ≤ x+(1-blend i e b x)*(y+(1-blend j f b y)*(z+(1-blend k l b z)*(2*b-x-y-z))) := by
  have hsq : (b-1)^2 ≤ 3/4 := (g.restrict (show 1 ≤ n by omega)).square
  have h₁ : x ≤ b := by linarith only [g.hi,hy,hz,hs]
  have h₂ : y ≤ b := by linarith only [g.hi,hx,hz,hs]
  have h₃ : z ≤ b := by linarith only [g.hi,hx,hy,hs]
  rw [blend,ite_eq_left h₁,blend,ite_eq_left h₂,blend,ite_eq_left h₃]
  exact three_terms hb g.hi hsq hx hy hz hs
    ((g.restrict hi).first hx h₁)
    ((g.restrict (hj.le.trans he)).first hy h₂)
    ((g.restrict (hk.le.trans hf)).first hz h₃)
    (piece_range j b y) (piece_range k b z)

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

/-- Finite sequences of slots for one label. The index bound of a
continuation never increases. A slot with left index p+1 can be used
under any bound i ≥ p+1. The other endpoint has index e+1 ≤ n+1. -/
inductive Offer (n : ℕ) (b : ℝ) : ℕ → Curve → Prop where
  | stop {i} : Offer n b i id
  | add {i p e G} (left : p < i) (right : e ≤ n)
      (next : Offer n b (min (p+1) e) G) : Offer n b i (discounted (blend p e b) G)

def tariff (n : ℕ) (b : ℝ) (i : ℕ) (u : ℝ) :=
  sInf {v | ∃ G, Offer n b i G ∧ v = G u}

variable {b u x y z t r a : ℝ} {n i p e : ℕ} {G : Curve}

theorem Offer.reg (h : Offer n b i G) (hb : 1 < b) : Regular G := by
  induction h with
  | stop => exact ⟨rfl,fun _ hxy => ⟨hxy,le_rfl⟩⟩
  | add _ _ _ ih => exact (blend_fee _ _ hb).reg ih

theorem tariff_min (h : ∀ G, Offer n b i G → t ≤ G u) : t ≤ tariff n b i u := by
  apply le_csInf (show {v | ∃ G, Offer n b i G ∧ v = G u}.Nonempty from ⟨_,id,.stop,rfl⟩)
  rintro _ ⟨H,hH,rfl⟩
  exact h H hH

theorem Offer.bound (h : Offer n b i G) (hb : 1 < b) (hu : 0 ≤ u) :
    tariff n b i u ≤ G u := by
  refine csInf_le ?_ (show G u ∈ {v | ∃ H, Offer n b i H ∧ v = H u} from ⟨G,h,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨H,hH,rfl⟩
  exact ((hH.reg hb).bounds hu).1

theorem tariff_reg (hb : 1 < b) (n i : ℕ) : Regular (tariff n b i) := by
  constructor
  · exact le_antisymm ((Offer.stop (i:=i) (n:=n)).bound hb le_rfl)
      (tariff_min fun _ h => (h.reg hb).zero.ge)
  intro u v hu hv
  constructor
  · exact tariff_min fun _ h => (h.bound hb hu).trans (((h.reg hb).diff hu hv).1)
  · rw [sub_le_comm]
    exact tariff_min fun _ h => by
      linarith only [h.bound hb (hu.trans hv),((h.reg hb).diff hu hv).2]

theorem tariff_affine (ha : 0 ≤ r) (h : ∀ H, Offer n b i H → t ≤ a+r*H u) :
    t ≤ a+r*tariff n b i u := by
  rcases ha.eq_or_lt with hr|hr
  · simpa only [← hr,zero_mul] using h id .stop
  rw [← sub_le_iff_le_add',← div_le_iff₀' hr]
  exact tariff_min fun H hH => (div_le_iff₀' hr).mpr (by linarith only [h H hH])

theorem tariff_pay (hb : 1 < b) (hp : p < i) (he : e ≤ n)
    (hx : 0 ≤ x) (hu : x ≤ u) :
    tariff n b i u ≤ x+(1-blend p e b x)*tariff n b (min (p+1) e) (u-x) := by
  apply tariff_affine (sub_nonneg.mpr (blend_range _ _ _ _).2)
  intro H hH
  exact ((Offer.add hp he hH).bound hb (hx.trans hu)).trans
    ((blend_fee _ _ hb).bound (hH.reg hb) hx hu)

/-- In a uniform lower bound over offers, it is enough to test the
first nonzero charge. Earlier slots cannot help the minimizer. -/
theorem Offer.positive_slots (h : Offer n b i G) (hb : 1 < b) (hu : 0 ≤ u) (ht : t ≤ u)
    (hpos : ∀ p, p < i → ∀ e, e ≤ n → ∀ x, 1 < x → x ≤ u → ∀ H,
      Offer n b (min (p+1) e) H → t ≤ x+(1-blend p e b x)*H (u-x)) :
    t ≤ G u := by
  induction h with
  | stop => exact ht
  | @add i p e H hp he hH ih =>
    apply discounted_min hu
    intro x hx hxu
    rcases le_or_gt x 1 with hs|hs
    · have hi := ih (fun j hj => hpos j (by omega))
      have hd := ((hH.reg hb).diff (sub_nonneg.mpr hxu) (sub_le_self _ hx)).2
      rw [blend_zero p e hb hs]
      linarith only [hi,hd]
    · exact hpos p hp e he x hs hxu H hH

theorem Offer.affine_slots (h : Offer n b i G) (hb : 1 < b)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : t ≤ a+r*u)
    (hpos : ∀ p, p < i → ∀ e, e ≤ n → ∀ x, 1 < x → x ≤ u → ∀ H,
      Offer n b (min (p+1) e) H → t ≤ a+r*(x+(1-blend p e b x)*H (u-x))) :
    t ≤ a+r*G u := by
  rcases hr.eq_or_lt with hr'|hr'
  · simpa only [← hr',zero_mul] using ht
  rw [← sub_le_iff_le_add',← div_le_iff₀' hr']
  apply h.positive_slots hb hu ((div_le_iff₀' hr').mpr (by linarith only [ht]))
  exact fun p hp e he x hx hxu H hH =>
    (div_le_iff₀' hr').mpr (by linarith only [hpos p hp e he x hx hxu H hH])

theorem Offer.short (h : Offer n b i G) (hb : 1 < b) (hu : 0 ≤ u) (hv : u ≤ 1) :
    G u = u :=
  le_antisymm ((h.reg hb).bounds hu).2
    (h.positive_slots hb hu le_rfl (fun _ _ _ _ _ hx he => (hx.not_ge (he.trans hv)).elim))

theorem FiniteRoot.funded (g : FiniteRoot n b) :
    2*b-1 ≤ tariff n b (n+1) (2*b) := by
  have hb : 1 < b := by linarith only [g.low]
  apply tariff_min
  intro G hG
  apply hG.positive_slots hb (by linarith only [hb]) (by linarith)
  intro i hi e he x hx hxu H hH
  have hp := sub_nonneg.mpr (blend_range i e b x).2
  have hi' : i ≤ n := by omega
  apply hH.affine_slots hb (sub_nonneg.mpr hxu) hp
  · linarith only [g.window.single hb hi' he x]
  intro j hj f hf y hy hyu I hI
  have hj' : j < e := by omega
  rw [mul_add,← add_assoc,← mul_assoc]
  apply hI.affine_slots hb (sub_nonneg.mpr hyu) (mul_nonneg hp (sub_nonneg.mpr (blend_range j f b y).2))
  · linarith only [g.window.mixed_two hb hi' he hj' f hx.le hy.le (by linarith only [hyu])]
  intro k hk l _ z hz hzu J hJ
  have hk' : k < f := by omega
  rw [hJ.short hb (sub_nonneg.mpr hzu)
    (by linarith only [g.window.hi,hx,hy,hz] : 2*b-x-y-z ≤ 1)]
  linarith only [g.window.mixed_three hb hi' he hj' hf hk' l hx.le hy.le hz.le
    (by linarith only [hzu])]

end
end DegreeGap.Pair

/-! Histories are stored newest row first. A path records its last
label i and the set S of earlier labels, so that i never belongs to S. -/
namespace DegreeGap.Pair
open Finset

inductive Walk : History → ℕ → ℕ → Block → Prop where
  | start (i : ℕ) : Walk [] 0 i ∅
  | skip {h d i S} (U : Block) : Walk h d i S → Walk (U::h) d i S
  | link {h d i S j U} (path : Walk h d i S) (new : j ∉ insert i S)
      (pair : U = {i,j}) : Walk (U::h) (d+1) j (insert i S)

/-- After a chronological path of D+1 pairs, mark both labels of its
last pair. The promise will forbid any later use of either label. -/
inductive Marked (D : ℕ) : History → ℕ → Prop where
  | endpair {h i S j U k} (path : Walk h D i S) (new : j ∉ insert i S)
      (pair : U = {i,j}) (mem : k ∈ U) : Marked D (U::h) k
  | skip {h i} (U : Block) : Marked D h i → Marked D (U::h) i

def PathBound (D : ℕ) : History → Prop
  | [] => True
  | U::h => PathBound D h ∧ ∀ i ∈ U, ¬ Marked D h i

def Clear (D : ℕ) (h : History) (S : Block) : Prop :=
  ∀ i ∈ S, ¬ Marked D h i

def rankBound (N : ℕ) (h : History) : Prop :=
  ∀ W, Matching h W → W.card ≤ N

variable {U S W : Block} {h : History} {D i j : ℕ}

theorem Walk.simple (p : Walk h D i S) : i ∉ S ∧ S.card = D ∧ Matching h S := by
  induction p with
  | start => exact ⟨notMem_empty _,card_empty,.nil⟩
  | skip U _ ih => exact ⟨ih.1,ih.2.1,.skip U ih.2.2⟩
  | link _ hn hu ih =>
    rw [hu]
    exact ⟨hn,by rw [card_insert_of_notMem ih.1,ih.2.1],.edge ih.2.2 (mem_insert_self ..) ih.1⟩

theorem Marked.avoided (p : Marked D h i) :
    ∃ W, Matching h W ∧ W.card = D+1 ∧ i ∉ W := by
  induction p with
  | skip U _ ih =>
    obtain ⟨V,hV,hc,hb⟩ := ih
    exact ⟨V,.skip U hV,hc,hb⟩
  | @endpair h i S j U k path new pair mem =>
    obtain ⟨hi,hc,ha⟩ := path.simple
    have hne : j ≠ i := fun he => new (mem_insert.mpr (Or.inl he))
    have hj : j ∉ S := fun hx => new (mem_insert_of_mem hx)
    subst U
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact ⟨_,.edge ha (mem_insert_of_mem (mem_singleton_self j)) hj,
        by rw [card_insert_of_notMem hj,hc],by simp [Ne.symm hne,hi]⟩
    · exact ⟨_,.edge ha (mem_insert_self ..) hi,by rw [card_insert_of_notMem hi,hc],new⟩

theorem rank_path (hr : rankBound (D+1) h) : PathBound D h := by
  induction h with
  | nil => trivial
  | cons U h ih =>
    rw [PathBound]
    refine ⟨ih (fun W hw => hr W (.skip U hw)),?_⟩
    intro i hi hp
    obtain ⟨W,hm,hc,hne⟩ := hp.avoided
    have he := hr _ (.edge hm hi hne)
    rw [card_insert_of_notMem hne,hc] at he
    omega

theorem rank_length (h : History) : rankBound h.length h := by
  intro W hm
  induction hm with
  | nil => simp
  | skip _ _ ih => rw [List.length_cons]; omega
  | edge _ _ hn ih => rw [List.length_cons, card_insert_of_notMem hn]; omega

theorem rank_labels {V : Block} (hl : Legal 2 V h) : rankBound V.card h := by
  intro W hm
  apply card_le_card
  induction hm with
  | nil => exact empty_subset _
  | @skip h W U _ ih => exact ih (fun A ha => hl A (List.mem_cons_of_mem U ha))
  | @edge h W U i _ hi _ ih =>
    exact insert_subset ((hl U (List.mem_cons_self ..)).1 hi)
      (ih (fun A ha => hl A (List.mem_cons_of_mem U ha)))

theorem Clear.prev (hc : Clear D (U::h) S) : Clear D h S :=
  fun i hi hp => hc i hi (.skip U hp)

theorem Clear.extend (hc : Clear D (U::h) S) (hp : PathBound D (U::h)) (hi : i ∈ U) :
    Clear D h (insert i S) := by
  rw [PathBound] at hp
  intro k hk
  rcases mem_insert.mp hk with rfl|h'
  · exact hp.2 _ hi
  · exact hc.prev k h'

end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

abbrev Indices := ℕ → ℕ

/-- A path with this small a total residual capacity can never contain
both ends of an overfull pair. -/
def Witness (D : ℕ) (h : History) (x : Vector) (i m : ℕ) :=
  ∃ r S, Walk h r i S ∧ m+r=D ∧ vacant x (insert i S) ≤ 1

def Tracks (D : ℕ) (h : History) (x : Vector) (I : Indices) :=
  ∀ i, Witness D h x i (I i)

def update (I : Indices) (i j k : ℕ) :=
  if k = i then min (I i) (I j - 1) else if k = j then min (I j) (I i - 1) else I k

variable {U S A B : Block} {h : History} {x y : Vector} {I : Indices} {D i j k m : ℕ}

theorem vacant_le (ha : A ⊆ B) (hx : ∀ i, x i ≤ 1) : vacant x A ≤ vacant x B :=
  sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => sub_nonneg.mpr (hx i))

theorem Motion.rest (s : Motion x U y) (S : Block) : vacant y S ≤ vacant x S :=
  sum_le_sum (fun i _ => sub_le_sub_left (s.grows i) _)

theorem Tracks.bound (ht : Tracks D h x I) (i : ℕ) : I i ≤ D := by
  obtain ⟨r,_,_,he,_⟩ := ht i
  omega

theorem Tracks.start (D : ℕ) : Tracks D [] (fun _ => 0) (fun _ => D) := by
  intro i
  exact ⟨0,∅,.start _,rfl,by simp [vacant]⟩

theorem Witness.skip (hw : Witness D h x i m) (s : Motion x U y) :
    Witness D (U::h) y i m := by
  obtain ⟨r,S,hp,he,hv⟩ := hw
  exact ⟨r,S,.skip U hp,he,(s.rest _).trans hv⟩

theorem Tracks.skip (ht : Tracks D h x I) (s : Motion x U y) : Tracks D (U::h) y I :=
  fun i => (ht i).skip s

theorem vacant_new (hx : ∀ k, x k ≤ 1) (hs : vacant x (insert i S) ≤ 1)
    (hu : 1 < vacant x U) (he : U = {i,j}) : j ∉ insert i S := by
  intro hj
  have ht : U ⊆ insert i S := by
    rw [he]
    exact insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr hj)
  exact hu.not_ge ((vacant_le ht hx).trans hs)

theorem Witness.forward (hw : Witness D h x i m) (s : Motion x U y)
    (hm : 0 < m) (hx : ∀ k, 0 ≤ x k) (hc : ∀ k, x k ≤ 1)
    (hu : 1 < vacant x U) (he : U = {i,j}) (ht : (∑ k ∈ U, (y k-x k)) = 1) :
    Witness D (U::h) y j (m-1) := by
  obtain ⟨r,S,hp,hd,hv⟩ := hw
  have hj := vacant_new hc hv hu he
  refine ⟨r+1,insert i S,.link hp hj he,by omega,?_⟩
  let T := insert j (insert i S)
  have hs : U ⊆ T := by
    rw [he]
    exact insert_subset (mem_insert_of_mem (mem_insert_self ..))
      (singleton_subset_iff.mpr (mem_insert_self ..))
  have hg : 1 ≤ ∑ k ∈ T, (y k-x k) :=
    ht.symm.trans_le (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => sub_nonneg.mpr (s.grows k)))
  have ha : vacant x T ≤ 2 := by
    unfold T vacant
    rw [sum_insert hj]
    unfold vacant at hv
    linarith only [hx j,hv]
  have hdif : vacant y T + ∑ k ∈ T, (y k-x k) = vacant x T := by
    unfold vacant
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  change vacant y T ≤ 1
  linarith only [ha,hdif,hg]

theorem Tracks.move (ht : Tracks D h x I) (s : Motion x U y)
    (hi : 0 < I i) (hj : 0 < I j) (hx : ∀ k, 0 ≤ x k) (hc : ∀ k, x k ≤ 1)
    (hu : 1 < vacant x U) (he : U = {i,j}) (hcost : (∑ k ∈ U, (y k-x k)) = 1) :
    Tracks D (U::h) y (update I i j) := by
  intro k
  unfold update
  by_cases hk : k=i
  · subst k;rw [ite_eq_left rfl]
    rcases le_total (I i) (I j-1) with hh|hh
    · rw [min_eq_left hh]; exact (ht i).skip s
    rw [min_eq_right hh]
    exact (ht j).forward s hj hx hc hu (he.trans (pair_comm ..)) hcost
  rw [ite_eq_right hk]
  by_cases hl : k=j
  · subst k;rw [ite_eq_left rfl]
    rcases le_total (I j) (I i-1) with hh|hh
    · rw [min_eq_left hh]; exact (ht j).skip s
    rw [min_eq_right hh]
    exact (ht i).forward s hi hx hc hu he hcost
  rw [ite_eq_right hl]
  exact (ht k).skip s

theorem Witness.finish (hw : Witness D h x i 0) (hc : ∀ k, x k ≤ 1)
    (hu : 1 < vacant x U) (he : U = {i,j}) (hk : k ∈ U) : Marked D (U::h) k := by
  obtain ⟨r,S,hp,hd,hv⟩ := hw
  rw [zero_add] at hd
  subst r
  exact .endpair hp (vacant_new hc hv hu he) he hk

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

def price (n : ℕ) (b : ℝ) (m : ℕ) (u : ℝ) := tariff n b m (2*b*u)/(2*b)
def shareAt (b : ℝ) (p e : ℕ) (z : ℝ) := blend p e b (2*b*z)
def bank (n : ℕ) (b : ℝ) (I : Indices) (w x : Vector) (i : ℕ) :=
  w i * price n b (I i) (1-x i)
def keep (n : ℕ) (b : ℝ) (I : Indices) (w x : Vector) (S : Block) (i : ℕ) :=
  if i ∈ S then bank n b I w x i else 0
def netGain (n : ℕ) (b : ℝ) (I J : Indices) (w x y : Vector) (S : Block) (i : ℕ) :=
  w i*(y i-x i) + keep n b J w y S i - keep n b I w x S i

variable {n m p e i j : ℕ} {b u z : ℝ} {I J : Indices} {w x y : Vector} {U S : Block}

theorem FiniteRoot.one_lt (g : FiniteRoot n b) : 1 < b := by linarith only [g.low]

theorem FiniteRoot.scaled (g : FiniteRoot n b) (m : ℕ) : Regular (price n b m) := by
  have hp : 0 < 2*b := by linarith only [g.low]
  have h := tariff_reg g.one_lt n m
  constructor
  · simp [price,h.zero]
  intro u v hu huv
  obtain ⟨hf,hg⟩ := h.diff (mul_nonneg hp.le hu) (mul_le_mul_of_nonneg_left huv hp.le)
  unfold price
  exact ⟨div_le_div_of_nonneg_right hf hp.le,by
    rw [← sub_div];exact (div_le_iff₀ hp).mpr (by linarith only [hg])⟩

theorem FiniteRoot.seed (g : FiniteRoot n b) : rate b ≤ price n b (n+1) 1 := by
  have hp : 0 < 2*b := by linarith only [g.low]
  unfold rate price
  rw [mul_one,le_div_iff₀ hp,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  exact g.funded

theorem FiniteRoot.move_bound (g : FiniteRoot n b) (hp : p < m) (he : e ≤ n)
    (hz : 0 ≤ z) (hzu : z ≤ u) : price n b m u ≤
      z+(1-shareAt b p e z)*price n b (min (p+1) e) (u-z) := by
  have ht : 0 < 2*b := by linarith only [g.low]
  have hf := tariff_pay g.one_lt hp he (mul_nonneg ht.le hz) (mul_le_mul_of_nonneg_left hzu ht.le)
  unfold price shareAt
  rw [mul_sub,← mul_div_assoc,← sub_le_iff_le_add,← sub_div]
  apply (div_le_iff₀ ht).mpr
  linarith only [hf]

theorem FiniteRoot.alone (g : FiniteRoot n b) (hp : p ≤ n) (he : e ≤ n)
    (hz : 0 ≤ z) : shareAt b p e z * (1-z) ≤ z := by
  unfold shareAt
  rcases le_total (2*b*z) 1 with hl|hl
  · rw [blend_zero _ _ g.one_lt hl,zero_mul];exact hz
  · apply le_of_mul_le_mul_left _ (show 0 < 2*b by linarith only [g.low])
    linarith only [g.window.single g.one_lt hp he (2*b*z),hl]

theorem shareAt_pair (b : ℝ) (p e : ℕ) (z : ℝ) :
    shareAt b p e z + shareAt b e p (1-z) = 1 := by
  unfold shareAt
  rw [mul_sub,mul_one]
  exact blend_pair _ _ _ _

theorem FiniteRoot.fee_paid (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (s : Motion x U y) (hx : 0 ≤ x i) (hp : p ≤ n) (he : e ≤ n)
    (hi : I i = p+1) (hj : J i = min (p+1) e) (S : Block) :
    bank n b J w y i * shareAt b p e (y i-x i) ≤ netGain n b I J w x y S i := by
  have hm := sub_nonneg.mpr (s.grows i)
  have ht := g.move_bound (show p < I i by omega) he hm (show y i-x i ≤ 1-x i from sub_le_sub (s.cap i) le_rfl)
  rw [show 1-x i-(y i-x i)=1-y i by ring,← hj] at ht
  by_cases hd : i ∈ S
  · simp only [netGain,keep,hd,ite_true,bank]
    linarith only [mul_le_mul_of_nonneg_left ht (hw i)]
  have hh : price n b (J i) (1-y i) ≤ 1-(y i-x i) :=
    ((g.scaled _).bounds (sub_nonneg.mpr (s.cap i))).2.trans (by linarith only [hx])
  have hh' := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ shareAt b p e (y i-x i) from (blend_range _ _ _ _).1)
  have hlo := mul_le_mul_of_nonneg_left (hh'.trans (g.alone hp he hm)) (hw i)
  simp only [netGain,keep,hd,ite_false,bank]
  linarith only [hlo]

theorem FiniteRoot.net (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (s : Motion x U y) (he : J i = I i) (S : Block) :
    0 ≤ netGain n b I J w x y S i := by
  by_cases hi : i ∈ S
  · have h := ((g.scaled (I i)).diff (sub_nonneg.mpr (s.cap i)) (sub_le_sub_left (s.grows i) 1)).2
    simp only [netGain,keep,hi,ite_true,bank,he]
    linarith only [mul_le_mul_of_nonneg_left h (hw i)]
  · simp only [netGain,keep,hi,ite_false,add_zero,sub_zero]
    exact mul_nonneg (hw i) (sub_nonneg.mpr (s.grows i))

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

/-- A causal move keeps a valid path at each vertex. For a test set S
of unmarked labels, the gain after transferring S's reserves also
covers any one new label the comparison matching might take. -/
structure Receipt (n : ℕ) (b : ℝ) (h : History) (w x : Vector) (I : Indices)
    (U : Block) (y : Vector) (J : Indices) : Prop extends Motion x U y where
  tracks : Tracks (n+1) (U::h) y J
  safe : ∀ S k, 0 ≤ netGain n b I J w x y S k
  claim : U.card ≤ 2 → ∀ V, U ⊆ V → ∀ S, S ⊆ V → Clear (n+1) (U::h) S →
    ∀ k ∈ U, k ∉ S → bank n b I w x k ≤ ∑ l ∈ V, netGain n b I J w x y S l

variable {n i j k : ℕ} {b : ℝ} {I J : Indices} {w x y : Vector} {U S V : Block} {h : History}

theorem keep_sum (n : ℕ) (b : ℝ) (I : Indices) (w x : Vector) (hs : S ⊆ V) :
    ∑ i ∈ V, keep n b I w x S i = ∑ i ∈ S, bank n b I w x i := by
  have he : ∑ i ∈ S, keep n b I w x S i = ∑ i ∈ V, keep n b I w x S i :=
    sum_subset hs (by intro i _ hi;exact ite_eq_right hi)
  exact he.symm.trans (sum_congr rfl fun _ hi => ite_eq_left hi)

theorem net_sum (n : ℕ) (b : ℝ) (I J : Indices) (w : Vector) (X : Load)
    (h : History) (U : Block) (hs : S ⊆ V) :
    ∑ i ∈ V, netGain n b I J w (X h) (X (U::h)) S i =
      earned w X (U::h) V + (∑ i ∈ S, bank n b J w (X (U::h)) i) -
      (earned w X h V + ∑ i ∈ S, bank n b I w (X h) i) := by
  simp only [netGain,mul_sub,sum_sub_distrib,sum_add_distrib,keep_sum _ _ _ _ _ hs,earned]
  ring

theorem collect_bank (hs : S ⊆ V) (hk : k ∈ V) (hne : k ∉ S)
    (hpay : bank n b J w y k ≤ ∑ l ∈ V, netGain n b I J w x y (insert k S) l) :
    bank n b I w x k ≤ ∑ l ∈ V, netGain n b I J w x y S l := by
  simp only [netGain,sum_sub_distrib,sum_add_distrib,keep_sum _ _ _ _ _ (insert_subset hk hs),
    keep_sum _ _ _ _ _ hs,sum_insert hne] at hpay ⊢
  linarith only [hpay]

theorem FiniteRoot.fill (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (ht : Tracks (n+1) h x I) (s : Motion x U y)
    (hf : U.card ≤ 2 → ∀ k ∈ U, y k = 1) : Receipt n b h w x I U y I := by
  refine ⟨s,ht.skip s,fun S _ => g.net hw s rfl S,?_⟩
  intro hc V hu S hs _ k hk hne
  apply collect_bank hs (hu hk) hne
  rw [bank,hf hc k hk,sub_self,(g.scaled _).zero,mul_zero]
  exact sum_nonneg fun _ _ => g.net hw s rfl _

theorem FiniteRoot.retire (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (ht : Tracks (n+1) h x I) (hc : ∀ i, x i ≤ 1) (s : Finish w x U y)
    (hi : I i = 0) (hf : 1 < vacant x U) (he : U = {i,j}) : Receipt n b h w x I U y I := by
  have hz := ht i
  rw [hi] at hz
  refine ⟨s.toMotion,ht.skip s.toMotion,fun S _ => g.net hw s.toMotion rfl S,?_⟩
  intro _ V hu S _ ha k hk _
  have hr : bank n b I w x k ≤ w k*(1-x k) :=
    mul_le_mul_of_nonneg_left ((g.scaled _).bounds (sub_nonneg.mpr (hc k))).2 (hw k)
  refine (hr.trans (s.pays k hk)).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hu (fun l _ _ => g.net hw s.toMotion rfl S)))
  refine le_of_eq (sum_congr rfl ?_)
  intro l hl
  have had : l ∉ S := fun hl' => ha l hl' (hz.finish hc hf he hl)
  simp [netGain,keep,had]

theorem FiniteRoot.pair_receipt (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (ht : Tracks (n+1) h x I) (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ 1)
    (s : Motion x {i,j} y) (hne : i ≠ j) (hi : 0 < I i) (hj : 0 < I j)
    (hf : 1 < vacant x {i,j}) (hcst : (y i-x i)+(y j-x j) = 1)
    (heq : bank n b (update I i j) w y i = bank n b (update I i j) w y j) :
    Receipt n b h w x I {i,j} y (update I i j) := by
  let A := update I i j
  let p := I i-1
  let e := I j-1
  have hp : p ≤ n := by have hh := ht.bound i; unfold p; omega
  have he : e ≤ n := by have hh := ht.bound j; unfold e; omega
  have hpi : I i = p+1 := by unfold p;omega
  have hej : I j = e+1 := by unfold e;omega
  have hai : A i = min (p+1) e := by simp [A,update,← hpi,e]
  have haj : A j = min (e+1) p := by simp [A,update,hne.symm,← hej,p]
  have fi := g.fee_paid hw s (hx i) hp he hpi hai
  have fj := g.fee_paid hw s (hx j) he hp hej haj
  have hn : ∀ S k, 0 ≤ netGain n b I A w x y S k := by
    intro T k
    by_cases hk : k=i
    · subst k
      exact (mul_nonneg (mul_nonneg (hw i) ((g.scaled _).bounds (sub_nonneg.mpr (s.cap i))).1)
        (show 0 ≤ shareAt b p e (y i-x i) from (blend_range _ _ _ _).1)).trans (fi T)
    by_cases hl : k=j
    · subst k
      exact (mul_nonneg (mul_nonneg (hw j) ((g.scaled _).bounds (sub_nonneg.mpr (s.cap j))).1)
        (show 0 ≤ shareAt b e p (y j-x j) from (blend_range _ _ _ _).1)).trans (fj T)
    exact g.net hw s (by simp [A,update,hk,hl]) T
  refine ⟨s,ht.move s hi hj hx hc hf rfl (by rw [sum_pair hne,hcst]),hn,?_⟩
  intro _ V hu T hs _ k hk hnot
  apply collect_bank hs (hu hk) hnot
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun l _ _ => hn (insert k T) l))
  rw [sum_pair hne]
  have h₁ := fi (insert k T)
  have h₂ := fj (insert k T)
  change bank n b A w y i = bank n b A w y j at heq
  rw [← heq] at h₂
  have hsum := shareAt_pair b p e (y i-x i)
  rw [show 1-(y i-x i)=y j-x j by linarith only [hcst]] at hsum
  have htot : bank n b A w y i ≤
      netGain n b I A w x y (insert k T) i + netGain n b I A w x y (insert k T) j := by
    linarith only [h₁,h₂,congrArg (fun u => bank n b A w y i * u) hsum]
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact htot
  · exact heq.symm.trans_le htot

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

variable {n : ℕ} {b : ℝ} {w x : Vector} {I : Indices} {h : History} {U V W S : Block}

theorem FiniteRoot.route (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (ht : Tracks (n+1) h x I) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1) (U : Block) :
    ∃ a : Indices × Vector, Receipt n b h w x I U a.2 a.1 := by
  by_cases hc : U.card ≤ 2
  · rcases le_or_gt (vacant x U) 1 with hf|hf
    · obtain ⟨y,s,he⟩ := Motion.fill x hb hf
      exact ⟨(I,y),g.fill hw ht s (fun _ => he)⟩
    obtain ⟨i,j,hne,rfl⟩ := overfull hx hc hf
    rcases Nat.eq_zero_or_pos (I i) with hi|hi
    · obtain ⟨y,s⟩ := final_move w hx hb {i,j}
      exact ⟨(I,y),g.retire hw ht hb s hi hf rfl⟩
    rcases Nat.eq_zero_or_pos (I j) with hj|hj
    · obtain ⟨y,s⟩ := final_move w hx hb {i,j}
      exact ⟨(I,y),g.retire hw ht hb s hj hf (pair_comm ..)⟩
    have hs : x i+x j ≤ 1 := by rw [vacant,sum_pair hne] at hf;linarith only [hf]
    obtain ⟨y,s,ha,he⟩ := (g.scaled (update I i j i)).balance
      (g.scaled (update I i j j)) hw hx hb hne hs
    exact ⟨(update I i j,y),g.pair_receipt hw ht hx hb s hne hi hj hf ha he⟩
  have s : Motion x U x := ⟨fun _ => le_rfl,hb,fun _ _ => rfl,by simp⟩
  exact ⟨(I,x),g.fill hw ht s (fun hu => (hc hu).elim)⟩

/-- The transition takes a finite prefix and the incoming row. It does
not take a future graph, a time limit or a certificate of the promise. -/
def machine (b : ℝ) (n : ℕ) (w : Vector) : History → Indices × Vector
  | [] => (fun _ => n+1,fun _ => 0)
  | U::h => let a := machine b n w h
            Classical.epsilon (fun z : Indices × Vector => Receipt n b h w a.2 a.1 U z.2 z.1)

def timer (b : ℝ) (n : ℕ) (w : Vector) (h : History) := (machine b n w h).1
def play (b : ℝ) (n : ℕ) (w : Vector) (h : History) := (machine b n w h).2

theorem FiniteRoot.state (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i) (h : History) :
    Tracks (n+1) h (play b n w h) (timer b n w h) ∧
    (∀ i, 0 ≤ play b n w h i) ∧ (∀ i, play b n w h i ≤ 1) := by
  induction h with
  | nil => exact ⟨Tracks.start _,fun _ => le_rfl,fun _ => zero_le_one⟩
  | cons U h ih =>
    have hr := Classical.epsilon_spec (g.route hw ih.1 ih.2.1 ih.2.2 U)
    exact ⟨hr.tracks,fun i => (ih.2.1 i).trans (hr.grows i),hr.cap⟩

theorem FiniteRoot.chosen (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i) (h : History) (U : Block) :
    Receipt n b h w (play b n w h) (timer b n w h) U (play b n w (U::h)) (timer b n w (U::h)) := by
  obtain ⟨ht,hl,hu⟩ := g.state hw h
  exact Classical.epsilon_spec (g.route hw ht hl hu U)

theorem FiniteRoot.feasible (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i) :
    Feasible (play b n w) := by
  have hr := fun h U => g.chosen hw h U
  refine ⟨fun _ => rfl,fun h => (g.state hw h).2.1,fun h => (g.state hw h).2.2,
    fun h U => (hr h U).grows,fun h U => (hr h U).stay,?_⟩
  intro h U
  simpa only [gain,mass,sum_sub_distrib] using (hr h U).budget

/-- S records unmarked labels that a comparison matching could still take.
Insertion of today's label into yesterday's S handles a matching edge. -/
theorem FiniteRoot.prefix_bound (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (hl : Legal 2 V h) (hm : Matching h W) (hp : PathBound (n+1) h)
    (ha : Clear (n+1) h S) (hd : S ⊆ V) (hu : ∀ i ∈ S, i ∉ W) :
    rate b * ((∑ i ∈ W, w i) + ∑ i ∈ S, w i) ≤
      earned w (play b n w) h V +
      ∑ i ∈ S, bank n b (timer b n w h) w (play b n w h) i := by
  induction hm generalizing S with
  | nil =>
    have hi : ∀ i, bank n b (timer b n w []) w (play b n w []) i = w i*price n b (n+1) 1 := by
      intro i
      change w i*price n b (n+1) (1-0) = _
      rw [sub_zero]
    have hz : earned w (play b n w) [] V = 0 := by simp [earned,play,machine]
    rw [sum_empty,zero_add,hz,zero_add]
    exact le_trans (le_of_eq (mul_sum ..)) (sum_le_sum fun i _ => by
      rw [hi,mul_comm]; exact mul_le_mul_of_nonneg_left g.seed (hw i))
  | @skip h W U _ ih =>
    rw [PathBound] at hp
    have hyp := ih (fun A hh => hl _ (List.mem_cons_of_mem U hh)) hp.1 ha.prev hd hu
    have hg := sum_nonneg (s:=V) (fun i _ => (g.chosen hw h U).safe S i)
    rw [net_sum n b _ _ w (play b n w) h U hd] at hg
    exact hyp.trans (sub_nonneg.mp hg)
  | @edge h W U i _ hi hni ih =>
    obtain ⟨hs,hcard⟩ := hl U (List.mem_cons_self ..)
    have hnot : i ∉ S := fun hiS => hu i hiS (mem_insert_self ..)
    have hs' : insert i S ⊆ V := insert_subset (hs hi) hd
    have hu' : ∀ l ∈ insert i S, l ∉ W := by
      intro l hl'
      rcases mem_insert.mp hl' with rfl|hz
      · exact hni
      · exact fun hmem => hu l hz (mem_insert_of_mem hmem)
    have ha' := ha.extend hp hi
    rw [PathBound] at hp
    have hyp := ih (fun A hh => hl _ (List.mem_cons_of_mem U hh)) hp.1 ha' hs' hu'
    have hg := (g.chosen hw h U).claim hcard V hs S hd ha i hi hnot
    rw [net_sum n b _ _ w (play b n w) h U hd] at hg
    rw [sum_insert hnot,sum_insert hnot] at hyp
    rw [sum_insert hni]
    linarith only [hyp,hg]

theorem FiniteRoot.path_guarantee (g : FiniteRoot n b) (hw : ∀ i, 0 ≤ w i)
    (hp : PathBound (n+1) h) (hl : Legal 2 V h) : promise w (play b n w) h V (rate b) := by
  intro W hm
  have hh := g.prefix_bound hw hl hm hp (S:=∅) (by simp [Clear]) (empty_subset V) (by simp)
  simpa only [sum_empty,add_zero] using hh

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset Caps
noncomputable section

/-- A promise can refer to the offline set and to the input, but the
policy sees just the known labels and weights and the revealed prefix. -/
def OnInputs (F : Block → History → Prop) : Set ℝ :=
  {d | ∀ (V : Block) (w : Vector), (∀ i, 0 ≤ w i) →
    ∃ x, Feasible x ∧ ∀ h, F V h → Legal 2 V h → promise w x h V d}

def AtRank (N : ℕ) : Set ℝ := OnInputs fun _ h => rankBound N h
def AtLabels (N : ℕ) : Set ℝ := OnInputs fun V _ => V.card ≤ N
def AtPath (D : ℕ) : Set ℝ := OnInputs fun _ h => PathBound D h
def Short (D : ℕ) (h : History) := ∀ i S, ¬ Walk h (D+1) i S
def AtDepth (D : ℕ) : Set ℝ := OnInputs fun _ h => Short D h

variable {n d D i : ℕ} {b c : ℝ} {h : History} {U V S : Block} {F : Block → History → Prop}

theorem Walk.subset (hp : Walk h d i S) (hl : Legal 2 V h) :
    S ⊆ V ∧ (0 < d → i ∈ V) := by
  induction hp with
  | start => exact ⟨empty_subset _,fun h => (lt_irrefl 0 h).elim⟩
  | @skip h d i S U _ ih => exact ih (fun A ha => hl A (List.mem_cons_of_mem U ha))
  | @link h d i S j U _ _ hu ih =>
    subst U
    have hs := (hl {i,j} (List.mem_cons_self ..)).1
    exact ⟨insert_subset (hs (mem_insert_self ..))
      (ih (fun A ha => hl A (List.mem_cons_of_mem _ ha))).1,
      fun _ => hs (mem_insert_of_mem (mem_singleton_self j))⟩

theorem labels_short (hl : Legal 2 V h) (hc : V.card ≤ D+1) : Short D h := by
  intro i S hp
  obtain ⟨hne,hs,_⟩ := hp.simple
  obtain ⟨hu,hv⟩ := hp.subset hl
  have ht := card_le_card (insert_subset (hv (Nat.zero_lt_succ _)) hu)
  rw [card_insert_of_notMem hne,hs] at ht
  omega

theorem Marked.long (hm : Marked D h i) : ∃ j S, Walk h (D+1) j S := by
  induction hm with
  | endpair hp he hu _ => exact ⟨_,_,.link hp he hu⟩
  | skip U _ ih =>
    obtain ⟨j,S,hp⟩ := ih
    exact ⟨j,S,.skip U hp⟩

theorem short_path (hs : Short D h) : PathBound D h := by
  induction h with
  | nil => trivial
  | cons U h ih =>
    have hp : Short D h := fun i S hw => hs i S (.skip U hw)
    rw [PathBound]
    refine ⟨ih hp,?_⟩
    intro i _ hm
    obtain ⟨j,S,hw⟩ := hm.long
    exact hp j S hw

theorem FiniteRoot.achieves (g : FiniteRoot n b)
    (suff : ∀ V h, Legal 2 V h → F V h → PathBound (n+1) h) :
    rate b ∈ OnInputs F := by
  intro V w hw
  exact ⟨play b n w,g.feasible hw,fun h hf hl => g.path_guarantee hw (suff V h hl hf) hl⟩

/-- The same value holds for any intermediate promise containing the
fixed-size hard instances. In particular, one may simultaneously impose
the cap of three, a horizon, and the bound on the number of labels. -/
theorem FiniteRoot.intermediate (g : FiniteRoot n b)
    (suff : ∀ V h, Legal 2 V h → F V h → PathBound (n+1) h)
    (hard : ∀ h : History, h.length = n+2 → Both 3 2 (range (n+2)) h → F (range (n+2)) h) :
    IsGreatest (OnInputs F) (rate b) := by
  refine ⟨g.achieves suff,?_⟩
  intro c hc
  apply g.table_upper
  intro w hw
  obtain ⟨x,hx,he⟩ := hc (range (n+2)) w hw
  exact ⟨x,hx,fun h hl hB => he h (hard h hl hB) hB.1⟩

theorem exact_by_path (n : ℕ) :
    ∃ b, FiniteRoot n b ∧ (∀ a, FiniteRoot n a → a = b) ∧
      IsGreatest (AtPath (n+1)) (rate b) ∧ IsGreatest (AtDepth (n+1)) (rate b) := by
  obtain ⟨b,g⟩ := finite_exists n
  refine ⟨b,g,fun _ h => h.unique g,?_,?_⟩
  · apply g.intermediate (F:=fun _ h => PathBound (n+1) h) (fun _ _ _ h => h)
    intro h hl _
    exact rank_path (hl ▸ rank_length h)
  · apply g.intermediate (F:=fun _ h => Short (n+1) h) (fun _ _ _ h => short_path h)
    intro h _ hB
    exact labels_short hB.1 (card_range _).le

theorem exact_by_rank (n : ℕ) :
    ∃ b, FiniteRoot n b ∧ (∀ a, FiniteRoot n a → a = b) ∧
      IsGreatest (AtRank (n+2)) (rate b) ∧ IsGreatest (AtLabels (n+2)) (rate b) := by
  obtain ⟨b,g⟩ := finite_exists n
  refine ⟨b,g,fun _ h => h.unique g,?_,?_⟩
  · apply g.intermediate (F:=fun _ h => rankBound (n+2) h) (fun _ _ _ h => rank_path h)
    intro h hl _
    exact hl ▸ rank_length h
  · apply g.intermediate (F:=fun V _ => V.card ≤ n+2) (fun _ _ hl h => short_path (labels_short hl h))
    exact fun _ _ _ => (card_range _).le

theorem FiniteRoot.lower (g : FiniteRoot n b) : rate b ∈ AtLength (n+2) := by
  intro V w hw
  refine ⟨play b n w,g.feasible hw,?_⟩
  intro h hl hL
  exact g.path_guarantee hw (rank_path (hl ▸ rank_length h)) hL

theorem exact_by_horizon (n : ℕ) :
    ∃ b, FiniteRoot n b ∧ (∀ a, FiniteRoot n a → a = b) ∧
      IsGreatest (AtLength (n+2)) (rate b) ∧
      ∀ k, 3 ≤ k → IsGreatest (WithCap (n+2) k) (rate b) := by
  obtain ⟨b,g⟩ := finite_exists n
  exact ⟨b,g,fun _ h => h.unique g,
    ⟨g.lower,fun _ h => g.upper (le_refl 3) (atLength_sub (n+2) 3 h)⟩,
    fun k hk => ⟨atLength_sub _ _ g.lower,fun _ h => g.upper hk h⟩⟩

end
end DegreeGap.Pair
