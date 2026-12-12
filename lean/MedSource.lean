import MedBase
noncomputable section
namespace Med
def pts (B : Set E) := {x | Z x ∧ x ∈ convexHull ℝ B}
def Mid (L : Set E) := {x | ∃ u ∈ L, ∃ v ∈ L, EvenPt u ∧ EvenPt v ∧ u ≠ v ∧ u+v=x+x}
def Mediated (B L : Set E) := B ⊆ L ∧ L ⊆ pts B ∧ L ⊆ B ∪ Mid L
def MMS (B : Set E) := {x | ∃ L, Mediated B L ∧ x ∈ L}

variable {A B L : Set E} {x u v w z : E}
lemma EvenPt.int (h : EvenPt x) : Z x := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨2*a,2*b,by push_cast; rfl⟩

lemma midpt (h : x ∈ Mid B) : Z x ∧ x ∈ convexHull ℝ B := by
  obtain ⟨p,hp,q,hq,⟨a,b,rfl⟩,⟨c,d,rfl⟩,_,e⟩ := h
  have m := (convex_convexHull ℝ B) (subset_convexHull ℝ B hp) (subset_convexHull ℝ B hq)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add] at hx hy
  constructor
  · refine ⟨a+c,b+d,Prod.ext ?_ ?_⟩ <;> simp <;> linarith
  · rw [← smul_add,e,show (1/2:ℝ) • (x+x) = x by module] at m
    exact m

lemma basic (ev : ∀ q ∈ B, EvenPt q) : B ⊆ pts B :=
  fun q h => ⟨(ev q h).int,subset_convexHull ℝ B h⟩

lemma low (ev : ∀ q ∈ B, EvenPt q) : B ∪ Mid B ⊆ MMS B := by
  have hb : B ⊆ B ∪ Mid B := Set.subset_union_left
  intro x hx
  refine ⟨B ∪ Mid B,⟨hb,Set.union_subset (basic ev) (fun _ h => midpt h),?_⟩,hx⟩
  rintro y (h|⟨p,hp,q,hq,a,b,c,d⟩)
  · exact .inl h
  · exact .inr ⟨p,hb hp,q,hb hq,a,b,c,d⟩

lemma finite_pts (fin : B.Finite) (non : B.Nonempty) : (pts B).Finite := by
  let norm := fun p : E => |p.1| + |p.2|
  obtain ⟨y,_,hh⟩ := Set.exists_max_image B norm fin non
  obtain ⟨n,hn⟩ := exists_nat_gt (norm y)
  let box := {p : E | -(n:ℝ) ≤ p.1 ∧ p.1 ≤ n ∧ -(n:ℝ) ≤ p.2 ∧ p.2 ≤ n}
  have cv : Convex ℝ box := by
    rintro p ⟨a,b,c,d⟩ q ⟨i,j,k,l⟩ r t hr ht h
    have bd : ∀ {x y z : ℝ}, x ≤ z → y ≤ z → r*x+t*y ≤ z := by
      intro x y z hx hy
      nlinarith [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy ht,
        congrArg (fun a => a*z) h]
    change -(n:ℝ) ≤ r*p.1+t*q.1 ∧ r*p.1+t*q.1 ≤ n ∧
      -(n:ℝ) ≤ r*p.2+t*q.2 ∧ r*p.2+t*q.2 ≤ n
    exact ⟨by linarith [bd (neg_le.mp a) (neg_le.mp i)],bd b j,
      by linarith [bd (neg_le.mp c) (neg_le.mp k)],bd d l⟩
  have sub : B ⊆ box := by
    intro p hp
    have h : |p.1|+|p.2| < (n:ℝ) := lt_of_le_of_lt (hh _ hp) hn
    exact ⟨by linarith [neg_le_abs p.1,abs_nonneg p.2],
      by linarith [le_abs_self p.1,abs_nonneg p.2],
      by linarith [neg_le_abs p.2,abs_nonneg p.1],
      by linarith [le_abs_self p.2,abs_nonneg p.1]⟩
  have F := Set.finite_Icc (-(n:ℤ)) n
  refine ((F.prod F).image (fun p : ℤ × ℤ => ((p.1:ℝ),(p.2:ℝ)))).subset ?_
  rintro p ⟨⟨a,b,rfl⟩,hp⟩
  obtain ⟨ha,hb,hc,hd⟩ := convexHull_min sub cv hp
  dsimp at ha hb hc hd
  exact ⟨(a,b),⟨⟨by exact_mod_cast ha,by exact_mod_cast hb⟩,
    ⟨by exact_mod_cast hc,by exact_mod_cast hd⟩⟩,rfl⟩

lemma balance (h : z ∈ convexHull ℝ ({u,v,w} : Set E)) : Bal (u-z) (v-z) (w-z) := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexJoin_singleton_left,convexHull_pair] at h
  obtain ⟨y,hy,ht⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨a,b,A,B,ab,rfl⟩ := ht
  obtain ⟨c,d,C,F,cd,rfl⟩ := hy
  have tot : a+b*c+b*d=1 := by rw [add_assoc,← mul_add,cd,mul_one,ab]
  refine ⟨a,b*c,b*d,A,mul_nonneg B C,mul_nonneg B F,by linarith,?_⟩
  simp only [smul_sub]
  generalize e : a • u + b • (c • v + d • w) = t
  calc
    _ = (a • u + b • (c • v + d • w)) - (a+b*c+b*d) • t := by module
    _ = 0 := by rw [e,tot,one_smul,sub_self]
end Med
