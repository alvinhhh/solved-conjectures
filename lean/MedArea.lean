import MedBase
noncomputable section
namespace Med
variable {s : Site} {u v w : E}

lemma Tri.indep (h : Tri s u v w) : D u v ≠ 0 := by
  intro hd
  unfold D at hd
  have col : ∃ t : ℝ, v = t • u := by
    by_cases hx : u.1 = 0
    · have hy : u.2 ≠ 0 := fun h' => h.U.2.2 (Prod.ext hx h')
      have hx' : v.1 = 0 := (mul_eq_zero.mp (show u.2*v.1=0 by rw [hx] at hd; linarith)).resolve_left hy
      refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩ <;> simp [hx,hx',hy]
    · refine ⟨v.1/u.1,Prod.ext ?_ ?_⟩
      · simp [hx]
      · simp only [Prod.smul_snd,smul_eq_mul]
        field_simp
        linarith
  obtain ⟨t,ht⟩ := col
  rcases lt_or_ge t 0 with ht'|ht'
  · exact h.U.opp h.V (neg_pos.mpr ht') (show (0:ℝ)<1 by norm_num) (by rw [ht]; module)
  obtain ⟨a,b,c,A,B,C,_,_,_,_,e⟩ := h.weights
  apply h.U.opp h.W (add_pos_of_pos_of_nonneg A (mul_nonneg B.le ht')) C
  rw [ht] at e
  rw [← e]; module

lemma coeff {a b c : ℝ} (hs : a+b+c=1) (he : a • u+b • v+c • w=0) :
    D v w = a * area u v w := by
  have p := congrArg Prod.fst he
  have q := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_zero,Prod.snd_zero] at p q
  unfold area D
  linear_combination (w.2-v.2)*p - (w.1-v.1)*q - (v.1*w.2-v.2*w.1)*hs

lemma area_rot : area v w u = area u v w := by unfold area; ring
lemma area_swap : area v u w = -area u v w := by unfold area D; ring

lemma Tri.area_ne (h : Tri s u v w) : area u v w ≠ 0 := by
  obtain ⟨a,b,c,_,_,_,H,_,_,_,e⟩ := h.weights
  intro E0
  exact h.rot.indep (by rw [coeff H e,E0,mul_zero])

lemma Tri.integral (h : Tri s u v w) : ∃ n : ℤ, (n:ℝ) = |area u v w| := by
  obtain ⟨a,b,rfl⟩ := s.lat h.U.1
  obtain ⟨c,d,rfl⟩ := s.lat h.V.1
  obtain ⟨i,j,rfl⟩ := s.lat h.W.1
  refine ⟨|c*j-d*i+(i*b-j*a)+(a*d-b*c)|,?_⟩
  simp [area,D]

structure Least (s : Site) (u v w : E) : Prop extends Tri s u v w where
  low : ∀ {x y z}, Tri s x y z → |area u v w| ≤ |area x y z|

lemma Tri.minimize (h : Tri s u v w) : ∃ x y z, Least s x y z := by
  let R := fun (n : ℤ) => ∃ x y z, Tri s x y z ∧ (n:ℝ)=|area x y z|
  have bb : ∃ b, ∀ n, R n → b ≤ n := by
    refine ⟨0,?_⟩
    rintro n ⟨x,y,z,_,e⟩
    exact_mod_cast (show (0:ℝ) ≤ n by rw [e]; exact abs_nonneg _)
  obtain ⟨k,hk⟩ := h.integral
  obtain ⟨n,⟨x,y,z,hxyz,hn⟩,l⟩ := Int.exists_least_of_bdd bb ⟨k,u,v,w,h,hk⟩
  refine ⟨x,y,z,hxyz,?_⟩
  intro a b c g
  obtain ⟨m,hm⟩ := g.integral
  rw [← hn,← hm]
  exact_mod_cast l m ⟨a,b,c,g,hm⟩
lemma Least.rot (h : Least s u v w) : Least s v w u :=
  ⟨h.toTri.rot,fun g => by rw [area_rot]; exact h.low g⟩
lemma Least.swap (h : Least s u v w) : Least s v u w :=
  ⟨h.toTri.swap,fun g => by rw [area_swap,abs_neg]; exact h.low g⟩

lemma Least.first (h : Least s u v w) {a b c : ℝ}
    (A : 0<a) (ab : a ≤ b) (ac : a ≤ c) (H : a+b+c=1)
    (_ha : a<1/2) (hb : b<1/2) (hc : c<1/2)
    (e : a • u+b • v+c • w=0) : u+v+w=0 := by
  by_contra ne
  have g : Good s (u+v+w) := by
    refine ⟨s.tri h.U.1 h.V.1 h.W.1,?_,ne⟩
    have hh := combo s.cv h.U.2.1 h.V.2.1 h.W.2.1 (show 0 ≤ 1-2*a by linarith)
      (show 0 ≤ 1-2*b by linarith) (show 0 ≤ 1-2*c by linarith) (by linarith)
    have eq : u+v+w = (1-2*a) • u + (1-2*b) • v + (1-2*c) • w := by
      calc
        _ = u+v+w - (2:ℝ) • (a • u + b • v + c • w) := by rw [e,smul_zero,sub_zero]
        _ = _ := by module
    rwa [eq]
  have t : Tri s (u+v+w) v w :=
    ⟨g,h.V,h.W,a,b-a,c-a,A.le,sub_nonneg.mpr ab,sub_nonneg.mpr ac,by linarith,
      by rw [← e]; module⟩
  have l := h.low t
  have eq : area (u+v+w) v w = (1-2*a)*area u v w := by
    have f := coeff H e
    unfold area D at f ⊢; simp only [Prod.fst_add,Prod.snd_add]
    linear_combination -2*f
  rw [eq,abs_mul,abs_of_pos (show 0<1-2*a by linarith)] at l
  exact (not_lt.mpr l) (mul_lt_of_lt_one_left (abs_pos.mpr h.toTri.area_ne) (by linarith))

lemma Least.center (h : Least s u v w) : u+v+w=0 := by
  obtain ⟨a,b,c,A,B,C,H,ha,hb,hc,e⟩ := h.toTri.weights
  rcases le_total a b with ab|ba
  · rcases le_total a c with ac|ca
    · exact h.first A ab ac H ha hb hc e
    · have f := h.rot.rot.first C ca (ca.trans ab) (by linarith) hc ha hb (by rw [← e]; module)
      rw [← f]; module
  · rcases le_total b c with bc|cb
    · have f := h.rot.first B bc ba (by linarith) hb hc ha (by rw [← e]; module)
      rw [← f]; module
    · have f := h.rot.rot.first C (cb.trans ba) cb (by linarith) hc ha hb (by rw [← e]; module)
      rw [← f]; module
end Med
