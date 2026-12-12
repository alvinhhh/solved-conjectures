import MedArea
noncomputable section
namespace Med
variable {s : Site} {u v w q : E}
def Ray (u x : E) := ∃ a : ℝ, 0 < a ∧ x = a • u

lemma Least.lin (h : Least s u v w) : w = -(u+v) :=
  eq_neg_of_add_eq_zero_right h.center

lemma Least.short (h : Least s u v w) (g : q ∈ s.C) (p : q ∈ s.P)
    {a b : ℝ} (A : 0 < a) (B : 0 ≤ b) (ab : b ≤ a) (L : a < 1)
    (e : q = a • u + b • v) : False := by
  have nq : q ≠ 0 := by
    intro z
    have eq : D q v = a * D u v := by rw [e]; simp [D]; ring
    rw [z,show D 0 v = 0 by simp [D]] at eq
    exact mul_ne_zero A.ne' h.toTri.indep eq.symm
  have t : Tri s q v w :=
    ⟨⟨g,p,nq⟩,h.V,h.W,1,a-b,a,by norm_num,sub_nonneg.mpr ab,A.le,by linarith,
      by rw [e,h.lin]; module⟩
  have l := h.low t
  have e1 : area q v w = (1+2*a-b) * D u v := by rw [e,h.lin]; simp [area,D]; ring
  have e2 : area u v w = 3 * D u v := by rw [h.lin]; simp [area,D]; ring
  rw [e1,e2,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (show 0<1+2*a-b by linarith)] at l
  exact (not_lt.mpr l) (mul_lt_mul_of_pos_right (by linarith) (abs_pos.mpr h.toTri.indep))

lemma Least.cone (h : Least s u v w) (g : Good s q)
    {a b : ℝ} (B : 0 < b) (ab : b ≤ a) (e : q = a • u + b • v) : False := by
  have A := B.trans_le ab
  have frac := (div_le_one A).mpr ab
  rcases le_or_gt 1 b with big|sm
  · have mem := pair s.cv s.hz g.2.1 h.V.2.1 (show 0 ≤ 1/a by positivity)
      (sub_nonneg.mpr frac) (by linarith [div_le_div_of_nonneg_right big A.le])
    have eq : -w = (1/a) • q + (1-b/a) • v := by
      rw [h.lin,neg_neg,e,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ A.ne',
        inv_mul_eq_div]
      module
    exact h.W.2.2 (s.no h.W.1 h.W.2.1 (by rwa [eq]))
  let m := (⌊a⌋:ℝ)
  have ml : 0 ≤ m := by unfold m; exact_mod_cast Int.floor_nonneg.mpr A.le
  have ma : m ≤ a := Int.floor_le a
  have r0 : 0 ≤ a-m := by linarith
  have r1 : a-m < 1 := by linarith [show a<m+1 from Int.lt_floor_add_one a]
  have mem := pair s.cv s.hz g.2.1 h.V.2.1 (sub_nonneg.mpr ((div_le_one A).mpr ma))
    (show 0 ≤ m/a*b by positivity)
    (by linarith [mul_le_of_le_one_right (div_nonneg ml A.le) sm.le])
  have t : q - m • u ∈ s.P := by
    have eq : q - m • u = (1-m/a) • q + (m/a*b) • v := by
      rw [e,sub_smul,one_smul,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ A.ne']
      module
    rwa [eq]
  have k := s.sub (show (0:E) ∈ s.C by rw [← h.center]; exact s.tri h.U.1 h.V.1 h.W.1)
    ⌊a⌋ g.1 h.U.1
  rcases le_total b (a-m) with le|le
  · exact h.short k t (B.trans_le le) B.le le r1 (by change q - m • u = _; rw [e]; module)
  · exact h.swap.short k t B r0 le sm (by change q - m • u = _; rw [e]; module)

lemma Least.sector (h : Least s u v w) (g : Good s q) {a b : ℝ}
    (A : 0 ≤ a) (B : 0 ≤ b) (e : q = a • u + b • v) : Ray u q ∨ Ray v q := by
  rcases lt_or_eq_of_le A with ha|ha
  · rcases lt_or_eq_of_le B with hb|hb
    · rcases le_total b a with l|l
      · exact (h.cone g hb l e).elim
      · exact (h.swap.cone g ha l (by rw [e,add_comm])).elim
    · exact .inl ⟨a,ha,by simpa [← hb] using e⟩
  · rcases lt_or_eq_of_le B with hb|hb
    · exact .inr ⟨b,hb,by simpa [← ha] using e⟩
    · exact (g.2.2 (by simpa [← ha,← hb] using e)).elim

lemma Least.rays (h : Least s u v w) (g : Good s q) :
    Ray u q ∨ Ray v q ∨ Ray w q := by
  let a := D q v / D u v
  let b := D u q / D u v
  have e : q = a • u + b • v := by
    have ne := h.toTri.indep
    apply Prod.ext <;> simp only [a,b,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp <;> unfold D <;> ring
  by_cases A : 0 ≤ a ∧ 0 ≤ b
  · rcases h.sector g A.1 A.2 e with i|i
    · exact .inl i
    · exact .inr (.inl i)
  rcases le_total a b with ab|ab
  · have an : a ≤ 0 := by by_contra! H; exact A ⟨H.le,H.le.trans ab⟩
    exact .inr (h.rot.sector g (sub_nonneg.mpr ab) (neg_nonneg.mpr an)
      (by rw [e,h.lin]; module))
  · have bn : b ≤ 0 := by by_contra! H; exact A ⟨H.le.trans ab,H.le⟩
    rcases h.rot.rot.sector g (neg_nonneg.mpr bn) (sub_nonneg.mpr ab)
      (by rw [e,h.lin]; module) with i|i
    · exact .inr (.inr i)
    · exact .inl i
end Med
