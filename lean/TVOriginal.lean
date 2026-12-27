import TVInteger
import TVReal

/-!
# Original quotas, strict exchanges and least representations

Theorems in this file use actual class counts, with no translation built
into the feasible representations. In particular a competitor may choose
a different quota.
-/

namespace ThreeVote.Family

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d : ℤ}

def profile (d x y z : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ p d ∧ 0 ≤ y ∧ y ≤ b d ∧ 0 ≤ z ∧ z ≤ a d

def wins (d x y z : ℤ) : Prop := 2 * p d * b d * a d ≤ score d x y z

def represents (d : ℤ) (u v w q : K) : Prop :=
  ∀ x y z : ℤ, profile d x y z →
    (wins d x y z → q ≤ u*x + v*y + w*z) ∧
    (¬wins d x y z → u*x + v*y + w*z ≤ q-1)

/-- Simultaneously least in all four coordinates and the only feasible
quota at the least weights. -/
def minimum (d : ℤ) (u v w q : K) : Prop :=
  represents d u v w q ∧ ∀ u' v' w' q', represents d u' v' w' q' →
    u ≤ u' ∧ v ≤ v' ∧ w ≤ w' ∧ q ≤ q' ∧ (u = u' → v = v' → w = w' → q = q')

variable {u v w q : K}

def shift (d : ℤ) (u v w : K) := u*(p d-1 : K) + v*(b d-1 : K) + w*(ell d : K)

private theorem original_point (d x y z : ℤ) :
    (profile d (x+(p d-1)) (y+(b d-1)) (z+ell d) ↔ box d x y z) ∧
    (wins d (x+(p d-1)) (y+(b d-1)) (z+ell d) ↔ d ≤ score d x y z) := by
  constructor
  · unfold profile box f
    omega
  · have eq := (score_tight d).2.2.2
    unfold wins
    rw [← eq]
    unfold score
    constructor <;> intro h <;> linarith

theorem translate :
    represents d u v w q ↔ fits d u v w (q - shift d u v w) := by
  have rewrite_point (x y z : ℤ) :
      u*((x+(p d-1) : ℤ) : K) + v*((y+(b d-1) : ℤ) : K) +
          w*((z+ell d : ℤ) : K) =
        u*x + v*y + w*z + shift d u v w := by
    unfold shift
    push_cast
    ring
  constructor
  · intro h x y z hbox
    obtain ⟨pr,win⟩ := original_point d x y z
    have he := h _ _ _ (pr.mpr hbox)
    rw [win, rewrite_point] at he
    exact ⟨fun hw => by linarith only [he.1 hw],
      fun hl => by linarith only [he.2 (not_le.mpr hl)]⟩
  · intro h x y z hbox
    obtain ⟨x',rfl⟩ : ∃ k, x = k + (p d - 1) := ⟨x - (p d - 1), by omega⟩
    obtain ⟨y',rfl⟩ : ∃ k, y = k + (b d - 1) := ⟨y - (b d - 1), by omega⟩
    obtain ⟨z',rfl⟩ : ∃ k, z = k + ell d := ⟨z - ell d, by omega⟩
    obtain ⟨pr,win⟩ := original_point d x' y' z'
    have he := h _ _ _ (pr.mp hbox)
    rw [win, rewrite_point]
    exact ⟨fun hw => by linarith only [he.1 hw],
      fun hl => by linarith only [he.2 (lt_of_not_ge hl)]⟩

private theorem from_translated (hd : 2 ≤ d) (hf : fits d u v w 1)
    (least : ∀ {u' v' w' q'}, fits d u' v' w' q' →
      u ≤ u' ∧ v ≤ v' ∧ w ≤ w' ∧ 1 ≤ q' ∧ (u = u' → v = v' → w = w' → q' = 1)) :
    minimum d u v w (1 + shift d u v w) := by
  refine ⟨translate.mpr (by rwa [add_sub_cancel_right]), ?_⟩
  intro u' v' w' q' h
  obtain ⟨hu,hv,hw,hq,he⟩ := least (translate.mp h)
  obtain ⟨hp,hb,_,hl,_⟩ := parameters hd
  have pn : 0 ≤ (p d : K) - 1 := by exact_mod_cast (show 0 ≤ p d - 1 by omega)
  have bn : 0 ≤ (b d : K) - 1 := by exact_mod_cast (show 0 ≤ b d - 1 by omega)
  have ln : 0 ≤ (ell d : K) := by exact_mod_cast hl.le
  have inc : shift d u v w ≤ shift d u' v' w' := by
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hu pn)
      (mul_le_mul_of_nonneg_right hv bn)) (mul_le_mul_of_nonneg_right hw ln)
  refine ⟨hu,hv,hw,by linarith only [inc,hq],?_⟩
  rintro rfl rfl rfl
  linarith only [he rfl rfl rfl]

theorem real_minimum (hd : 2 ≤ d) :
    minimum d (frac d (b d * a d)) (frac d (p d * a d)) (frac d (p d * b d))
      (frac d (2 * p d * b d * a d)) := by
  rw [← original_quota hd]
  have h := from_translated hd (fits_real hd) (fun h => least_real hd h)
  have eq : shift d (frac d (b d * a d)) (frac d (p d * a d)) (frac d (p d * b d)) =
      frac d (score d (p d - 1) (b d - 1) (ell d)) := by
    unfold shift frac score
    push_cast
    ring
  rwa [eq] at h

theorem integer_minimum (hd : 2 ≤ d) :
    minimum d (firstWeight d) (secondWeight d) (thirdWeight d)
      (1 + shift d (firstWeight d) (secondWeight d) (thirdWeight d)) :=
  from_translated hd (fits_integer hd) (fun h => least_integer hd h)

/-- Tight winners omitting a whole class, with explicit losing
replacements. The last loss also witnesses a pivotal weakest voter. -/
theorem distinct_types (hd : 2 ≤ d) :
    (profile d 0 (b d) (a d) ∧ wins d 0 (b d) (a d)) ∧
    (profile d (p d) 0 (a d) ∧ wins d (p d) 0 (a d)) ∧
    (profile d (p d) (b d) 0 ∧ wins d (p d) (b d) 0) ∧
    (profile d (p d-1) 1 (a d) ∧ ¬wins d (p d-1) 1 (a d)) ∧
    (profile d (p d-1) (b d) 1 ∧ ¬wins d (p d-1) (b d) 1) ∧
    (profile d (p d) (b d-1) 1 ∧ ¬wins d (p d) (b d-1) 1) ∧
    (profile d 0 (b d) (a d-1) ∧ ¬wins d 0 (b d) (a d-1)) := by
  obtain ⟨hp,hb,ha,_⟩ := parameters hd
  have pp : 0 < p d := by omega
  have bp : 0 < b d := by omega
  have ap : 0 < a d := by omega
  have hxy := mul_lt_mul_of_pos_right hb ap
  have hxz := mul_lt_mul_of_pos_left (lt_trans hb ha) bp
  have hyz := mul_lt_mul_of_pos_left ha pp
  have hz := mul_pos pp bp
  unfold profile wins score
  refine ⟨⟨by omega,by linarith⟩,⟨by omega,by linarith⟩,⟨by omega,by linarith⟩,
    ⟨by omega,by linarith only [hxy]⟩,⟨by omega,by linarith only [hxz]⟩,
    ⟨by omega,by linarith only [hyz]⟩,⟨by omega,by linarith only [hz]⟩⟩

end ThreeVote.Family

#print axioms ThreeVote.Family.translate
#print axioms ThreeVote.Family.real_minimum
#print axioms ThreeVote.Family.integer_minimum
#print axioms ThreeVote.Family.distinct_types
