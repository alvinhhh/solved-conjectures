import KZExtend
import KZSites

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth

variable {n q i r j s k d : ℕ} {x y z : ℤ} {u v w : ℝ}

private theorem aligned (hr : r < 6) (hs : s < 6) (hd : used d)
    (he : left n i r + left n j s + right n k d = 1) :
    1 ≤ input n i r + input n j s + output n k d := by
  have h : (6*i+r)+(6*j+s) = 12*k+d := by unfold left right at he; omega
  have h1 : ((score d * 2^k : ℕ) : ℝ) ≤ (cost i r : ℝ) + cost j s := by
    exact_mod_cast minimum hd hr hs h
  unfold input output
  linarith only [mul_le_mul_of_nonneg_left h1 (scale_pos n).le]

private theorem blocks (hx : Word n x u) (hy : Word n y v) (hz : Word n z w)
    (he : x+y+z = 1) : 1 ≤ u+v+w := by
  rcases hx with ⟨rfl,_⟩ | ⟨i,r,hi,hr,rfl,rfl⟩ | ⟨i,r,hi,hr,rfl,rfl⟩
  · exact (hy.separate hz (by omega)).elim
  · rcases hy with ⟨rfl,_⟩ | ⟨j,s,hj,hs,rfl,rfl⟩ | ⟨j,s,hj,hs,rfl,rfl⟩ <;>
      rcases hz with ⟨rfl,_⟩ | ⟨k,d,hk,hd,rfl,rfl⟩ | ⟨k,d,hk,hd,rfl,rfl⟩ <;>
      first
      | exact aligned hr hs hd he
      | rw [add_right_comm]; exact aligned hr hd hs (by rw [add_right_comm]; exact he)
      | (try unfold left at *); (try unfold right at *); (try unfold used at *); omega
  · rcases hy with ⟨rfl,_⟩ | ⟨j,s,hj,hs,rfl,rfl⟩ | ⟨j,s,hj,hs,rfl,rfl⟩ <;>
      rcases hz with ⟨rfl,_⟩ | ⟨k,d,hk,hd,rfl,rfl⟩ | ⟨k,d,hk,hd,rfl,rfl⟩ <;>
      first
      | rw [add_assoc, add_comm]; exact aligned hs hd hr (by rw [add_assoc, add_comm] at he; exact he)
      | (try unfold left at *); (try unfold right at *); (try unfold used at *); omega

def seed (n q : ℕ) (a : ZMod q) (u : ℝ) : Prop := ∃ x : ℤ, a = x ∧ Word n x u

theorem low_seed (hq : 72*(n+4) ≤ q) : Low (seed n q) := by
  have h0 : Word n 0 0 := Or.inl ⟨rfl,rfl⟩
  constructor
  · exact ⟨0,by simp,h0⟩
  · rintro a u v ⟨x,rfl,hx⟩ ⟨y,he,hy⟩
    have he' := Word.inject hq hx hy he
    subst y
    exact hx.unique hy
  · rintro a b u v ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ he
    have h1 := Word.lift_eq hq hx hy h0 (by simpa using he)
    exact hx.separate hy (by omega)
  · rintro a u ⟨x,rfl,hx⟩ hn
    apply hx.bounded
    rintro rfl
    simp at hn
  · rintro a b c u v w ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩ he
    exact blocks hx hy hz (Word.lift_eq hq hx hy hz he)

/-- A point of the cyclic group polytope realizing all designated input and output values. -/
theorem trial (hq : 72*(n+4) ≤ q) : ∃ f ∈ poly q,
    (∀ i ≤ n+3, ∀ r < 6, f (left n i r) = input n i r) ∧
    (∀ k ≤ n+2, ∀ d, used d → f (right n k d) = output n k d) := by
  obtain ⟨f,hf,h⟩ := (low_seed hq).extend
  exact ⟨f,hf,fun i hi r hr => h _ _ ⟨_,rfl,Or.inr (Or.inl ⟨i,r,hi,hr,rfl,rfl⟩)⟩,
    fun k hk d hd => h _ _ ⟨_,rfl,Or.inr (Or.inr ⟨k,d,hk,hd,rfl,rfl⟩)⟩⟩

end CyclicGrowth

#print axioms CyclicGrowth.seed
#print axioms CyclicGrowth.low_seed
#print axioms CyclicGrowth.trial
