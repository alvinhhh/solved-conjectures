import TripleFamily
import Mathlib.Tactic.IntervalCases

/-! The small parameter values and a connected example. -/
namespace TripleSpectrum
variable {p d : ℕ}

theorem short_all (hp : 3 ≤ p) (pos : 1 ≤ d) (hd : d ≤ p) :
    Delta (middle p) (last p) d := by
  by_cases h : 5 ≤ p
  · exact ⟨_,short h rfl (valid_family h) pos hd⟩
  have : p = 3 ∨ p = 4 := by omega
  rcases this with rfl|rfl
  · change Delta 10 11 d
    refine ⟨3*d+30,pos,3,⟨d,3,0,by unfold mass;omega,by unfold height;omega⟩,⟨d+3,1,1,by unfold mass;omega,by unfold height;omega⟩,?_⟩
    intro i u v e
    unfold mass at e
    have h1 : u ≤ 4 := by omega
    have h2 : v ≤ 4 := by omega
    unfold height
    interval_cases u <;> interval_cases v <;> omega
  · change Delta 17 22 d
    refine ⟨3*d+68,pos,4,⟨d,4,0,by unfold mass;omega,by unfold height;omega⟩,⟨d+4,2,1,by unfold mass;omega,by unfold height;omega⟩,?_⟩
    intro i u v e
    unfold mass at e
    have h1 : u ≤ 4 := by omega
    have h2 : v ≤ 4 := by omega
    unfold height
    interval_cases u <;> interval_cases v <;> omega

private theorem descend {x L d : ℕ} (c : Cut 4 5 x L d) (hd : 3 < d)
    (i u v : ℕ) (e : mass 4 5 i u v = x) :
    ∃ a b f, mass 4 5 a b f = x ∧ b+f ≤ 1 ∧ (height i u v ≤ L ↔ height a b f ≤ L) := by
  induction hn : u+v using Nat.strong_induction_on generalizing i u v with
  | h n ih =>
    by_cases sm : u+v ≤ 1
    · exact ⟨i,u,v,e,sm,Iff.rfl⟩
    obtain ⟨a,b,f,eq,lt,hi,lo⟩ :
        ∃ a b f, mass 4 5 a b f = x ∧ b+f < n ∧ height i u v ≤ height a b f+3 ∧
          height a b f ≤ height i u v+3 := by
      unfold mass at e ⊢
      unfold height
      by_cases hu : 2 ≤ u
      · exact ⟨i+1,u-2,v+1,by omega,by omega,by omega,by omega⟩
      by_cases hv : 2 ≤ v
      · exact ⟨i+2,u+1,v-2,by omega,by omega,by omega,by omega⟩
      exact ⟨i+3,0,0,by omega,by omega,by omega,by omega⟩
    obtain ⟨s,t,w,g,h,q⟩ := ih (b+f) lt a b f eq rfl
    refine ⟨s,t,w,g,h,?_⟩
    have hc := c _ _ _ eq
    have := c _ _ _ e
    omega

theorem connected_example (d : ℕ) : Delta 4 5 d ↔ 1 ≤ d ∧ d ≤ 3 := by
  constructor
  · rintro ⟨x,pos,L,⟨i,u,v,e,l⟩,⟨j,w,y,f,h⟩,c⟩
    refine ⟨pos,?_⟩
    by_contra! g
    obtain ⟨a,b,k,eq,hb,ha⟩ := descend c g i u v e
    obtain ⟨a',b',k',eq',hb',ha'⟩ := descend c g j w y f
    unfold mass at eq eq'
    have : b = b' ∧ k = k' ∧ a = a' := by omega
    obtain ⟨rfl,rfl,rfl⟩ := this
    omega
  · rintro ⟨p,q⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl|rfl|rfl
    · refine ⟨8,p,1,⟨1,0,1,rfl,rfl⟩,⟨0,2,0,rfl,rfl⟩,?_⟩
      intros;omega
    · refine ⟨9,p,1,⟨0,1,1,rfl,rfl⟩,⟨3,0,0,rfl,rfl⟩,?_⟩
      intro i u v e
      unfold mass at e
      have h1 : u ≤ 4 := by omega
      have h2 : v ≤ 4 := by omega
      unfold height
      interval_cases u <;> interval_cases v <;> omega
    · refine ⟨18,p,3,⟨3,1,1,rfl,rfl⟩,⟨6,0,0,rfl,rfl⟩,?_⟩
      intro i u v e
      unfold mass at e
      have h1 : u ≤ 4 := by omega
      have h2 : v ≤ 4 := by omega
      unfold height
      interval_cases u <;> interval_cases v <;> omega

theorem small_valid (hp : 3 ≤ p) : Allowed (middle p) (last p) p := by
  by_cases h : 5 ≤ p
  · exact valid_family h
  have : p = 3 ∨ p = 4 := by omega
  rcases this with rfl|rfl <;> unfold Allowed last middle <;> decide

theorem small_minimal : Minimal 4 5 := by
  unfold Minimal mass
  refine ⟨by omega,by omega,by intros;omega,by intros;omega,by intros;omega,?_⟩
  intro x hx
  by_cases h0 : x%3 = 0
  · exact ⟨x/3,0,0,by omega⟩
  by_cases h1 : x%3 = 1
  · exact ⟨(x-4)/3,1,0,by omega⟩
  exact ⟨(x-5)/3,0,1,by omega⟩

end TripleSpectrum
