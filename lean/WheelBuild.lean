import WheelShift
import PowerCover

noncomputable section
namespace RationalPower.Wheels
open Balance Circuits

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n : ℕ}
variable {X : ℕ → α} {p : ℕ}

def Fits (y : List α) (u : Template α) :=
  2*u.1.1 ≤ y.length ∧ ∃ s, y = block u.2 s y.length

structure Good (w : ℕ → α) (n : ℕ) (u : Template α) : Prop where
  basic : Least u.2 u.1.1
  start : u.1.1 < u.1.2
  bound : u.1.2 ≤ n
  visible : ∀ j, j < u.1.2 → Visible w n j u.2
  absent : block u.2 (u.1.1-1) (u.1.2+1) ∉ factors w n

theorem extend_factor {y : List α} (h : y ∈ below w n (n+1)) :
    ∃ p X, Least X p ∧ 2*p ≤ y.length ∧ block X 0 y.length = y ∧ Visible w n p X := by
  classical
  obtain ⟨hy,q,_,hq⟩ := (mem_below _ _ _ _).mp h
  obtain ⟨s,hs,hb⟩ := (mem_factors _ _ _).mp hy
  have ex : ∃ r, Admits y r := ⟨q,hq⟩
  let p := Nat.find ex
  obtain ⟨hp,hlen,hper⟩ : Admits y p := Nat.find_spec ex
  have step := (period_block w s y.length p).mp (by rw [hb]; exact hper)
  let X := fun i => w (s+i%p)
  have per : Repeats X p := fun i => by simp [X]
  have same : ∀ i, i < y.length → X i = w (s+i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases small : i < p
      · simp [X,Nat.mod_eq_of_lt small]
      · rw [show i=i-p+p by omega,per _,ih (i-p) (by omega) (by omega),
          ← Nat.add_assoc,step (i-p) (by omega)]
  have least : Least X p := by
    refine ⟨hp,per,?_⟩
    intro r hr rep
    by_contra! small
    apply small.not_ge
    refine Nat.find_min' ex ⟨hr,by omega,?_⟩
    rw [← hb]
    apply (period_block _ _ _ _).mpr
    intro i hi
    rw [Nat.add_assoc,← same _ hi,rep _,same i (by omega)]
  refine ⟨p,X,least,hlen,?_,?_⟩
  · apply Eq.trans _ hb
    apply (block_agree _ _ _ _ _).mpr
    intro i hi
    simpa only [Nat.zero_add] using same i hi
  · intro i
    have hi := Nat.mod_lt i hp
    apply (mem_fac _ _ _ _).mpr
    refine ⟨s+i%p,by omega,?_⟩
    apply (block_agree _ _ _ _ _).mpr
    intro d hd
    rw [per.reduce hp i d,same _ (by omega),Nat.add_assoc]

theorem represent {y : List α} (h : y ∈ below w n (n+1)) :
    ∃ u : Template α, Good w n u ∧ Fits y u := by
  classical
  obtain ⟨p,X,hx,hl,hb,hv⟩ := extend_factor h
  have fail : ¬ Visible w n n X := by
    intro good
    obtain ⟨i,hi,_⟩ := (mem_fac _ _ _ _).mp (good 0)
    omega
  have ex : ∃ j, ¬ Visible w n j X := ⟨n,fail⟩
  let e := Nat.find ex
  have bound : e ≤ n := Nat.find_min' ex fail
  have neg : ¬ Visible w n e X := Nat.find_spec ex
  have start : p < e := by
    by_contra! le
    apply neg
    intro i
    obtain ⟨s,hs,hs'⟩ := (mem_fac _ _ _ _).mp (hv i)
    exact (mem_fac _ _ _ _).mpr ⟨s,by omega,(block_agree _ _ _ _ _).mpr
      (fun t ht => (block_agree _ _ _ _ _).mp hs' t (by omega))⟩
  unfold Visible at neg
  push Not at neg
  obtain ⟨a,ha⟩ := neg
  let Y := fun i => X (a+1+i)
  have shift (i l : ℕ) : block Y i l = block X (a+1+i) l := by
    apply (block_agree _ _ _ _ _).mpr
    intro t _
    simp [Y,Nat.add_assoc]
  refine ⟨((p,e),Y),⟨hx.shift _,start,bound,?_,?_⟩,hl,?_⟩
  · intro j hj i
    change block Y i (j+1) ∈ _
    rw [shift]
    exact (of_not_not (Nat.find_min ex hj) : Visible w n j X) _
  · change block Y (p-1) (e+1) ∉ _
    rw [shift,show a+1+(p-1)=a+p by have := hx.pos; omega]
    intro present
    obtain ⟨s,hs,eq⟩ := (mem_factors _ _ _).mp present
    rw [block_length] at hs eq
    apply ha
    apply (mem_fac _ _ _ _).mpr
    refine ⟨s,hs,eq.trans ((block_agree _ _ _ _ _).mpr ?_)⟩
    intro d _
    rw [show a+p+d=a+d+p by omega,hx.per _]
  · obtain ⟨s,hs⟩ := hx.forward (Y:=Y) (a:=a+1) (b:=0) (fun i => by simp [Y]) 0
    exact ⟨s,hb.symm.trans ((block_agree _ _ _ _ _).mpr (fun d _ => hs d))⟩

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Fits
#print axioms RationalPower.Wheels.Good
#print axioms RationalPower.Wheels.extend_factor
#print axioms RationalPower.Wheels.represent
