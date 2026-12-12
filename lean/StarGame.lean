import StarGraph
namespace Reduction
open StarPlay Finset Vertex

def interval (N : ℕ) := range (N+1)
@[simp] theorem allowed {N d : ℕ} : d ∈ interval N ↔ d ≤ N := by simp [interval]; omega
noncomputable abbrev game (N : ℕ) := grundy edge (interval N)
noncomputable def v (N : ℕ) (A : List ℕ) := game N (star A)
def red (N : ℕ) (A : List ℕ) := A.map (fun x => x%(N+1))
def Pure (N : ℕ) := ∀ A, v N A = v N (red N A)

theorem distinct {x y N : ℕ} (h : y < x) (le : x ≤ y+N) :
    y%(N+1) ≠ x%(N+1) := by
  intro e
  have hx := Nat.mod_add_div x (N+1)
  have hy := Nat.mod_add_div y (N+1)
  by_cases b : x/(N+1) ≤ y/(N+1)
  · have := Nat.mul_le_mul_left (N+1) b
    omega
  · have := Nat.mul_le_mul_left (N+1) (show y/(N+1)+1 ≤ x/(N+1) by omega)
    rw [Nat.mul_succ] at this
    omega

theorem mod_mex (N n : ℕ) :
    IsMex (fun i => ∃ r, r < n ∧ n ≤ r+N ∧ r%(N+1) = i) (n%(N+1)) := by
  constructor
  · rintro ⟨r,h,g,e⟩
    exact distinct h g e
  · intro i hi
    have t := Nat.mod_lt n (show 0 < N+1 by omega)
    have a := Nat.mod_add_div n (N+1)
    refine ⟨i+(N+1)*(n/(N+1)),by omega,by omega,?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem seg_value (N a l n : ℕ) : game N (seg a l n) = n%(N+1) := by
  induction n using Nat.strongRecOn generalizing a l with
  | ind n ih =>
    apply (grundy_mex edge (interval N) _).unique
    have eq : (fun i => ∃ T, Move edge (interval N) (seg a l n) T ∧ game N T = i) =
        (fun i => ∃ r, r < n ∧ n ≤ r+N ∧ r%(N+1) = i) := by
      funext i
      apply propext
      constructor
      · rintro ⟨T,h,rfl⟩
        have lt := h.lt
        have sub : seg a l n ⊆ star (List.replicate (a+1) (l+n)) := by
          rintro (_|⟨b,i⟩) hx
          · exact (hub_seg hx).elim
          obtain ⟨rfl,_,hi⟩ := tip_seg.mp hx
          apply tip_star.mpr
          simpa [width,List.getElem?_replicate] using hi
        obtain ⟨b,t,r,_,rfl⟩ := noHub_segment (Subset.trans h.1 sub) h.2.2.2.2
          (fun hh => hub_seg (h.1 hh))
        have hd := allowed.mp h.2.2.1
        rw [card_sdiff_of_subset h.1,seg_card,seg_card] at hd
        simp only [seg_card] at lt
        exact ⟨r,lt,by omega,(ih r lt _ _).symm⟩
      · rintro ⟨r,lt,le,rfl⟩
        have sub : seg a l r ⊆ seg a l n := by
          rintro (_|⟨b,i⟩) hx
          · exact (hub_seg hx).elim
          obtain ⟨rfl,lo,hi⟩ := tip_seg.mp hx
          exact tip_seg.mpr ⟨rfl,lo,by omega⟩
        have diff : seg a l n \ seg a l r = seg a (l+r) (n-r) := by
          ext z
          cases z with
          | hub => simp
          | tip b i =>
            by_cases e : b = a
            · simp [e]; omega
            · simp [e]
        refine ⟨seg a l r,?_,ih _ lt _ _⟩
        rw [Move,diff,seg_card,allowed]
        exact ⟨sub,by omega,by omega,seg_conn _ _ _,seg_conn _ _ _⟩
    rw [eq]
    exact mod_mex N n

inductive Cuts (N : ℕ) : List ℕ → List ℕ → Prop
  | head {x y L} (lt : y < x) (le : x ≤ y+N) : Cuts N (x::L) (y::L)
  | tail {A B} (x) (h : Cuts N A B) : Cuts N (x::A) (x::B)

def top : List ℕ → ℕ
  | [] => 0
  | x::L => max x (top L)

def Center (N : ℕ) (A : List ℕ) (i : ℕ) :=
  ∃ r, r ≤ top A ∧ A.sum+1 ≤ r+N ∧ r%(N+1)=i
def options (N : ℕ) (A : List ℕ) (i : ℕ) :=
  (∃ B, Cuts N A B ∧ v N B = i) ∨ Center N A i

variable {A B C : List ℕ} {N : ℕ}
theorem top_sum (A : List ℕ) : top A ≤ A.sum := by
  induction A <;> simp [top]; omega

theorem width_top (A : List ℕ) (a : ℕ) : width A a ≤ top A := by
  induction A generalizing a with
  | nil => simp [top]
  | cons x L ih =>
    cases a with
    | zero => simp [top]
    | succ b => exact le_trans (ih b) (le_max_right _ _)

theorem top_width (A : List ℕ) : ∃ a, width A a = top A := by
  induction A with
  | nil => exact ⟨0,rfl⟩
  | cons x L ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases h : top L ≤ x
    · exact ⟨0,by simp [top,max_eq_left h]⟩
    · exact ⟨a+1,by simp [top,ha,max_eq_right (le_of_not_ge h)]⟩

theorem Cuts.lt (h : Cuts N A B) : B.sum < A.sum := by
  induction h <;> simp_all

theorem cut_iff : Cuts N A B ↔ ∃ a d, d ≤ width A a ∧ 0 < d ∧ d ≤ N ∧ B = trim A a d := by
  constructor
  · intro h
    induction h with
    | @head x y L lt le =>
      exact ⟨0,x-y,by simp,by omega,by omega,by simp [trim]; omega⟩
    | tail x _ ih =>
      obtain ⟨a,d,h,g,t,rfl⟩ := ih
      exact ⟨a+1,d,h,g,t,rfl⟩
  · rintro ⟨a,d,h,g,t,rfl⟩
    induction A generalizing a with
    | nil => simp at h; omega
    | cons x L ih =>
      cases a with
      | zero =>
        rw [width_zero] at h
        exact Cuts.head (x:=x) (y:=x-d) (by omega) (by omega)
      | succ b => exact Cuts.tail x (ih b h)

theorem mex_v (N : ℕ) (A : List ℕ) : IsMex (options N A) (v N A) := by
  have e : options N A =
      (fun i => ∃ T, Move edge (interval N) (star A) T ∧ game N T = i) := by
    funext i
    apply propext
    constructor
    · rintro (⟨B,h,rfl⟩|⟨r,hr,le,rfl⟩)
      · obtain ⟨a,d,hd,g,t,rfl⟩ := cut_iff.mp h
        exact ⟨_,star_move.mpr ⟨a,d,hd,Or.inl ⟨rfl,g,allowed.mpr t⟩⟩,rfl⟩
      · obtain ⟨a,ha⟩ := top_width A
        have := top_sum A
        refine ⟨tail A a r, star_move.mpr ⟨a,r,by omega,Or.inr ⟨rfl,?_⟩⟩,seg_value _ _ _ _⟩
        rw [star_card,allowed]
        omega
    · rintro ⟨T,h,rfl⟩
      obtain ⟨a,d,le,⟨rfl,p,t⟩|⟨rfl,p,t⟩⟩ := star_move.mp h
      · exact Or.inl ⟨_,cut_iff.mpr ⟨a,d,le,p,allowed.mp t,rfl⟩,rfl⟩
      · rw [allowed,star_card] at t
        exact Or.inr ⟨d,le_trans le (width_top A a),by omega,(seg_value _ _ _ _).symm⟩
  rw [e]
  exact grundy_mex _ _ _

theorem perm_sum (h : A.Perm B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem perm_top (h : A.Perm B) : top A = top B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [top,ih]
  | swap => simp [top,max_left_comm]
  | trans _ _ h g => exact h.trans g

theorem perm_cut (p : A.Perm B) (c : Cuts N A C) : ∃ D, Cuts N B D ∧ C.Perm D := by
  induction p generalizing C with
  | nil => cases c
  | cons x _ ih =>
    cases c with
    | head h g => exact ⟨_,.head h g,.cons _ (by assumption)⟩
    | tail _ c =>
      obtain ⟨D,t,q⟩ := ih c
      exact ⟨_,.tail _ t,.cons _ q⟩
  | swap x y L =>
    cases c with
    | head h g => exact ⟨_,.tail _ (.head h g),.swap ..⟩
    | tail _ c =>
      cases c with
      | head h g => exact ⟨_,.head h g,.swap ..⟩
      | tail _ t => exact ⟨_,.tail _ (.tail _ t),.swap ..⟩
  | trans _ _ ih ig =>
    obtain ⟨D,t,q⟩ := ih c
    obtain ⟨E,s,r⟩ := ig t
    exact ⟨_,s,q.trans r⟩

theorem perm_v (N : ℕ) (h : A.Perm B) : v N A = v N B := by
  induction he : A.sum using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    have go : ∀ {X Y : List ℕ}, X.Perm Y → X.sum = n → ∀ i, options N X i → options N Y i := by
      rintro X Y p e i (⟨C,t,rfl⟩|a)
      · obtain ⟨D,s,q⟩ := perm_cut p t
        exact Or.inl ⟨D,s,(ih C.sum (e ▸ t.lt) q rfl).symm⟩
      · right
        unfold Center at *
        rw [← perm_top p,← perm_sum p]
        exact a
    apply (mex_v N A).unique
    rw [show options N A = options N B from funext fun i => propext
      ⟨go h he i,go h.symm ((perm_sum h.symm).trans he) i⟩]
    exact mex_v N B

theorem zero_v (N : ℕ) (A : List ℕ) : v N (0::A) = v N A := by
  induction he : A.sum using Nat.strongRecOn generalizing A with
  | ind n ih =>
    apply (mex_v N _).unique
    have e : options N (0::A) = options N A := by
      funext i
      apply propext
      unfold options
      apply or_congr
      · constructor
        · rintro ⟨B,c,rfl⟩
          cases c with
          | head t => omega
          | @tail _ D _ c => exact ⟨D,c,(ih _ (he ▸ c.lt) _ rfl).symm⟩
        · rintro ⟨B,c,rfl⟩
          exact ⟨_,.tail _ c,ih _ (he ▸ c.lt) _ rfl⟩
      · simp [Center,top]
    rw [e]
    exact mex_v _ _

@[simp] theorem cuts_nil : ¬ Cuts N [] B := by intro h; cases h

theorem cuts_cons {x : ℕ} :
    Cuts N (x::A) B ↔ (∃ y, y < x ∧ x ≤ y+N ∧ B = y::A) ∨
      (∃ C, Cuts N A C ∧ B = x::C) := by
  constructor
  · intro h
    cases h with
    | head h g => exact .inl ⟨_,h,g,rfl⟩
    | tail _ c => exact .inr ⟨_,c,rfl⟩
  · rintro (⟨_,h,g,rfl⟩|⟨_,c,rfl⟩)
    · exact .head h g
    · exact .tail _ c

theorem path_v (N x y : ℕ) : v N [x,y] = (x+y+1)%(N+1) := by
  induction he : x+y+1 using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    apply (mex_v N _).unique
    have e : options N [x,y] = (fun i => ∃ r, r < n ∧ n ≤ r+N ∧ r%(N+1) = i) := by
      funext i
      apply propext
      constructor
      · rintro (⟨B,c,rfl⟩|⟨r,h,g,rfl⟩)
        · simp only [cuts_cons,cuts_nil] at c
          rcases c with ⟨z,t,l,rfl⟩|⟨_,⟨z,t,l,rfl⟩|⟨_,f,_⟩,rfl⟩
          · exact ⟨z+y+1,by omega,by omega,(ih _ (by omega) z y rfl).symm⟩
          · exact ⟨x+z+1,by omega,by omega,(ih _ (by omega) x z rfl).symm⟩
          · contradiction
        · simp [top] at h
          simp at g
          exact ⟨r,by omega,by omega,rfl⟩
      · rintro ⟨r,h,g,rfl⟩
        by_cases a : r ≤ max x y
        · exact .inr ⟨r,by simpa [top] using a,by simpa [he] using g,rfl⟩
        · refine .inl ⟨[r-y-1,y],.head (by omega) (by omega),ih r h _ _ (by omega)⟩
    rw [e]
    exact mod_mex _ _

end Reduction
