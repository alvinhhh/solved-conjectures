import WordLocal
import WordCover

namespace WordsLower

abbrev Rule := ℕ → ℕ → ℕ → ℕ → Prop
def Seg (R : Rule) (x m : ℕ) := ∃ i b, R x m i b
def Down (R : Rule) := ∀ x m i b y r, R x m i b → x ≤ y → y+r ≤ x+m → R y r i b
def Score (K H m p : ℕ) := K*m ≤ 16*p+6*K*H

variable {d K H : ℕ} {w : ℕ → Fin (d+1)}

def Has (w : ℕ → Fin (d+1)) (K H x m i b : ℕ) : Prop :=
  ∃ f n, Grid w (32*K^3) K i b n f ∧ f 0 ≤ x ∧ x+m ≤ f n ∧
    2*K ≤ b ∧ width (32*K^3) i+b+2*K ≤ H

structure Valid (w : ℕ → Fin (d+1)) (K H s t : ℕ) (R : Rule) : Prop where
  down : Down R
  data : ∀ x m i b, R x m i b → s ≤ x ∧ x+m ≤ t ∧ Has w K H x m i b
  safe : ∀ x p m i b, 0 < p → R x m i b → R (x+p) m i b → Match w x p m → Score K H m p

def Zone (w : ℕ → Fin (d+1)) (K H s t C : ℕ) (A : Rule) :=
  ∃ R, Valid w K H s t R ∧ Cover (Seg R) s t C ∧ ∀ x m i b, R x m i b → A x m i b

variable {s t u C D : ℕ} {A B E : Rule}

theorem Zone.relax (Z : Zone w K H s t C A) (h : ∀ x m i b, s ≤ x → x+m ≤ t →
    A x m i b → E x m i b) : Zone w K H s t C E := by
  obtain ⟨R,v,c,a⟩ := Z
  exact ⟨R,v,c,fun x m i b r =>
    h _ _ _ _ (v.data _ _ _ _ r).1 (v.data _ _ _ _ r).2.1 (a x m i b r)⟩

theorem Zone.join (Z : Zone w K H s t C A) (Z' : Zone w K H t u D B)
    (le : s ≤ t) (le' : t ≤ u)
    (l : ∀ x m i b, s ≤ x → x+m ≤ t → A x m i b → E x m i b)
    (r : ∀ x m i b, t ≤ x → x+m ≤ u → B x m i b → E x m i b)
    (cross : ∀ x p m i b, x+m ≤ t → t ≤ x+p → A x m i b → B (x+p) m i b → Score K H m p) :
    Zone w K H s u (C+D) E := by
  obtain ⟨R,v,c,a⟩ := Z
  obtain ⟨S,v',c',a'⟩ := Z'
  let U : Rule := fun x m i b => R x m i b ∨ S x m i b
  refine ⟨U, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro x m i b y n h h1 h2
    exact h.imp (fun e => v.down _ _ _ _ _ _ e h1 h2) (fun e => v'.down _ _ _ _ _ _ e h1 h2)
  · intro x m i b h
    rcases h with h|h
    · obtain ⟨o,p,q⟩ := v.data _ _ _ _ h
      exact ⟨o,by omega,q⟩
    · obtain ⟨o,p,q⟩ := v'.data _ _ _ _ h
      exact ⟨by omega,p,q⟩
  · intro x p m i b hp h1 h2 hm
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact v.safe _ _ _ _ _ hp h1 h2 hm
    · exact cross x p m i b (v.data _ _ _ _ h1).2.1 (v'.data _ _ _ _ h2).1
        (a _ _ _ _ h1) (a' _ _ _ _ h2)
    · have := (v'.data _ _ _ _ h1).1
      have := (v.data _ _ _ _ h2).2.1
      omega
    · exact v'.safe _ _ _ _ _ hp h1 h2 hm
  · have l1 : Cover (Seg U) s t C := by
      intro x y m p q k e
      obtain ⟨z,o,h,i,b,hb⟩ := c _ _ _ p q k e
      exact ⟨z,o,h,i,b,Or.inl hb⟩
    have r1 : Cover (Seg U) t u D := by
      intro x y m p q k e
      obtain ⟨z,o,h,i,b,hb⟩ := c' _ _ _ p q k e
      exact ⟨z,o,h,i,b,Or.inr hb⟩
    exact l1.join r1
  · intro x m i b h
    rcases h with h|h
    · exact l x m i b (v.data _ _ _ _ h).1 (v.data _ _ _ _ h).2.1 (a _ _ _ _ h)
    · exact r x m i b (v'.data _ _ _ _ h).1 (v'.data _ _ _ _ h).2.1 (a' _ _ _ _ h)

theorem Zone.pad (Z : Zone w K H s t C A) : Zone w K H s (t+1) (C+2) A := by
  obtain ⟨R,v,c,a⟩ := Z
  refine ⟨R,⟨v.down,?_,v.safe⟩,c.pad,a⟩
  intro x m i b h
  obtain ⟨o,p,q⟩ := v.data _ _ _ _ h
  exact ⟨o,by omega,q⟩

theorem Zone.empty : Zone w K H s s 1 A := by
  refine ⟨fun _ _ _ _ => False,⟨?_,?_,?_⟩,Cover.empty,?_⟩ <;> simp [Down]

theorem single {i b n : ℕ} (hk : 0 < K) (ht : 0 < 32*K^3) (hi : i < d) (hb : 2*K ≤ b)
    (lim : width (32*K^3) i+b+2*K ≤ H)
    (atw : At w s (chunk d (32*K^3) i (gaps K b n))) :
    Zone w K H s (s+(chunk d (32*K^3) i (gaps K b n)).length) 1
      (fun _ _ j c => j=i ∧ c=b) := by
  obtain ⟨f,start,stop,g⟩ := grid_of_chunk ht hi (by omega) atw
  let R : Rule := fun x m j c => f 0 ≤ x ∧ x+m ≤ f n ∧ j=i ∧ c=b
  refine ⟨R,⟨?_,?_,?_⟩,Cover.trivial ?_,fun _ _ _ _ e => e.2.2⟩
  · unfold Down R
    intros; exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro x m j c ⟨l,r,rfl,rfl⟩
    exact ⟨by omega,by omega,f,n,g,l,r,hb,lim⟩
  · rintro x p m j c hp ⟨l,_,rfl,rfl⟩ h2 hm
    have a := g.within hk hb hm hp l h2.2.1
    have := Nat.mul_le_mul_left (6*K) lim
    unfold Score
    omega
  · intro x m l r
    exact ⟨i,b,by omega,by omega,rfl,rfl⟩

end WordsLower
