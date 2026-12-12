import WordGrowth
import WordZone

namespace WordsLower
open List

def keys (K j b : ℕ) := b = big K j ∨ b = little K j
def front (K j n : ℕ) : Rule := fun _ m i b =>
  keys K j b ∧ (i = 0 → b = big K j) ∧ m ≤ n*cap K

variable {d K j n s : ℕ} {w : ℕ → Fin (d+1)}

theorem p_zone (hk : 0 < K) {i : ℕ} (hi : i < d)
    (a : At w s (chunk d (cost K) i (pp K j n))) :
    Zone w K (cap K) s (s+(chunk d (cost K) i (pp K j n)).length) 1
      (fun _ m p b => p=i ∧ b=big K j ∧ m ≤ n*cap K) := by
  obtain ⟨_,_,b,_,c,e,_⟩ := sizes hk j i
  apply (single hk (cost_pos hk) hi (by omega : 2*K ≤ big K j) e a).relax
  rintro x m p y l r ⟨rfl,rfl⟩
  change x+m ≤ s+(chunk d (cost K) p (pp K j n)).length at r
  have := (chunk_limits hk d p j n).1
  exact ⟨rfl,rfl,by omega⟩

theorem q_zone (hk : 0 < K) {i : ℕ} (hi : i < d)
    (a : At w s (chunk d (cost K) i (qq K j n))) :
    Zone w K (cap K) s (s+(chunk d (cost K) i (qq K j n)).length) 1
      (fun _ m p b => p=i ∧ b=little K j ∧ (0 < p → m ≤ n*cap K)) := by
  obtain ⟨g,_,_,_,_,_,e,_⟩ := sizes hk j i
  apply (single hk (cost_pos hk) hi g e a).relax
  rintro x m p y l r ⟨rfl,rfl⟩
  refine ⟨rfl,rfl,?_⟩
  intro hp
  change x+m ≤ s+(chunk d (cost K) p (qq K j n)).length at r
  have := (chunk_limits hk d p j n).2.1 hp
  omega

theorem row_zone (hk : 0 < K) {i : ℕ} (hi : i < d)
    (a : At w s (rows d (cost K) (pp K j n ++ qq K j n) i)) :
    Zone w K (cap K) s (s+(rows d (cost K) (pp K j n ++ qq K j n) i).length)
      (1+2*i) (fun _ m p b => 0 < p ∧ p ≤ i ∧ keys K j b ∧ m ≤ n*cap K) := by
  induction i with
  | zero => simp only [rows,length_nil,Nat.add_zero,Nat.mul_zero]; exact Zone.empty
  | succ i ih =>
    have g : chunk d (cost K) (i+1) (pp K j n ++ qq K j n) =
        chunk d (cost K) (i+1) (pp K j n) ++ chunk d (cost K) (i+1) (qq K j n) := by
      simp [chunk]
    rw [rows,g,← append_assoc] at a ⊢
    rw [length_append,length_append,← Nat.add_assoc,← Nat.add_assoc,
      show 1+2*(i+1)=1+2*i+1+1 by omega]
    have a1 := ih (by omega) a.split.1.split.1
    have a2 := p_zone hk hi a.split.1.split.2
    have a3 := q_zone hk hi a.split.2
    rw [length_append,← Nat.add_assoc] at a3
    let E : Rule := fun _ m p b =>
      0 < p ∧ p ≤ i+1 ∧ keys K j b ∧ m ≤ n*cap K ∧ (p=i+1 → b=big K j)
    have v := a1.join (E:=E) a2 (by omega) (by omega)
      (by rintro x m p b _ _ ⟨l,r,k,u⟩; exact ⟨l,by omega,k,u,by omega⟩)
      (by rintro x m p b _ _ ⟨e,f,u⟩; exact ⟨by omega,by omega,Or.inl f,u,fun _ => f⟩)
      (by rintro x p m i b _ _ ⟨_,r,_⟩ ⟨l,_⟩; omega)
    apply v.join a3 (by omega) (by omega)
    · rintro x m p b _ _ ⟨l,r,k,u,_⟩; exact ⟨l,r,k,u⟩
    · rintro x m p b _ _ ⟨e,f,u⟩; exact ⟨by omega,by omega,Or.inr f,u (by omega)⟩
    · rintro x p m y b _ _ ⟨_,_,_,_,l⟩ ⟨r,c,_⟩
      have := l r
      obtain ⟨_,h,g,_,k,_⟩ := sizes hk j 0
      omega

theorem lap_zone (hd : 0 < d) (hk : 0 < K)
    (a : At w s (lap d (cost K) (pp K j n ++ qq K j n) (pp K j n))) :
    Zone w K (cap K) s (s+(lap d (cost K) (pp K j n ++ qq K j n) (pp K j n)).length)
      (1+2*(d-1)+2+1) (front K j n) := by
  unfold lap at *
  have l := (row_zone hk (by omega : d-1 < d) a.split.1.split.1).pad
  have r := p_zone hk hd a.split.2
  simp only [length_append,length_cons,length_nil,← Nat.add_assoc] at r ⊢
  apply l.join r (by omega) (by omega)
  · rintro x m i b _ _ ⟨p,_,k,u⟩; exact ⟨k,by omega,u⟩
  · rintro x m i b _ _ ⟨_,e,u⟩; exact ⟨Or.inl e,fun _ => e,u⟩
  · rintro x p m i b _ _ ⟨t,_⟩ ⟨u,_⟩; omega

def parts (d : ℕ) := 2*(1+2*(d-1)+2+1)+1

theorem stage_zone (hd : 0 < d) (hk : 0 < K)
    (a : At w s (stage d (cost K) (pp K j n) (qq K j n))) :
    Zone w K (cap K) s (s+(stage d (cost K) (pp K j n) (qq K j n)).length)
      (parts d) (fun _ _ _ b => keys K j b) := by
  let L := lap d (cost K) (pp K j n ++ qq K j n) (pp K j n)
  let B := chunk d (cost K) 0 (qq K j n)
  have e : stage d (cost K) (pp K j n) (qq K j n) = L ++ B ++ L := by
    simp [stage,L,B,lap,chunk]
  rw [e] at a ⊢
  let D := 1+2*(d-1)+2+1
  rw [length_append,length_append,← Nat.add_assoc,← Nat.add_assoc,
    show parts d=D+1+D by unfold parts D; omega]
  have l := lap_zone hd hk a.split.1.split.1
  have b := q_zone hk hd a.split.1.split.2
  have r := lap_zone hd hk a.split.2
  rw [length_append,← Nat.add_assoc] at r
  let E : Rule := fun x m i y =>
    (front K j n x m i y ∧ x+m ≤ s+L.length) ∨ (i=0 ∧ y=little K j)
  have v := l.join (E:=E) b (by omega) (by dsimp only [L]; omega)
    (by intro x m i y _ h f; exact Or.inl ⟨f,h⟩)
    (by rintro x m i y _ _ ⟨l,r,_⟩; exact Or.inr ⟨l,r⟩)
    (by
      rintro x p m i y _ _ ⟨_,f,_⟩ ⟨g,h,_⟩
      have := f g
      obtain ⟨_,a,b,_,c,_⟩ := sizes hk j 0
      omega)
  apply v.join r (by omega) (by dsimp only [B,L]; omega)
  · rintro x m i y _ _ (⟨⟨k,_⟩,_⟩|⟨_,f⟩)
    · exact k
    · exact Or.inr f
  · intro x m i y _ _ z; exact z.1
  · rintro x p m i y _ hp (⟨⟨_,_,u⟩,f⟩|⟨g,h⟩) ⟨_,z,_⟩
    · have len : K*(n*cost K) ≤ B.length := (chunk_limits hk d 0 j n).2.2
      change s+L.length+B.length ≤ x+p at hp
      have t := Nat.mul_le_mul_left K u
      rw [show K*(n*cap K)=2*(K*(n*cost K)) by unfold cap; ring] at t
      unfold Score; omega
    · have := z g
      obtain ⟨_,a,b,_,c,_⟩ := sizes hk j 0
      omega

end WordsLower
