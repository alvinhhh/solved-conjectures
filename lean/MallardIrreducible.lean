import MallardObstruction
import MallardReduce

namespace Mallard
variable {n : ℕ} {q s : Vec n} {c : Fin n} {P F : ℕ}

private theorem same_packet (hq : ∀ i, 3 ≤ q i) {i j : Fin n} {w : V n}
    (e : packet q i + w = packet q j) : i = j ∧ w = 0 := by
  have h : i = j := by
    by_contra ne
    have t := congrArg (fun z : V n => z.1 i) e
    simp [packet,atom,ne] at t
    have := hq i
    omega
  subst j
  exact ⟨rfl,add_left_cancel (e.trans (add_zero _).symm)⟩

private def below (q : Vec n) (i : Fin n) (x : V n) :=
  ∃ k : Fin n, k.val ≤ i.val ∧ x = packet q k

private theorem edge (hn : 3 ≤ n) (hq : ∀ i, 3 ≤ q i)
    (c i j : Fin n) (ij : i.val+1 = j.val) :
    ¬Path (fun u v => trades q c u v ∧ (u ≠ packet q i ∨ v ≠ packet q j))
      (packet q i) (packet q j) := by
  intro path
  have no : ¬below q i (packet q j) := by
    rintro ⟨k,hk,e⟩
    have := (same_packet hq ((add_zero _).trans e)).1
    omega
  apply no
  refine (invariant (below q i) ?_ path).mp ⟨i,le_rfl,rfl⟩
  rintro u v w ⟨t,del⟩
  by_cases hp : 0 < u.2
  · constructor
    · rintro ⟨k,_,e⟩
      have h : u.2+w.2 = 0 := congrArg Prod.snd e
      omega
    · rintro ⟨k,_,e⟩
      exfalso
      apply thick hn hq t hp w
      rw [e]
      exact ⟨k,fun l h => by simp [packet,atom,h]⟩
  rcases t with ⟨rfl,_⟩|⟨k,rfl,_⟩|⟨k,l,kl,rfl,rfl⟩
  · exact False.elim (hp (by simp))
  · exact False.elim (hp (by simp))
  constructor
  · rintro ⟨m,hm,e⟩
    obtain ⟨rfl,rfl⟩ := same_packet hq e
    refine ⟨l,?_,add_zero _⟩
    by_contra! gt
    have hk : k = i := by omega
    have hl : l = j := by omega
    subst k;subst l
    exact del.elim (· rfl) (· rfl)
  · rintro ⟨m,hm,e⟩
    obtain ⟨rfl,rfl⟩ := same_packet hq e
    exact ⟨k,by omega,add_zero _⟩

theorem minimal (hn : 3 ≤ n) (hq : ∀ i, 3 ≤ q i) (c : Fin n) :
    Minimal (trades q c) := by
  intro x y h
  by_cases hx : 0 < x.2
  · exact isolated hn hq h hx
  rcases h with ⟨rfl,_⟩|⟨k,rfl,_⟩|⟨i,j,ij,rfl,rfl⟩
  · exact False.elim (hx (by simp))
  · exact False.elim (hx (by simp))
  exact edge hn hq c i j ij

theorem presentation (a : Base q s P F) (c : Fin n) :
    Presents s F (trades q c) ∧ Minimal (trades q c) :=
  ⟨presents a c,minimal a.1 a.2.1 c⟩

end Mallard
