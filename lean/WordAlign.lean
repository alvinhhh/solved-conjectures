import WordGrid

namespace WordsLower
namespace Grid
variable {d T M i b n : ℕ} {w : ℕ → Fin (d+1)} {f : ℕ → ℕ}

theorem span (g : Grid w T M i b n f) (hm : 0 < M)
    {l k : ℕ} (hl : l ≤ k) (hk : k ≤ n) :
    f l + (k-l)*(width T i+b) ≤ f k ∧
    f k ≤ f l + (k-l)*(width T i+b+2*M) := by
  induction k, hl using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    obtain ⟨a,c⟩ := ih (by omega)
    rw [g.step k hk, show k+1-l=k-l+1 by omega, Nat.succ_mul, Nat.succ_mul]
    have := label_lt hm k
    omega

theorem mono (g : Grid w T M i b n f) {l k : ℕ} (hl : l ≤ k) (hk : k ≤ n) :
    f l ≤ f k := by
  induction k, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    rw [g.step k hk]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem locate (_g : Grid w T M i b n f) {x : ℕ} (a : f 0 ≤ x) (c : x < f n) :
    ∃ l, l < n ∧ f l ≤ x ∧ x < f (l+1) := by
  have aux : ∀ k ≤ n, x < f k → ∃ l, l < k ∧ f l ≤ x ∧ x < f (l+1) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk h
      by_cases e : x < f k
      · obtain ⟨l,u,v,j⟩ := ih (by omega) e
        exact ⟨l,by omega,v,j⟩
      · exact ⟨k,by omega,by omega,h⟩
  exact aux n le_rfl c

theorem marked (g : Grid w T M i b n f) {k : ℕ} (hp : 0 < k) (hk : k < n) :
    mark w (f k) := by
  obtain _|k := k
  · omega
  exact ⟨g.last k (by omega), g.nonz _ hk⟩

private theorem transfer {s p m q : ℕ} (h : Match w s p m) (a : s < q) (c : q < s+m) :
    mark w q ↔ mark w (q+p) := by
  have e (x : ℕ) (l : s ≤ x) (u : x < s+m) : w x = w (x+p) := by
    have v := h (x-s) (by omega)
    rwa [show s+(x-s)=x by omega, show s+p+(x-s)=x+p by omega] at v
  unfold mark
  rw [e (q-1) (by omega) (by omega), e q (by omega) c, show q-1+p=q+p-1 by omega]

variable {j c r : ℕ} {g' : ℕ → ℕ} {s p m : ℕ}

theorem align (g : Grid w T M i b n f) (g2 : Grid w T M j c r g')
    (hm : 0 < M) (h : Match w s p m) (left : f 0 ≤ s) (right : s+m ≤ f n)
    (left' : g' 0 ≤ s+p) (right' : s+p+m ≤ g' r) (big : width T i+b+2*M < m) :
    ∃ l k, l < n ∧ k < r ∧ s < f l ∧ f l ≤ s+(width T i+b+2*M) ∧
      g' k = f l + p ∧ i = j := by
  obtain ⟨a,ha,u,v⟩ := g.locate left (by omega)
  have upper : f (a+1) ≤ s+(width T i+b+2*M) := by
    rw [g.step a ha]; have := label_lt hm a; omega
  have hn : a+1 < n := by
    by_contra bad
    rw [show a+1=n by omega] at upper
    omega
  have mk := (transfer h v (by omega)).mp (g.marked (by omega) hn)
  obtain ⟨k,hk,u',v'⟩ := g2.locate (x := f (a+1)+p) (by omega) (by omega)
  have eq : g' k = f (a+1)+p := by
    by_contra e
    exact g2.inside k hk _ (by omega) v' mk
  refine ⟨a+1,k,hn,hk,v,upper,eq,?_⟩
  have w' := h (f (a+1)-s) (by omega)
  rw [show s+(f (a+1)-s)=f (a+1) by omega,
      show s+p+(f (a+1)-s)=g' k by omega] at w'
  rw [← g.head _ hn, ← g2.head _ hk,w']

theorem follow (g : Grid w T M i b n f) (g2 : Grid w T M i c r g')
    (h : Match w s p m) (right : s+p+m ≤ g' r)
    {l k : ℕ} (a : s < f l) (e : g' k = f l+p) (hk : k < r)
    (hl : l+1 < n) (u : f (l+1) < s+m) :
    k+1 < r ∧ g' (k+1) = f (l+1)+p ∧ b+label M l = c+label M k := by
  have step := g.step l (by omega)
  have step' := g2.step k hk
  have hw : 0 < width T i := by unfold width; split <;> omega
  have mk := (transfer h (q:=f (l+1)) (by omega) u).mp (g.marked (by omega) hl)
  have le : g' (k+1) ≤ f (l+1)+p := by
    by_contra e'
    exact g2.inside _ hk _ (by omega) (by omega) mk
  have hk' : k+1 < r := by
    by_contra bad
    rw [show k+1=r by omega] at le
    omega
  have eq : g' (k+1) = f (l+1)+p := by
    by_contra bad
    have mk' := g2.marked (by omega) hk'
    have t := transfer h (q:=g' (k+1)-p) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at t
    exact g.inside l (by omega) _ (by omega) (by omega) (t.mpr mk')
  exact ⟨hk',eq,by omega⟩

end Grid
end WordsLower
