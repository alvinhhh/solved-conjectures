import FrustratedCode

/-! A duplicate-free enumeration, with the successful runs as specification. -/
namespace Frustrated

def options (h : Nat) : List Mark :=
  (List.range (h+2)).flatMap fun t => (List.range t).map fun r => (t,r)

theorem mem_options {h : Nat} {b : Mark} : b ∈ options h ↔ allowed h b.1 b.2 := by
  rcases b with ⟨t,r⟩
  simp only [options,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,allowed]
  constructor
  · rintro ⟨i,hi,j,hj,rfl,rfl⟩
    exact ⟨by omega,hj⟩
  · rintro ⟨hi,hj⟩
    exact ⟨t,by omega,r,hj,rfl,rfl⟩

theorem nodup_image {α β : Type} {l : List α} {f : α → β} (h : l.Nodup)
    (u : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun a b e hab => e (u _ a _ b hab)) h

theorem nodup_rows {α β : Type} {l : List α} {f : α → List β} (h : l.Nodup)
    (d : ∀ a, (f a).Nodup)
    (u : ∀ a b x, x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => d a, List.Pairwise.imp ?_ h⟩
  intro a b ne x hx y hy e
  subst y
  exact ne (u a b x hx hy)

theorem options_nodup (h : Nat) : (options h).Nodup := by
  refine nodup_rows List.nodup_range (fun _ => nodup_image List.nodup_range ?_) ?_
  · intro a _ b _ e
    exact congrArg Prod.snd e
  · intro i j x hi hj
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨s,_,e⟩ := List.mem_map.mp hj
    exact congrArg Prod.fst e.symm

def codes : Nat → List Code
  | 0 => [[]]
  | n+1 => (codes n).flatMap fun c => (options (ht c)).map fun a => a :: c

theorem codes_nodup (n : Nat) : (codes n).Nodup := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes]
    refine nodup_rows ih (fun c => nodup_image (options_nodup (ht c)) ?_) ?_
    · intro a _ b _ e
      exact (List.cons.inj e).1
    · intro c d x hc hd
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨b,_,e⟩ := List.mem_map.mp hd
      exact (List.cons.inj e.symm).2

theorem mem_codes {n c} : c ∈ codes n ↔ valid c ∧ c.length = n := by
  induction n generalizing c with
  | zero => cases c <;> simp [codes,valid]
  | succ n ih =>
    rw [codes,List.mem_flatMap]
    constructor
    · rintro ⟨d,hd,hc⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      obtain ⟨v,e⟩ := ih.mp hd
      exact ⟨⟨v,mem_options.mp ha⟩,by rw [List.length_cons,e]⟩
    · rintro ⟨v,e⟩
      cases c with
      | nil => contradiction
      | cons a c =>
        rw [valid] at v
        exact ⟨c,ih.mpr ⟨v.1,Nat.succ.inj e⟩,List.mem_map.mpr ⟨a,mem_options.mpr v.2,rfl⟩⟩

def words (n : Nat) := (codes n).map preferences

theorem words_nodup (n : Nat) : (words n).Nodup := by
  refine nodup_image (codes_nodup n) ?_
  intro c hc d hd e
  apply build_inj (mem_codes.mp hc).1 (mem_codes.mp hd).1
  simpa only [preferences,List.reverse_reverse] using congrArg List.reverse e

theorem mem_words {n word} : word ∈ words n ↔ successful n word := by
  simp only [words,List.mem_map,mem_codes,decode_iff,and_assoc]

end Frustrated
