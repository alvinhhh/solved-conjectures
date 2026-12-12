import SliceSmall
import SliceLarge

namespace TernarySlice

variable {x y z T M p d D t k : ℝ}

theorem sort_three (x y z : ℝ) :
    ∃ a b c : ℝ, a ≤ b ∧ b ≤ c ∧ spread x y z = c-a ∧
      ∀ g : ℝ → ℝ, g x+g y+g z = g a+g b+g c := by
  unfold spread
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h]
    rcases le_total y z with h' | h'
    · exact ⟨x,y,z,h,h',by rw [max_eq_right h', min_eq_left (h.trans h')],fun _ => rfl⟩
    rw [max_eq_left h']
    rcases le_total x z with h'' | h''
    · exact ⟨x,z,y,h'',h',by rw [min_eq_left h''],fun _ => by ring⟩
    · exact ⟨z,x,y,h'',h,by rw [min_eq_right h''],fun _ => by ring⟩
  · rw [max_eq_left h, min_eq_right h]
    rcases le_total x z with h' | h'
    · exact ⟨y,x,z,h,h',by rw [max_eq_right h', min_eq_left (h.trans h')],fun _ => by ring⟩
    rw [max_eq_left h']
    rcases le_total y z with h'' | h''
    · exact ⟨y,z,x,h'',h',by rw [min_eq_left h''],fun _ => by ring⟩
    · exact ⟨z,y,x,h'',h,by rw [min_eq_right h''],fun _ => by ring⟩

theorem K_min (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M) : 7/3 ≤ K T M := by
  linarith [K_lower hM ht.le ht']

theorem K_large (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (h : 1 < |T-3*(center T : ℝ)|) : 10/3 ≤ K T M := by
  have h1 := center_min T 1
  push_cast at h1
  have h4 : 4 ≤ T := by
    by_contra! hn
    have : |T-3*(1:ℝ)| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    linarith
  linarith [K_lower hM h4 ht']

theorem K_multiple (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (h : |T-3*(center T : ℝ)| ≤ 1) (hm : 3 ∣ center T) : 6 ≤ K T M := by
  obtain ⟨m,hm⟩ := hm
  rw [hm] at h
  push_cast at h
  have h1 : 0 < (m:ℝ) := by linarith [(abs_le.mp h).2]
  have h2 : 0 < m := by exact_mod_cast h1
  have h3 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  linarith [(abs_le.mp h).1, K_half hM (by linarith) ht']

theorem centered_vertices (m : ℤ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hs : x+y+z=t) (ht : 0 ≤ t) (ht' : t ≤ 3/2) (hk : 7/3 ≤ k)
    (hk' : 1 < t → 10/3 ≤ k) (hm : t ≤ 1 → 3 ∣ m → 6 ≤ k)
    (hu : min 1 t ≤ u (x+m)+u (y+m)+u (z+m)) :
    Vertices k (E t) (min 1 t) (E (x+m)+E (y+m)+E (z+m)-E t)
      (u (x+m)+u (y+m)+u (z+m)) (w (x+m)+w (y+m)+w (z+m)) (z-x) := by
  rw [E_period, E_period, E_period]
  rcases le_or_gt t 1 with h | h
  · rw [min_eq_right h] at hu ⊢
    exact small_vertices m hxy hyz hs rfl ht h hk (hm h) hu rfl rfl
  · rw [min_eq_left h.le] at hu ⊢
    exact large_vertices m hxy hyz hs rfl h.le ht' (hk' h) hu rfl rfl

theorem E_center (T : ℝ) : E |T-3*(center T : ℝ)| = E T := by
  have h : E (T-3*(center T : ℝ)) = E T := by
    convert E_period T (-(3*center T)) using 2
    push_cast
    ring
  rcases le_total 0 (T-3*(center T : ℝ)) with hs | hs
  · rwa [abs_of_nonneg hs]
  · rwa [abs_of_nonpos hs, E_neg]

theorem numerical_vertices (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (hs : x+y+z=T) :
    Vertices (K T M) (E T) (u T) (E x+E y+E z-E T)
      (u x+u y+u z) (w x+w y+w z) (spread x y z) := by
  obtain ⟨a,b,c,hab,hbc,hr,perm⟩ := sort_three x y z
  rw [hr, perm E, perm u, perm w]
  have hsum : a+b+c=T := (perm (fun v => v)).symm.trans hs
  have hu : u T ≤ u a+u b+u c := by
    rw [← hsum]; linarith only [u_add a b, u_add (a+b) c]
  let m := center T
  let t := |T-3*(m:ℝ)|
  have he : E t = E T := E_center T
  have hv : u T = min 1 t := rfl
  have h0 : 0 ≤ t := abs_nonneg _
  have h1 : t ≤ 3/2 := centered _
  have hk := K_min hM ht ht'
  have hk' : 1 < t → 10/3 ≤ K T M := K_large hM ht ht'
  have hm : t ≤ 1 → 3 ∣ m → 6 ≤ K T M := K_multiple hM ht ht'
  rw [← he, hv]
  rw [hv] at hu
  rcases le_total 0 (T-3*(m:ℝ)) with h | h
  · have ht0 : t=T-3*(m:ℝ) := abs_of_nonneg h
    have H := centered_vertices m (x:=a-m) (y:=b-m) (z:=c-m) (by linarith)
      (by linarith) (by linarith) h0 h1 hk hk' hm (by simpa using hu)
    rw [show c-(m:ℝ)-(a-m) = c-a by ring] at H
    simpa using H
  · have ht0 : t=-(T-3*(m:ℝ)) := abs_of_nonpos h
    have hn : t ≤ 1 → 3 ∣ -m → 6 ≤ K T M := fun h₁ h₂ => hm h₁ (by simpa using h₂)
    have neg (v : ℝ) : (m:ℝ)-v+↑(-m) = -v := by push_cast; ring
    have H := centered_vertices (-m) (x:=(m:ℝ)-c) (y:=(m:ℝ)-b) (z:=(m:ℝ)-a)
      (by linarith) (by linarith) (by linarith) h0 h1 hk hk' hn (by
        simp only [neg, u_neg]; linarith only [hu])
    simp only [neg, u_neg, E_neg, w_neg] at H
    rw [show (m:ℝ)-a-(m-c) = c-a by ring,
      show E c+E b+E a = E a+E b+E c by ring,
      show u c+u b+u a = u a+u b+u c by ring,
      show w c+w b+w a = w a+w b+w c by ring] at H
    exact H

/-- The normalized numerical lemma. No integrality or ordering of the slices is needed. -/
theorem numerical (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (hs : x+y+z=T) (hp : 0 ≤ p) (hp' : p ≤ 2) (hd : 0 ≤ d)
    (hb : K T M*d ≤ E T+p*u T) :
    E T+p*u T ≤ E x+E y+E z + max (p-d) 0 * (u x+u y+u z)
      - max (d-p) 0 * (w x+w y+w z) + d*spread x y z := by
  have hf : 0 ≤ E x+E y+E z-E T := by
    rw [← hs]; linarith only [E_add x y, E_add (x+y) z]
  have hu : u T ≤ u x+u y+u z := by
    rw [← hs]; linarith only [u_add x y, u_add (x+y) z]
  have hk : u T < K T M := by linarith [K_min hM ht ht', u_le T]
  linarith only [(numerical_vertices hM ht ht' hs).combine hk (u_nonneg T)
    (E_nonneg T) hf hu hp hp' hd hb]

end TernarySlice
