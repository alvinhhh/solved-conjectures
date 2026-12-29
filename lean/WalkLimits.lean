import WalkLocal
import WalkDistance
import Mathlib.Tactic.FieldSimp

/-! A local edge replacement at the target. The two changed first-step
inequalities suffice, even if removing the target disconnects the graph. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {y a b : α}

structure Swing (G : Graph α) (y a b : α) : Prop where
  ay : a ∈ G.N y
  by' : b ∈ G.N y
  ab : a ≠ b
  missing : b ∉ G.N a

namespace Swing

private def adj (G : Graph α) (y a b x z : α) : Prop :=
  (x = a ∧ z = b) ∨ (x = b ∧ z = a) ∨
    (z ∈ G.N x ∧ ¬(x = a ∧ z = y) ∧ ¬(x = y ∧ z = a))

private instance (G : Graph α) (y a b x z : α) : Decidable (adj G y a b x z) := by
  unfold adj
  infer_instance

def graph (_s : G.Swing y a b) : Graph α where
  V := G.V
  N x := G.V.filter (adj G y a b x)
  sub := fun _ => filter_subset _ _
  flip := by
    intro x z hz
    obtain ⟨_,h⟩ := mem_filter.mp hz
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨had,hn,hn'⟩
    · exact mem_filter.mpr ⟨G.sub y _s.ay, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact mem_filter.mpr ⟨G.sub y _s.by', Or.inl ⟨rfl,rfl⟩⟩
    · exact mem_filter.mpr ⟨G.mem_of_adj had, Or.inr (Or.inr
        ⟨G.flip had, fun r => hn' ⟨r.2,r.1⟩, fun r => hn ⟨r.2,r.1⟩⟩)⟩
  loop := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,_⟩
    · exact _s.ab (h.symm.trans h')
    · exact _s.ab (h'.symm.trans h)
    · exact G.loop x h

variable (s : G.Swing y a b)

@[simp] lemma vertices : s.graph.V = G.V := rfl

lemma at_y : s.graph.N y = (G.N y).erase a := by
  have ya := G.adj_ne s.ay
  have yb := G.adj_ne s.by'
  ext z
  change z ∈ G.V.filter (adj G y a b y) ↔ _
  simp only [mem_filter, adj, ya, yb, false_and, false_or, true_and, not_false_eq_true,
    mem_erase]
  constructor
  · tauto
  · intro hz
    exact ⟨G.sub y hz.2, by tauto⟩

lemma at_a : s.graph.N a = insert b ((G.N a).erase y) := by
  have ay := (G.adj_ne s.ay).symm
  ext z
  change z ∈ G.V.filter (adj G y a b a) ↔ _
  have hb := G.sub y s.by'
  have ha : z ∈ G.N a → z ∈ G.V := fun h => G.sub a h
  simp only [mem_filter, adj, ay, s.ab, mem_insert, mem_erase]
  grind

lemma at_b : s.graph.N b = insert a (G.N b) := by
  have byn := (G.adj_ne s.by').symm
  ext z
  change z ∈ G.V.filter (adj G y a b b) ↔ _
  have ha := G.sub y s.ay
  have hb : z ∈ G.N b → z ∈ G.V := fun h => G.sub b h
  simp only [mem_filter, adj, byn, s.ab.symm, mem_insert]
  grind

lemma elsewhere {x : α} (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) :
    s.graph.N x = G.N x := by
  ext z
  change z ∈ G.V.filter (adj G y a b x) ↔ _
  have hz : z ∈ G.N x → z ∈ G.V := fun h => G.sub x h
  simp only [mem_filter, adj, xy, xa, xb]
  tauto

lemma y_degree : s.graph.D y + 1 = G.D y := by
  unfold D
  rw [s.at_y, card_erase_add_one s.ay]

lemma mass_eq : s.graph.mass s.graph.V = G.mass G.V := by
  have hy := G.mem_of_adj s.ay
  have hb := G.sub y s.by'
  have hyb := G.adj_ne s.by'
  have hby : b ∈ G.V.erase y := mem_erase.mpr ⟨hyb.symm,hb⟩
  have hn : a ∉ G.N b := fun h => s.missing (G.flip h)
  have hD : s.graph.D b = G.D b + 1 := by
    unfold D
    rw [s.at_b, card_insert_of_notMem hn]
  have hDa : s.graph.D a = G.D a := by
    unfold D
    rw [s.at_a, card_insert_of_notMem (fun h => s.missing (mem_erase.mp h).2)]
    exact card_erase_add_one (G.flip s.ay)
  have hemp : (∑ x ∈ (G.V.erase y).erase b, s.graph.D x) =
      ∑ x ∈ (G.V.erase y).erase b, G.D x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxb,hx'⟩ := mem_erase.mp hx
    by_cases hxa : x = a
    · exact by rw [hxa]; exact hDa
    · unfold D
      rw [s.elsewhere (mem_erase.mp hx').1 hxa hxb]
  rw [s.graph.mass_all, G.mass_all, s.vertices, ← add_sum_erase _ s.graph.D hy,
    ← add_sum_erase _ G.D hy, ← add_sum_erase _ s.graph.D hby,
    ← add_sum_erase _ G.D hby, hemp, hD]
  have := s.y_degree
  omega

lemma reaches (hr : G.Reaches y) : s.graph.Reaches y := by
  intro S hS he hy
  obtain ⟨x,hx,w,hw,hw'⟩ := hr S hS he hy
  by_cases hab : b ∈ S
  · exact ⟨b,hab,y,by rw [s.at_b]; exact mem_insert_of_mem (G.flip s.by'),hy⟩
  by_cases haa : a ∈ S
  · exact ⟨a,haa,b,by rw [s.at_a]; exact mem_insert_self _ _,hab⟩
  have xy : x ≠ y := by rintro rfl; exact hy hx
  have xa : x ≠ a := by rintro rfl; exact haa hx
  have xb : x ≠ b := by rintro rfl; exact hab hx
  exact ⟨x,hx,w,by rw [s.elsewhere xy xa xb]; exact hw,hw'⟩

lemma improves {h : α → ℝ} (e : G.Below y h) (hba : h b ≤ h a) (hb : 0 ≤ h b) :
    s.graph.Below y h ∧ (∑ w ∈ s.graph.N y, h w) + (s.graph.D y : ℝ)
        < (s.graph.mass s.graph.V : ℝ) := by
  have hbu := e.2 b (G.sub y s.by') (G.adj_ne s.by').symm
  have hbe : s.graph.drift h b < 0 := by
    have hn : a ∉ G.N b := fun h => s.missing (G.flip h)
    unfold drift at *
    rw [s.at_b, sum_insert hn]
    linarith
  have sub : s.graph.Below y h := by
    refine ⟨e.1, ?_⟩
    intro x hx hxy
    have hh := e.2 x hx hxy
    by_cases hxa : x = a
    · subst x
      have hn : b ∉ (G.N a).erase y := fun h => s.missing (mem_erase.mp h).2
      unfold drift at hh ⊢
      rw [s.at_a, sum_insert hn]
      rw [← add_sum_erase _ _ (G.flip s.ay), e.1] at hh
      linarith
    by_cases hxb : x = b
    · subst x
      exact hbe.le
    unfold drift at hh ⊢
    rw [s.elsewhere hxy hxa hxb]
    exact hh
  refine ⟨sub, ?_⟩
  have hy : y ∈ s.graph.V := G.mem_of_adj s.ay
  have hby : b ∈ s.graph.V.erase y := mem_erase.mpr ⟨(G.adj_ne s.by').symm,G.sub y s.by'⟩
  rw [s.graph.target_identity hy e.1, ← add_sum_erase _ _ hby]
  have hn : ∑ z ∈ (s.graph.V.erase y).erase b, s.graph.drift h z ≤ 0 := by
    apply sum_nonpos
    intro z hz
    obtain ⟨hzy,hz'⟩ := mem_erase.mp (mem_erase.mp hz).2
    exact sub.2 z hz' hzy
  linarith

end Swing

omit [DecidableEq α] in
lemma clip_below {h : α → ℝ} (e : G.Below y h) :
    G.Below y (fun x => max (h x) 0) := by
  refine ⟨by simp [e.1], ?_⟩
  intro x hx hxy
  by_cases hp : 0 ≤ h x
  · exact le_trans (G.lower_drift (x := x) (f := h) (g := fun v => max (h v) 0)
      (max_eq_left hp) (fun w _ => le_max_left _ _)) (e.2 x hx hxy)
  · apply sum_nonpos
    intro w _
    change max (h x) 0 - max (h w) 0 - 1 ≤ 0
    rw [max_eq_right (le_of_not_ge hp)]
    linarith [le_max_right (h w) 0]

end WalkExtrema.Graph

/-! The dense endpoint of the induction. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset

/-- Claimed extremal ordered-pair time for core parameters t,r and tail length ℓ. -/
def score (t r ℓ : ℕ) : ℝ :=
  ℓ * ((t:ℝ) * (t-1) + 2*r + ℓ) + 1 + ((t:ℝ)^2-1)/r

variable {α : Type*} [DecidableEq α] {G : Graph α} {y x : α} {t r ℓ : ℕ}

lemma HasSize.total (hs : G.HasSize t r ℓ) :
    (G.mass G.V : ℝ) = (t:ℝ)*(t-1) + 2*r + 2*ℓ := by
  have a : (G.mass G.V : ℝ) + t = (t:ℝ)*t + 2*r + 2*ℓ := by
    exact_mod_cast hs.count
  linarith

lemma HasSize.min_degree (hs : G.HasSize t r 0) (hy : y ∈ G.V) : r ≤ G.D y := by
  have h1 := G.mass_cap (G.V.erase y)
  have h2 := hs.count
  have h3 := card_erase_add_one hy
  have ho := hs.order
  rw [show (G.V.erase y).card = t by omega] at h1
  rw [G.mass_split hy] at h2
  omega

lemma HasSize.common_neighbors (hs : G.HasSize t r 0) (hy : y ∈ G.V)
    (hx : x ∈ G.V) (hxy : x ≠ y) (hn : x ∉ G.N y) :
    r ≤ (G.N x ∩ G.N y).card := by
  have hV : x ∈ G.V.erase y := mem_erase.mpr ⟨hxy,hx⟩
  let S := (G.V.erase y).erase x
  have hs' : (G.N x ∪ G.N y) ⊆ S := by
    intro v hv
    rcases mem_union.mp hv with hvs|hvs
    · exact mem_erase.mpr ⟨(G.adj_ne hvs).symm, mem_erase.mpr
        ⟨fun he => hn (G.flip (he ▸ hvs)), G.sub x hvs⟩⟩
    · exact mem_erase.mpr ⟨fun he => hn (he ▸ hvs),
        mem_erase.mpr ⟨(G.adj_ne hvs).symm, G.sub y hvs⟩⟩
  have bound := card_le_card hs'
  have union := card_union_add_card_inter (G.N x) (G.N y)
  have cy := card_erase_add_one hy
  have cx : S.card + 1 = (G.V.erase y).card := card_erase_add_one hV
  have ho := hs.order
  have cap := G.mass_cap S
  have sub : G.N x ⊆ S := Subset.trans subset_union_left hs'
  have hm := G.mass_insert (show x ∉ S from notMem_erase _ _)
  rw [show insert x S = G.V.erase y from insert_erase hV,
    inter_eq_left.mpr sub] at hm
  have count := hs.count
  rw [G.mass_split hy, hm] at count
  unfold D at count
  have ht : t = S.card + 1 := by omega
  rw [ht] at count
  nlinarith

lemma HasSize.all_adj (hs : G.HasSize t r 0) (hy : y ∈ G.V) (hd : G.D y = r)
    (hx : x ∈ G.V.erase y) :
    (G.V.erase y).erase x ⊆ G.N x := by
  let U := G.V.erase y
  let S := U.erase x
  have hcu : U.card = t := by
    have ho := hs.order
    have h := card_erase_add_one hy
    unfold U
    omega
  have hcs : S.card + 1 = U.card := card_erase_add_one hx
  have cap := G.mass_cap S
  have hm := G.mass_insert (show x ∉ S from notMem_erase _ _)
  rw [show insert x S = U from insert_erase hx] at hm
  have count := hs.count
  rw [G.mass_split hy, hd, show G.V.erase y = U from rfl, hm] at count
  have ht : t = S.card + 1 := by omega
  rw [ht] at count
  have eq := eq_of_subset_of_card_le (show G.N x ∩ S ⊆ S from inter_subset_right)
    (by nlinarith : S.card ≤ (G.N x ∩ S).card)
  exact fun v hv => (mem_inter.mp (show v ∈ G.N x ∩ S from eq.symm ▸ hv)).1

lemma core_bound {h : α → ℝ} (hy : y ∈ G.V) (hx : x ∈ G.V)
    (hs : G.HasSize t r 0) (e : G.Below y h) :
    h x ≤ score t r 0 ∧ (h x = score t r 0 → G.D y = r ∧ x ∉ G.N y) := by
  let U := G.V.erase y
  let F := U \ G.N y
  let δ : ℝ := ((t:ℝ)-1)/r
  have hr : (1:ℝ) ≤ r := by exact_mod_cast hs.pos
  have hp : (0:ℝ) < r := by linarith
  have ht : (r:ℝ)+1 ≤ t := by exact_mod_cast (show r+1 ≤ t from hs.lt)
  have hD := hs.min_degree hy
  have hdu : (r:ℝ) ≤ G.D y := by exact_mod_cast hD
  have hd : 1 ≤ δ := (le_div_iff₀ hp).mpr (by linarith)
  have eqd : (r:ℝ) * δ = (t:ℝ)-1 := by
    unfold δ
    field_simp
  have q : G.N y ⊆ U := fun z hz => mem_erase.mpr ⟨(G.adj_ne hz).symm,G.sub y hz⟩
  have cn : U.card = t := by
    have h0 := card_erase_add_one hy
    have h1 := hs.order
    unfold U
    omega
  have size : (F.card : ℝ) + (G.D y : ℝ) = t := by
    exact_mod_cast (card_sdiff_add_card_eq_card q).trans cn
  have eq : U \ F = G.N y := by
    ext z
    have hz : z ∈ G.N y → z ∈ U := fun h => q h
    simp only [F, mem_sdiff]
    tauto
  have hn : ∀ z ∈ F, G.N z ⊆ U := by
    intro z hz v hv
    refine mem_erase.mpr ⟨?_, G.sub z hv⟩
    rintro rfl
    exact (mem_sdiff.mp hz).2 (G.flip hv)
  have hk : ∀ z ∈ F, (G.N z \ F).Nonempty ∧
      (F.card : ℝ) ≤ ((G.N z \ F).card : ℝ) * (δ-1) + 1 := by
    intro z hz
    obtain ⟨hzU, hzn⟩ := mem_sdiff.mp hz
    have hcom := hs.common_neighbors hy (mem_erase.mp hzU).2 (mem_erase.mp hzU).1 hzn
    have hcard : r ≤ (G.N z \ F).card := hcom.trans (card_le_card (by
      intro w hw
      exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1,fun h' =>
        (mem_sdiff.mp h').2 (mem_inter.mp hw).2⟩))
    have hc : (r:ℝ) ≤ (G.N z \ F).card := by exact_mod_cast hcard
    refine ⟨card_pos.mp (hs.pos.trans hcard), ?_⟩
    linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hd)]
  have has : (U \ F).Nonempty := by rw [eq]; exact card_pos.mp (hs.pos.trans hD)
  have hn' : ∀ z ∈ U \ F, (G.N z \ U).Nonempty := by
    rw [eq]
    intro z hz
    exact ⟨y,mem_sdiff.mpr ⟨G.flip hz,notMem_erase _ _⟩⟩
  have hb : ∀ z ∈ G.V, z ∉ U → h z ≤ 0 := by
    intro z hz hz'
    have hzy : z = y := by
      by_contra ne
      exact hz' (mem_erase.mpr ⟨ne,hz⟩)
    rw [hzy,e.1]
  have htwo := G.terminal_estimate (U := U) (F := F) e (erase_subset _ _)
    (notMem_erase _ _) sdiff_subset hn hk has hn' hb (by linarith : 0 ≤ δ)
  have goal : score t r 0 = (t:ℝ)+((t:ℝ)-r+1)*δ := by
    simp only [score, Nat.cast_zero, zero_mul, zero_add, δ]
    field_simp
    ring
  have hu := htwo.2 x hx
  rw [cn] at hu
  rw [goal]
  have hgap := mul_nonneg (sub_nonneg.mpr hdu) (by linarith : 0 ≤ δ)
  have mul := congrArg (fun a : ℝ => a * δ) size
  refine ⟨by linarith, fun hxe => ⟨?_, ?_⟩⟩
  · by_contra hnD
    have hgt : (r:ℝ) < G.D y := by exact_mod_cast (lt_of_le_of_ne hD (Ne.symm hnD))
    linarith [mul_pos (sub_pos.mpr hgt) (by linarith : 0 < δ)]
  · intro had
    have hlow := htwo.1 x (by rw [eq]; exact had)
    rw [cn] at hlow
    linarith

end WalkExtrema.Graph
