import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueCut

/-!
# Gluing lemma L6 (triangle)

G has a triangle T = {t₁, t₂, t₃} whose outer neighbours x₁, x₂, x₃ are distinct; G' contracts T to t₁ (t₂, t₃ unused in G'),
and t₁xᵢ gets the colour of tᵢxᵢ. If G' satisfies (H) and the colouring of G is proper, then G satisfies (H).

ρ(T) ≠ 1 is not needed here: push the whole stress down to G' (the forces inside T cancel) and use the uniqueness of stresses in G';
any proper colouring of the three triangle edges works.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Antisymmetric weights times a symmetric quantity, summed over s × s, give 0. -/
theorem anti_sum {M : Type*} [AddCommGroup M] [Module ℚ M] (s : Finset V) {w : V → V → ℚ}
    {g : V → V → M} (hw : ∀ x y, w x y = -w y x) (hg : ∀ x y, g x y = g y x) :
    ∑ x ∈ s, ∑ y ∈ s, w x y • g x y = 0 := by
  have h1 : ∑ x ∈ s, ∑ y ∈ s, w x y • g x y = -∑ x ∈ s, ∑ y ∈ s, w x y • g x y := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun y _ => ?_)
    rw [hw y x, hg y x, neg_smul]
  have h2 : (2 : ℚ) • ∑ x ∈ s, ∑ y ∈ s, w x y • g x y = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Push a stress along a map π: forces inside a fibre cancel, loads are summed over fibres. -/
theorem stress_push {G G' : SimpleGraph V} {col col' : V → V → ℕ} {w : V → V → ℚ}
    {ℓ : V → ℚ × ℚ} (hcs : ∀ x y, col x y = col y x) (π : V → V) (hw : IsStress G col w ℓ)
    (hE : ∀ a b, G.Adj a b → π a ≠ π b → G'.Adj (π a) (π b) ∧ col' (π a) (π b) = col a b) :
    IsStress G' col'
      (fun a b => ∑ a' ∈ univ.filter (π · = a), ∑ b' ∈ univ.filter (π · = b), w a' b')
      (fun a => ∑ a' ∈ univ.filter (π · = a), ℓ a') := by
  refine mk_stress (fun a b => ?_) (fun a b hab => ?_) (fun a => ?_)
  · rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl (fun b' _ => by
      rw [← sum_neg_distrib]; exact sum_congr rfl (fun a' _ => hw.1 a' b'))
  · by_cases hab' : a = b
    · rw [← hab']
      have := anti_sum (M := ℚ) (univ.filter (π · = a)) (g := fun _ _ => (1 : ℚ)) hw.1
        (fun _ _ => rfl)
      simpa using this
    · refine sum_eq_zero (fun a' ha' => sum_eq_zero (fun b' hb' => ?_))
      rw [mem_filter] at ha' hb'
      by_contra hne
      have hadj : G.Adj a' b' := by by_contra h; exact hne (hw.2.1 a' b' h)
      have := (hE a' b' hadj (by rw [ha'.2, hb'.2]; exact hab')).1
      rw [ha'.2, hb'.2] at this
      exact hab this
  · have step1 : ∑ b, (∑ a' ∈ univ.filter (π · = a), ∑ b' ∈ univ.filter (π · = b), w a' b') •
        fv (col' a b) = ∑ a' ∈ univ.filter (π · = a), ∑ b', w a' b' • fv (col' a (π b')) := by
      simp_rw [sum_smul]
      rw [sum_comm]
      refine sum_congr rfl (fun a' _ => ?_)
      rw [← sum_fiberwise univ π (fun b' => w a' b' • fv (col' a (π b')))]
      refine sum_congr rfl (fun b _ => sum_congr rfl (fun b' hb' => ?_))
      rw [(mem_filter.mp hb').2]
    have step2 : ∀ a' ∈ univ.filter (π · = a), ∑ b', w a' b' • fv (col' a (π b')) =
        ℓ a' + ∑ b' ∈ univ.filter (π · = a), w a' b' • (fv (col' a a) - fv (col a' b')) := by
      intro a' ha'
      have hpa := (mem_filter.mp ha').2
      rw [← bal_vec hw a', sum_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun b' _ => ?_)
      by_cases hb : π b' = a
      · rw [if_pos hb, hb, smul_sub]; abel
      · rw [if_neg hb, add_zero]
        by_cases hz : w a' b' = 0
        · rw [hz, zero_smul, zero_smul]
        · have hadj : G.Adj a' b' := by by_contra h; exact hz (hw.2.1 a' b' h)
          have := (hE a' b' hadj (by rw [hpa]; exact Ne.symm hb)).2
          rw [hpa] at this
          rw [this]
    show ∑ b, (∑ a' ∈ univ.filter (π · = a), ∑ b' ∈ univ.filter (π · = b), w a' b') •
        fv (col' a b) = ∑ a' ∈ univ.filter (π · = a), ℓ a'
    rw [step1, sum_congr rfl step2, sum_add_distrib,
      anti_sum _ hw.1 (g := fun x y => fv (col' a a) - fv (col x y)) (fun x y => by rw [hcs x y]),
      add_zero]

/-- A vertex with only three neighbours: the balance has only three terms. -/
theorem bal_three {G : SimpleGraph V} {col : V → V → ℕ} {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hw : IsStress G col w ℓ) {t p q x : V} (hpq : p ≠ q) (hpx : p ≠ x) (hqx : q ≠ x)
    (hN : ∀ z, G.Adj t z → z = p ∨ z = q ∨ z = x) :
    w t p • fv (col t p) + w t q • fv (col t q) + w t x • fv (col t x) = ℓ t := by
  have h : ∑ y, w t y • fv (col t y) = ∑ y ∈ {p, q, x}, w t y • fv (col t y) := by
    symm; apply sum_subset (subset_univ _)
    intro z _ hz
    simp only [mem_insert, mem_singleton] at hz
    rw [hw.2.1 t z (fun h => hz (hN z h)), zero_smul]
  rw [← bal_vec hw t, h, sum_insert (by simp [hpq, hpx]), sum_pair hqx, add_assoc]

/-- A triangle abc with outer neighbours xa, xb, xc. -/
structure Tri (G : SimpleGraph V) (a b c xa xb xc : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  ca : G.Adj c a
  ax : G.Adj a xa
  bx : G.Adj b xb
  cx : G.Adj c xc
  Na : ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = xa
  Nb : ∀ z, G.Adj b z → z = c ∨ z = a ∨ z = xb
  Nc : ∀ z, G.Adj c z → z = a ∨ z = b ∨ z = xc
  xa_ne : xa ≠ b ∧ xa ≠ c
  xb_ne : xb ≠ c ∧ xb ≠ a
  xc_ne : xc ≠ a ∧ xc ≠ b

theorem Tri.rot {G : SimpleGraph V} {a b c xa xb xc : V} (h : Tri G a b c xa xb xc) :
    Tri G b c a xb xc xa :=
  ⟨h.bc, h.ca, h.ab, h.bx, h.cx, h.ax, h.Nb, h.Nc, h.Na, h.xb_ne, h.xc_ne, h.xa_ne⟩

theorem Tri.swap {G : SimpleGraph V} {a b c xa xb xc : V} (h : Tri G a b c xa xb xc) :
    Tri G a c b xa xc xb :=
  ⟨h.ca.symm, h.bc.symm, h.ab.symm, h.ax, h.cx, h.bx,
    fun z hz => by have := h.Na z hz; tauto,
    fun z hz => by have := h.Nc z hz; tauto,
    fun z hz => by have := h.Nb z hz; tauto,
    ⟨h.xa_ne.2, h.xa_ne.1⟩, ⟨h.xc_ne.2, h.xc_ne.1⟩, ⟨h.xb_ne.2, h.xb_ne.1⟩⟩

section tri
variable {G : SimpleGraph V} {col : V → V → ℕ} {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
  {a b c xa xb xc : V}

/-- If the triangle vertex c is unloaded and its outer edge is 0, all edges at c are 0. -/
theorem tri_vtx (hp : ProperCol G col) (hw : IsStress G col w ℓ) (h : Tri G a b c xa xb xc)
    (hl : ℓ c = 0) (hx : w c xc = 0) : ∀ z, w c z = 0 := by
  have hab := G.ne_of_adj h.ab
  have e := bal_three hw hab h.xc_ne.1.symm h.xc_ne.2.symm h.Nc
  rw [hx, zero_smul, add_zero, hl] at e
  obtain ⟨h1, h2⟩ := indep (hp.range _ _ h.ca) (hp.range _ _ h.bc.symm)
    (hp.proper c a b h.ca h.bc.symm hab) e
  intro z
  by_cases hz : G.Adj c z
  · rcases h.Nc z hz with h' | h' | h' <;> rw [h']
    exacts [h1, h2, hx]
  · exact hw.2.1 c z hz

/-- Both loaded vertices a, b are on the triangle: the colour is that of the edge ab. -/
theorem tri_pair (hp : ProperCol G col) (hw : IsStress G col w ℓ) (h : Tri G a b c xa xb xc)
    {κ : ℕ} (hκ : κ ∈ ({1,2,3,4} : Finset ℕ)) (hlc : ℓ c = 0) (hla : ℓ a = fv κ)
    (hwc : w c xc = 0) (hwa : w a xa = 0) : col a b = κ := by
  have z := tri_vtx hp hw h hlc hwc
  have e := bal_three hw (G.ne_of_adj h.bc) h.xa_ne.1.symm h.xa_ne.2.symm h.Na
  rw [hwa, zero_smul, add_zero, hw.1 a c, z a, neg_zero, zero_smul, add_zero, hla] at e
  exact (parallel (hp.range _ _ h.ab) hκ e).1

/-- Load at a on the triangle and at the far end of b's outer edge, with outer edge b xb of weight 1 and the outer edge at c of weight 0: impossible. -/
theorem tri_bad (hp : ProperCol G col) (hw : IsStress G col w ℓ) (h : Tri G a b c xa xb xc)
    (hlb : ℓ b = 0) (hlc : ℓ c = 0) (hwb : w b xb = 1) (hwc : w c xc = 0) : False := by
  have z := tri_vtx hp hw h hlc hwc
  have e := bal_three hw (G.ne_of_adj h.ca) h.xb_ne.1.symm h.xb_ne.2.symm h.Nb
  rw [hw.1 b c, z b, neg_zero, zero_smul, zero_add, hwb, hlb] at e
  exact one_ne_zero (indep (hp.range _ _ h.ab.symm) (hp.range _ _ h.bx)
    (hp.proper b a xb h.ab.symm h.bx h.xb_ne.2.symm) e).2

end tri

theorem load_in {s : Finset V} {u v : V} {k : ℕ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) :
    ∑ z ∈ s, load u v k z = 0 := by
  rw [sum_eq_add_of_mem u v hu hv huv (fun c _ hc => by rw [load_eq, if_neg hc.1, if_neg hc.2]),
    load_eq, load_eq, if_pos rfl, if_neg huv.symm, if_pos rfl, add_neg_cancel]

theorem load_one {s : Finset V} {u v : V} {k : ℕ} (hu : u ∈ s) (hv : v ∉ s) :
    ∑ z ∈ s, load u v k z = fv k := by
  rw [sum_eq_single u (fun c hc hcu => by
      rw [load_eq, if_neg hcu, if_neg (ne_of_mem_of_not_mem hc hv)]) (fun h => absurd hu h),
    load_eq, if_pos rfl]

/-- L6: triangle. -/
theorem glue_tri {G G' : SimpleGraph V} {col col' : V → V → ℕ} {t₁ t₂ t₃ x₁ x₂ x₃ : V}
    (hp : ProperCol G col) (hcs' : ∀ a b, col' a b = col' b a)
    (hT : Tri G t₁ t₂ t₃ x₁ x₂ x₃) (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hG'1 : ∀ a b, a ∉ ({t₁, t₂, t₃} : Finset V) → b ∉ ({t₁, t₂, t₃} : Finset V) →
      (G'.Adj a b ↔ G.Adj a b))
    (hG'2 : G'.Adj t₁ x₁ ∧ G'.Adj t₁ x₂ ∧ G'.Adj t₁ x₃)
    (hG'3 : ∀ z, G'.Adj t₁ z → z = x₁ ∨ z = x₂ ∨ z = x₃)
    (hc'1 : ∀ a b, a ∉ ({t₁, t₂, t₃} : Finset V) → b ∉ ({t₁, t₂, t₃} : Finset V) →
      G.Adj a b → col' a b = col a b)
    (hc'2 : col' t₁ x₁ = col t₁ x₁ ∧ col' t₁ x₂ = col t₂ x₂ ∧ col' t₁ x₃ = col t₃ x₃)
    (hH : HH G' col') : HH G col := by
  obtain ⟨T, hTd⟩ : ∃ T : Finset V, T = {t₁, t₂, t₃} := ⟨_, rfl⟩
  rw [← hTd] at hG'1 hc'1
  have n12 := G.ne_of_adj hT.ab
  have n23 := G.ne_of_adj hT.bc
  have n31 := G.ne_of_adj hT.ca
  have d11 := (G.ne_of_adj hT.ax).symm
  have d22 := (G.ne_of_adj hT.bx).symm
  have d33 := (G.ne_of_adj hT.cx).symm
  have hD : t₁ ≠ t₂ ∧ t₂ ≠ t₁ ∧ t₂ ≠ t₃ ∧ t₃ ≠ t₂ ∧ t₃ ≠ t₁ ∧ t₁ ≠ t₃ ∧
      x₁ ≠ t₁ ∧ t₁ ≠ x₁ ∧ x₂ ≠ t₂ ∧ t₂ ≠ x₂ ∧ x₃ ≠ t₃ ∧ t₃ ≠ x₃ ∧
      x₁ ≠ t₂ ∧ t₂ ≠ x₁ ∧ x₁ ≠ t₃ ∧ t₃ ≠ x₁ ∧ x₂ ≠ t₃ ∧ t₃ ≠ x₂ ∧ x₂ ≠ t₁ ∧ t₁ ≠ x₂ ∧
      x₃ ≠ t₁ ∧ t₁ ≠ x₃ ∧ x₃ ≠ t₂ ∧ t₂ ≠ x₃ ∧
      x₁ ≠ x₂ ∧ x₂ ≠ x₁ ∧ x₁ ≠ x₃ ∧ x₃ ≠ x₁ ∧ x₂ ≠ x₃ ∧ x₃ ≠ x₂ :=
    ⟨n12, n12.symm, n23, n23.symm, n31, n31.symm, d11, d11.symm, d22, d22.symm, d33, d33.symm,
      hT.xa_ne.1, hT.xa_ne.1.symm, hT.xa_ne.2, hT.xa_ne.2.symm,
      hT.xb_ne.1, hT.xb_ne.1.symm, hT.xb_ne.2, hT.xb_ne.2.symm,
      hT.xc_ne.1, hT.xc_ne.1.symm, hT.xc_ne.2, hT.xc_ne.2.symm,
      hx12, hx12.symm, hx13, hx13.symm, hx23, hx23.symm⟩
  have memT : ∀ z, z ∈ T ↔ z = t₁ ∨ z = t₂ ∨ z = t₃ := by intro z; simp [hTd]
  have m1 : t₁ ∈ T := by simp [hTd]
  have m2 : t₂ ∈ T := by simp [hTd]
  have m3 : t₃ ∈ T := by simp [hTd]
  have nx1 : x₁ ∉ T := by rw [memT]; simp [hD]
  have nx2 : x₂ ∉ T := by rw [memT]; simp [hD]
  have nx3 : x₃ ∉ T := by rw [memT]; simp [hD]
  have na21 : ¬ G.Adj t₂ x₁ := fun h => by have := hT.Nb x₁ h; simp [hD] at this
  have na31 : ¬ G.Adj t₃ x₁ := fun h => by have := hT.Nc x₁ h; simp [hD] at this
  have na12 : ¬ G.Adj t₁ x₂ := fun h => by have := hT.Na x₂ h; simp [hD] at this
  have na32 : ¬ G.Adj t₃ x₂ := fun h => by have := hT.Nc x₂ h; simp [hD] at this
  have na13 : ¬ G.Adj t₁ x₃ := fun h => by have := hT.Na x₃ h; simp [hD] at this
  have na23 : ¬ G.Adj t₂ x₃ := fun h => by have := hT.Nb x₃ h; simp [hD] at this
  have hout : ∀ a b, a ∈ T → b ∉ T → G.Adj a b →
      (a = t₁ ∧ b = x₁) ∨ (a = t₂ ∧ b = x₂) ∨ (a = t₃ ∧ b = x₃) := by
    intro a b ha hb h
    rw [memT] at hb
    rcases (memT a).mp ha with h' | h' | h' <;> rw [h'] at h
    · rcases hT.Na b h with h'' | h'' | h''
      · exact absurd (Or.inr (Or.inl h'')) hb
      · exact absurd (Or.inr (Or.inr h'')) hb
      · exact Or.inl ⟨h', h''⟩
    · rcases hT.Nb b h with h'' | h'' | h''
      · exact absurd (Or.inr (Or.inr h'')) hb
      · exact absurd (Or.inl h'') hb
      · exact Or.inr (Or.inl ⟨h', h''⟩)
    · rcases hT.Nc b h with h'' | h'' | h''
      · exact absurd (Or.inl h'') hb
      · exact absurd (Or.inr (Or.inl h'')) hb
      · exact Or.inr (Or.inr ⟨h', h''⟩)
  -- the map contracting T to t₁
  obtain ⟨π, hπ⟩ : ∃ π : V → V, ∀ z, π z = if z ∈ T then t₁ else z := ⟨_, fun _ => rfl⟩
  have πT : ∀ z ∈ T, π z = t₁ := fun z hz => by rw [hπ, if_pos hz]
  have πN : ∀ z ∉ T, π z = z := fun z hz => by rw [hπ, if_neg hz]
  have F1 : univ.filter (π · = t₁) = T := by
    ext z; simp only [mem_filter, mem_univ, true_and]
    by_cases h : z ∈ T
    · simp [πT z h, h]
    · rw [πN z h]; exact ⟨fun e => by rw [e]; exact m1, fun e => absurd e h⟩
  have F2 : ∀ a ∉ T, univ.filter (π · = a) = {a} := by
    intro a ha; ext z; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases h : z ∈ T
    · rw [πT z h]
      exact ⟨fun e => absurd (by rw [← e]; exact m1) ha, fun e => absurd (by rw [← e]; exact h) ha⟩
    · rw [πN z h]
  have F3 : ∀ a ∈ T, a ≠ t₁ → univ.filter (π · = a) = ∅ := by
    intro a ha h1; ext z; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    by_cases h : z ∈ T
    · rw [πT z h]; exact fun e => h1 e.symm
    · rw [πN z h]; exact fun e => h (by rw [e]; exact ha)
  have hE : ∀ a b, G.Adj a b → π a ≠ π b → G'.Adj (π a) (π b) ∧ col' (π a) (π b) = col a b := by
    intro a b h hne
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · exact absurd ((πT a ha).trans (πT b hb).symm) hne
    · rw [πT a ha, πN b hb]
      rcases hout a b ha hb h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hG'2.1, hc'2.1⟩
      · exact ⟨hG'2.2.1, hc'2.2.1⟩
      · exact ⟨hG'2.2.2, hc'2.2.2⟩
    · rw [πN a ha, πT b hb]
      rcases hout b a hb ha h.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨hG'2.1.symm, by rw [hcs', hc'2.1, hp.symm]⟩
      · exact ⟨hG'2.2.1.symm, by rw [hcs', hc'2.2.1, hp.symm]⟩
      · exact ⟨hG'2.2.2.symm, by rw [hcs', hc'2.2.2, hp.symm]⟩
    · rw [πN a ha, πN b hb]
      exact ⟨(hG'1 a b ha hb).mpr h, hc'1 a b ha hb h⟩
  have sumT : ∀ f : V → ℚ, ∑ z ∈ T, f z = f t₁ + f t₂ + f t₃ := by
    intro f; rw [hTd, sum_insert (by simp [hD]), sum_pair n23, add_assoc]
  -- the pushed stress
  have push : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ →
      ∃ w' : V → V → ℚ, IsStress G' col' w' (fun a => if a = t₁ then ∑ z ∈ T, ℓ z
          else if a ∈ T then 0 else ℓ a) ∧
        (∀ a b, a ∉ T → b ∉ T → w' a b = w a b) ∧
        w' t₁ x₁ = w t₁ x₁ ∧ w' t₁ x₂ = w t₂ x₂ ∧ w' t₁ x₃ = w t₃ x₃ := by
    intro w ℓ hw
    have hz : ∀ i j : V, ¬ G.Adj i j → w i j = 0 := fun i j h => hw.2.1 i j h
    refine ⟨_, stress_congr (stress_push hp.symm π hw hE) (fun a => ?_), fun a b ha hb => ?_,
      ?_, ?_, ?_⟩
    · by_cases h1 : a = t₁
      · rw [if_pos h1, h1, F1]
      · by_cases ha : a ∈ T
        · rw [if_neg h1, if_pos ha, F3 a ha h1, sum_empty]
        · rw [if_neg h1, if_neg ha, F2 a ha, sum_singleton]
    · beta_reduce
      rw [F2 a ha, F2 b hb, sum_singleton, sum_singleton]
    · beta_reduce
      rw [F1, F2 x₁ nx1]; simp only [sum_singleton]
      rw [sumT, hz t₂ x₁ na21, hz t₃ x₁ na31, add_zero, add_zero]
    · beta_reduce
      rw [F1, F2 x₂ nx2]; simp only [sum_singleton]
      rw [sumT, hz t₁ x₂ na12, hz t₃ x₂ na32, add_zero, zero_add]
    · beta_reduce
      rw [F1, F2 x₃ nx3]; simp only [sum_singleton]
      rw [sumT, hz t₁ x₃ na13, hz t₂ x₃ na23, zero_add, zero_add]
  have P123 := hT
  have P231 := hT.rot
  have P312 := hT.rot.rot
  have P132 := hT.swap
  have P213 := hT.rot.swap
  have P321 := hT.rot.rot.swap
  refine ⟨?_, ?_⟩
  · -- faithful
    apply sf_of_oriented hp.symm (P := fun u v => v ∉ T ∨ u ∈ T) _ (fun u v _ => by
      by_cases hu : u ∈ T <;> simp [hu])
    intro u v κ huv hκ w hw hP
    obtain ⟨w', hs, hW1, hw1, hw2, hw3⟩ := push w _ hw
    by_cases hu : u ∈ T
    · by_cases hv : v ∈ T
      · -- both loaded vertices on the triangle: the pushed stress is a self-stress
        have h0 := hH.2 w' (stress_congr hs (fun a => by
          by_cases h1 : a = t₁
          · rw [if_pos h1, load_in hu hv huv]; rfl
          · by_cases ha : a ∈ T
            · rw [if_neg h1, if_pos ha]; rfl
            · rw [if_neg h1, if_neg ha, load_eq, if_neg (ne_of_mem_of_not_mem hu ha).symm,
                if_neg (ne_of_mem_of_not_mem hv ha).symm]; rfl))
        have o1 : w t₁ x₁ = 0 := by rw [← hw1]; exact h0 _ _
        have o2 : w t₂ x₂ = 0 := by rw [← hw2]; exact h0 _ _
        have o3 : w t₃ x₃ = 0 := by rw [← hw3]; exact h0 _ _
        rcases (memT u).mp hu with hu' | hu' | hu' <;>
          rcases (memT v).mp hv with hv' | hv' | hv' <;> subst u v
        all_goals first
          | exact absurd rfl huv
          | exact ⟨P123.ab, tri_pair hp hw P123 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
          | exact ⟨P231.ab, tri_pair hp hw P231 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
          | exact ⟨P312.ab, tri_pair hp hw P312 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
          | exact ⟨P132.ab, tri_pair hp hw P132 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
          | exact ⟨P213.ab, tri_pair hp hw P213 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
          | exact ⟨P321.ab, tri_pair hp hw P321 hκ (by simp [load_eq, hD]) (by simp [load_eq])
              (by assumption) (by assumption)⟩
      · -- u on the triangle, v not: the pushed stress is a (t₁, v, κ) stress
        have hs' := stress_congr hs (ℓ' := load t₁ v κ) (fun a => by
          by_cases h1 : a = t₁
          · rw [if_pos h1, load_one hu hv, h1, load_eq, if_pos rfl]
          · by_cases ha : a ∈ T
            · rw [if_neg h1, if_pos ha, load_eq, if_neg h1, if_neg (ne_of_mem_of_not_mem ha hv)]
            · rw [if_neg h1, if_neg ha, load_eq, load_eq, if_neg h1,
                if_neg (ne_of_mem_of_not_mem hu ha).symm])
        obtain ⟨hadj, hc, hes⟩ := hh_unique hH hcs' (ne_of_mem_of_not_mem m1 hv) hκ hs'
        have E1 : w t₁ x₁ = es t₁ v t₁ x₁ := by rw [← hw1, hes]
        have E2 : w t₂ x₂ = es t₁ v t₁ x₂ := by rw [← hw2, hes]
        have E3 : w t₃ x₃ = es t₁ v t₁ x₃ := by rw [← hw3, hes]
        rcases hG'3 v hadj with hv' | hv' | hv' <;> subst v <;>
          simp only [es, hD, and_self, and_true, true_and, and_false, false_and, if_true,
            if_false, ↓reduceIte] at E1 E2 E3 <;>
          rcases (memT u).mp hu with hu' | hu' | hu' <;> subst u
        · exact ⟨hT.ax, hc'2.1.symm.trans hc⟩
        · exact (tri_bad hp hw P213 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E1 E3).elim
        · exact (tri_bad hp hw P312 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E1 E2).elim
        · exact (tri_bad hp hw P123 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E2 E3).elim
        · exact ⟨hT.bx, hc'2.2.1.symm.trans hc⟩
        · exact (tri_bad hp hw P321 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E2 E1).elim
        · exact (tri_bad hp hw P132 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E3 E2).elim
        · exact (tri_bad hp hw P231 (by simp [load_eq, hD]) (by simp [load_eq, hD]) E3 E1).elim
        · exact ⟨hT.cx, hc'2.2.2.symm.trans hc⟩
    · -- neither vertex on the triangle
      have hv : v ∉ T := by
        rcases hP with h | h
        · exact h
        · exact absurd h hu
      obtain ⟨hadj, hc⟩ := hH.1 u v κ huv hκ w' (stress_congr hs (fun a => by
        have lz : ∀ z ∈ T, load u v κ z = 0 := fun z hz => by
          rw [load_eq, if_neg (ne_of_mem_of_not_mem hz hu), if_neg (ne_of_mem_of_not_mem hz hv)]
        by_cases h1 : a = t₁
        · rw [if_pos h1, sum_eq_zero lz, h1, lz t₁ m1]
        · by_cases ha : a ∈ T
          · rw [if_neg h1, if_pos ha, lz a ha]
          · rw [if_neg h1, if_neg ha]))
      have hG := (hG'1 u v hu hv).mp hadj
      exact ⟨hG, (hc'1 u v hu hv hG).symm.trans hc⟩
  · -- no self-stress
    intro w hw
    obtain ⟨w', hs, hW1, hw1, hw2, hw3⟩ := push w 0 hw
    have h0 := hH.2 w' (stress_congr hs (fun a => by
      by_cases h1 : a = t₁
      · rw [if_pos h1]; simp
      · by_cases ha : a ∈ T
        · rw [if_neg h1, if_pos ha]; rfl
        · rw [if_neg h1, if_neg ha]))
    have o1 : w t₁ x₁ = 0 := by rw [← hw1]; exact h0 _ _
    have o2 : w t₂ x₂ = 0 := by rw [← hw2]; exact h0 _ _
    have o3 : w t₃ x₃ = 0 := by rw [← hw3]; exact h0 _ _
    have z1 := tri_vtx hp hw P231 rfl o1
    have z2 := tri_vtx hp hw P312 rfl o2
    have z3 := tri_vtx hp hw P123 rfl o3
    intro a b
    by_cases ha : a ∈ T
    · rcases (memT a).mp ha with h | h | h <;> rw [h]
      exacts [z1 b, z2 b, z3 b]
    · by_cases hb : b ∈ T
      · rw [hw.1]
        rcases (memT b).mp hb with h | h | h <;> rw [h]
        · rw [z1 a, neg_zero]
        · rw [z2 a, neg_zero]
        · rw [z3 a, neg_zero]
      · rw [← hW1 a b ha hb]; exact h0 a b

end Queens
