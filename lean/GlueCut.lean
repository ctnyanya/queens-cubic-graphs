import Mathlib
import Core
import Dual
import Stress
import GlueBase

/-!
# Gluing lemmas L2 (bridge), L3 (2-edge cut, cut edges of the same colour), L4 (2-edge cut, different colours)

Only one (or two) edges join the vertex set A of G to its complement. If both sides satisfy (H) (written as the graphs
`restr G A`, `restr G Aᶜ` that keep only the edges inside a side) and the colouring is proper on all of G, then G satisfies (H).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {col : V → V → ℕ}

theorem stress_congr {w : V → V → ℚ} {ℓ ℓ' : V → ℚ × ℚ} (h : IsStress G col w ℓ)
    (he : ∀ x, ℓ x = ℓ' x) : IsStress G col w ℓ' := by
  have : ℓ = ℓ' := funext he
  rw [← this]; exact h

theorem load_swap (u v : V) (k : ℕ) (huv : u ≠ v) (x : V) :
    load v u k x = (-1 : ℚ) • load u v k x := by
  rw [load_eq, load_eq]
  by_cases h1 : x = u
  · subst h1; simp [huv]
  · by_cases h2 : x = v
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- A negated stress reduces the case (v, u) to (u, v). -/
theorem sf_of_oriented (hcs : ∀ x y, col x y = col y x) {P : V → V → Prop}
    (h : ∀ u v k, u ≠ v → k ∈ ({1,2,3,4} : Finset ℕ) → ∀ w, IsStress G col w (load u v k) →
      (P u v) → G.Adj u v ∧ col u v = k)
    (hP : ∀ u v, u ≠ v → P u v ∨ P v u) : SF G col := by
  intro u v k huv hk w hw
  rcases hP u v huv with h1 | h1
  · exact h u v k huv hk w hw h1
  · have hw' : IsStress G col (fun x y => -1 * w x y) (load v u k) :=
      stress_congr (stress_smul (-1) hw) (fun x => (load_swap u v k huv x).symm)
    obtain ⟨h2, h3⟩ := h v u k huv.symm hk _ hw' h1
    exact ⟨h2.symm, (hcs u v).trans h3⟩

/-- L2: bridge. -/
theorem glue_bridge (hp : ProperCol G col) {A : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∉ A)
    (hab : G.Adj a b) (hcut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → x = a ∧ y = b)
    (hA : HH (restr G A) col) (hB : HH (restr G Aᶜ) col) : HH G col := by
  have hcs := hp.symm
  set k := col a b with hk
  have hkC := hp.range a b hab
  -- summing over a side, and restricting
  have hcrossA : ∀ (w : V → V → ℚ) {ℓ}, IsStress G col w ℓ → ∀ x ∈ A,
      ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) = if x = a then w a b • fv k else 0 := by
    intro w ℓ hw x hx
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl]
      exact cross_one hb (fun y hy hne => (hcut x y hx hy (by_contra fun h => hne (hw.2.1 x y h))).2)
    · rw [if_neg hxa]
      exact cross_zero (fun y hy => by
        by_contra hne; exact hxa (hcut x y hx hy (by_contra fun h => hne (hw.2.1 x y h))).1)
  have hcrossB : ∀ (w : V → V → ℚ) {ℓ}, IsStress G col w ℓ → ∀ x ∈ Aᶜ,
      ∑ y ∈ univ.filter (· ∉ Aᶜ), w x y • fv (col x y) = if x = b then -(w a b • fv k) else 0 := by
    intro w ℓ hw x hx
    rw [mem_compl] at hx
    by_cases hxb : x = b
    · subst hxb; rw [if_pos rfl]
      rw [cross_one (z := a) (by simpa using ha) (fun y hy hne => by
        rw [mem_compl, not_not] at hy
        exact (hcut y x hy hx (by_contra fun h => hne (hw.2.1 x y (fun h' => h h'.symm)))).1)]
      rw [hw.1, hcs, neg_smul]
    · rw [if_neg hxb]
      exact cross_zero (fun y hy => by
        rw [mem_compl, not_not] at hy
        by_contra hne
        exact hxb (hcut y x hy hx (by_contra fun h => hne (hw.2.1 x y (fun h' => h h'.symm)))).2)
  have hsum : ∀ (w : V → V → ℚ) {ℓ}, IsStress G col w ℓ → ∑ x ∈ A, ℓ x = w a b • fv k := by
    intro w ℓ hw
    rw [side_sum hcs hw A, sum_congr rfl (hcrossA w hw), sum_ite_eq' A a, if_pos ha]
  have hresA : ∀ (w : V → V → ℚ) {ℓ}, IsStress G col w ℓ → IsStress (restr G A) col
      (fun x y => if x ∈ A ∧ y ∈ A then w x y else 0)
      (fun x => if x ∈ A then ℓ x - (if x = a then w a b • fv k else 0) else 0) := by
    intro w ℓ hw
    refine stress_congr (stress_restr hw A) (fun x => ?_)
    by_cases hx : x ∈ A
    · rw [if_pos hx, if_pos hx, hcrossA w hw x hx]
    · rw [if_neg hx, if_neg hx]
  have hresB : ∀ (w : V → V → ℚ) {ℓ}, IsStress G col w ℓ → IsStress (restr G Aᶜ) col
      (fun x y => if x ∈ Aᶜ ∧ y ∈ Aᶜ then w x y else 0)
      (fun x => if x ∈ Aᶜ then ℓ x + (if x = b then w a b • fv k else 0) else 0) := by
    intro w ℓ hw
    refine stress_congr (stress_restr hw Aᶜ) (fun x => ?_)
    by_cases hx : x ∈ Aᶜ
    · rw [if_pos hx, if_pos hx, hcrossB w hw x hx]
      split_ifs <;> simp
    · rw [if_neg hx, if_neg hx]
  -- the stress on a side is 0 ⇒ the original stress vanishes on that side
  have restr_zero : ∀ (w : V → V → ℚ) (S : Finset V),
      (∀ x y, (if x ∈ S ∧ y ∈ S then w x y else 0) = 0) → ∀ x y, x ∈ S → y ∈ S → w x y = 0 := by
    intro w S h x y hx hy; have := h x y; rwa [if_pos ⟨hx, hy⟩] at this
  refine ⟨?_, ?_⟩
  · -- faithful
    apply sf_of_oriented hcs (P := fun u v => u ∈ A ∨ v ∉ A)
    · intro u v κ huv hκ w hw hP
      have hs := hsum w hw
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · -- both vertices in A
        have : ∑ x ∈ A, load u v κ x = 0 := by
          rw [sum_eq_add_of_mem u v hu hv huv (fun c _ hc => by rw [load_eq, if_neg hc.1, if_neg hc.2])]
          simp [load_eq, huv.symm]
        rw [this] at hs
        have ht := smul_fv_eq_zero hkC hs.symm
        have := hA.1 u v κ huv hκ _ (stress_congr (hresA w hw) (fun x => by
          by_cases hx : x ∈ A
          · simp only [hx, ↓reduceIte, ht, zero_smul, ite_self, sub_zero]
          · simp only [hx, ↓reduceIte, load_eq]
            rw [if_neg (ne_of_mem_of_not_mem hu hx).symm, if_neg (ne_of_mem_of_not_mem hv hx).symm]))
        exact ⟨this.1.1, this.2⟩
      · -- u ∈ A, v ∉ A
        have : ∑ x ∈ A, load u v κ x = fv κ := by
          rw [sum_eq_single u]
          · simp [load_eq]
          · intro x hx hxu; rw [load_eq, if_neg hxu, if_neg (ne_of_mem_of_not_mem hx hv)]
          · intro h; exact absurd hu h
        rw [this] at hs
        obtain ⟨hkκ, ht⟩ := parallel hkC hκ hs.symm
        rw [← hkκ] at hw ⊢
        have hva : v ≠ a := (ne_of_mem_of_not_mem ha hv).symm
        have hub : u ≠ b := ne_of_mem_of_not_mem hu hb
        -- side A: u = a
        have hua : u = a := by
          by_contra hne
          have hst := stress_congr (hresA w hw) (ℓ' := load u a k) (fun x => by
            rw [ht, one_smul]
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              have hxv : x ≠ v := ne_of_mem_of_not_mem hx hv
              by_cases hxu : x = u
              · subst hxu; simp [load_eq, hne, hk]
              · by_cases hxa : x = a
                · subst hxa; simp [load_eq, hxu, hxv]
                · simp [load_eq, hxu, hxa, hxv]
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem hu hx).symm,
                if_neg (ne_of_mem_of_not_mem ha hx).symm])
          obtain ⟨h1, h2⟩ := hA.1 u a k hne hkC _ hst
          exact hp.proper a u b h1.1.symm hab hub (by rw [hcs, h2])
        have hvb : v = b := by
          by_contra hne
          have hst := stress_congr (hresB w hw) (ℓ' := load b v k) (fun x => by
            rw [ht, one_smul]
            by_cases hx : x ∈ Aᶜ
            · rw [if_pos hx]
              have hx' : x ∉ A := mem_compl.mp hx
              have hxu : x ≠ u := (ne_of_mem_of_not_mem hu hx').symm
              by_cases hxv : x = v
              · subst hxv; simp [load_eq, hne, hxu, hk]
              · by_cases hxb : x = b
                · subst hxb; simp [load_eq, hxu, hxv]
                · simp [load_eq, hxu, hxv, hxb]
            · have hx' : x ∈ A := by simpa using hx
              rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem hx' hb),
                if_neg (ne_of_mem_of_not_mem hx' hv)])
          obtain ⟨h1, h2⟩ := hB.1 b v k (Ne.symm hne) hkC _ hst
          exact hp.proper b v a h1.1 hab.symm hva (by rw [h2, hcs])
        subst hua; subst hvb
        exact ⟨hab, rfl⟩
      · rcases hP with h | h
        · exact absurd h hu
        · exact absurd hv h
      · -- both vertices in Aᶜ
        have : ∑ x ∈ A, load u v κ x = 0 := by
          apply sum_eq_zero; intro x hx
          rw [load_eq, if_neg (ne_of_mem_of_not_mem hx hu), if_neg (ne_of_mem_of_not_mem hx hv)]
        rw [this] at hs
        have ht := smul_fv_eq_zero hkC hs.symm
        have := hB.1 u v κ huv hκ _ (stress_congr (hresB w hw) (fun x => by
          by_cases hx : x ∈ Aᶜ
          · simp only [hx, ↓reduceIte, ht, zero_smul, ite_self, add_zero]
          · have hx' : x ∈ A := by simpa using hx
            simp only [hx, ↓reduceIte, load_eq]
            rw [if_neg (ne_of_mem_of_not_mem hx' hu), if_neg (ne_of_mem_of_not_mem hx' hv)]))
        exact ⟨this.1.1, this.2⟩
    · intro u v _
      by_cases hu : u ∈ A
      · exact Or.inl (Or.inl hu)
      · by_cases hv : v ∈ A
        · exact Or.inr (Or.inl hv)
        · exact Or.inl (Or.inr hv)
  · -- no self-stress
    intro w hw
    have hs := hsum w hw
    simp only [Pi.zero_apply, sum_const_zero] at hs
    have ht := smul_fv_eq_zero hkC hs.symm
    have zA := restr_zero w A (hA.2 _ (stress_congr (hresA w hw) (fun x => by simp [ht])))
    have zB := restr_zero w Aᶜ (hB.2 _ (stress_congr (hresB w hw) (fun x => by simp [ht])))
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact zA x y hx hy
    · by_contra hne
      obtain ⟨rfl, rfl⟩ := hcut x y hx hy (by_contra fun h => hne (hw.2.1 x y h))
      exact hne ht
    · by_contra hne
      obtain ⟨rfl, rfl⟩ := hcut y x hy hx (by_contra fun h => hne (hw.2.1 x y (fun h' => h h'.symm)))
      exact hne (by rw [hw.1, ht, neg_zero])
    · exact zB x y (mem_compl.mpr hx) (mem_compl.mpr hy)

section cut2

variable {A : Finset V} {a₁ a₂ b₁ b₂ : V}

/-- Basic facts for a 2-edge cut: summing over A, and restricting to both sides. -/
theorem cut2_facts (hcs : ∀ x y, col x y = col y x) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∉ A)
    (hb₂ : b₂ ∉ A) (h12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂)
    (hcut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂))
    {w : V → V → ℚ} {ℓ : V → ℚ × ℚ} (hw : IsStress G col w ℓ) :
    ∑ x ∈ A, ℓ x = w a₁ b₁ • fv (col a₁ b₁) + w a₂ b₂ • fv (col a₂ b₂) ∧
    IsStress (restr G A) col (fun x y => if x ∈ A ∧ y ∈ A then w x y else 0)
      (fun x => if x ∈ A then ℓ x - (if x = a₁ then w a₁ b₁ • fv (col a₁ b₁) else 0)
        - (if x = a₂ then w a₂ b₂ • fv (col a₂ b₂) else 0) else 0) ∧
    IsStress (restr G Aᶜ) col (fun x y => if x ∈ Aᶜ ∧ y ∈ Aᶜ then w x y else 0)
      (fun x => if x ∈ Aᶜ then ℓ x + (if x = b₁ then w a₁ b₁ • fv (col a₁ b₁) else 0)
        + (if x = b₂ then w a₂ b₂ • fv (col a₂ b₂) else 0) else 0) := by
  have hnz : ∀ x y, w x y ≠ 0 → G.Adj x y := fun x y hne => by
    by_contra h; exact hne (hw.2.1 x y h)
  have crA : ∀ x ∈ A, ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) =
      (if x = a₁ then w a₁ b₁ • fv (col a₁ b₁) else 0) +
        (if x = a₂ then w a₂ b₂ • fv (col a₂ b₂) else 0) := by
    intro x hx
    by_cases hx1 : x = a₁
    · subst hx1
      rw [if_pos rfl, if_neg h12, add_zero]
      exact cross_one hb₁ (fun y hy hne => by
        rcases hcut x y hx hy (hnz x y hne) with h | h
        · exact h.2
        · exact absurd h.1 h12)
    · by_cases hx2 : x = a₂
      · subst hx2
        rw [if_neg hx1, if_pos rfl, zero_add]
        exact cross_one hb₂ (fun y hy hne => by
          rcases hcut x y hx hy (hnz x y hne) with h | h
          · exact absurd h.1 hx1
          · exact h.2)
      · rw [if_neg hx1, if_neg hx2, add_zero]
        exact cross_zero (fun y hy => by
          by_contra hne
          rcases hcut x y hx hy (hnz x y hne) with h | h
          · exact hx1 h.1
          · exact hx2 h.1)
  have crB : ∀ x ∈ Aᶜ, ∑ y ∈ univ.filter (· ∉ Aᶜ), w x y • fv (col x y) =
      -((if x = b₁ then w a₁ b₁ • fv (col a₁ b₁) else 0) +
        (if x = b₂ then w a₂ b₂ • fv (col a₂ b₂) else 0)) := by
    intro x hx
    rw [mem_compl] at hx
    have hnz' : ∀ y, y ∉ Aᶜ → w x y ≠ 0 → (y = a₁ ∧ x = b₁) ∨ (y = a₂ ∧ x = b₂) := by
      intro y hy hne
      rw [mem_compl, not_not] at hy
      exact hcut y x hy hx (hnz x y hne).symm
    by_cases hx1 : x = b₁
    · subst hx1
      rw [if_pos rfl, if_neg hb12, add_zero]
      rw [cross_one (z := a₁) (by simpa using ha₁) (fun y hy hne => by
        rcases hnz' y hy hne with h | h
        · exact h.1
        · exact absurd h.2 hb12)]
      rw [hw.1, hcs, neg_smul]
    · by_cases hx2 : x = b₂
      · subst hx2
        rw [if_neg hx1, if_pos rfl, zero_add]
        rw [cross_one (z := a₂) (by simpa using ha₂) (fun y hy hne => by
          rcases hnz' y hy hne with h | h
          · exact absurd h.2 hx1
          · exact h.1)]
        rw [hw.1, hcs, neg_smul]
      · rw [if_neg hx1, if_neg hx2, add_zero, neg_zero]
        exact cross_zero (fun y hy => by
          by_contra hne
          rcases hnz' y hy hne with h | h
          · exact hx1 h.2
          · exact hx2 h.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [side_sum hcs hw A, sum_congr rfl crA, sum_add_distrib, sum_ite_eq' A a₁, sum_ite_eq' A a₂,
      if_pos ha₁, if_pos ha₂]
  · refine stress_congr (stress_restr hw A) (fun x => ?_)
    by_cases hx : x ∈ A
    · rw [if_pos hx, if_pos hx, crA x hx, sub_add_eq_sub_sub]
    · rw [if_neg hx, if_neg hx]
  · refine stress_congr (stress_restr hw Aᶜ) (fun x => ?_)
    by_cases hx : x ∈ Aᶜ
    · rw [if_pos hx, if_pos hx, crB x hx, sub_neg_eq_add, add_assoc]
    · rw [if_neg hx, if_neg hx]

theorem orient_cut (A : Finset V) (u v : V) (_ : u ≠ v) :
    (u ∈ A ∨ v ∉ A) ∨ (v ∈ A ∨ u ∉ A) := by
  by_cases hu : u ∈ A
  · exact Or.inl (Or.inl hu)
  · exact Or.inr (Or.inr hu)

/-- L4: 2-edge cut, the two cut edges have different colours, side A has the three-point property (P3). -/
theorem glue_cut2_diff (hp : ProperCol G col) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∉ A)
    (hb₂ : b₂ ∉ A) (h12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂) (e₁ : G.Adj a₁ b₁) (e₂ : G.Adj a₂ b₂)
    (hcut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂))
    (hk : col a₁ b₁ ≠ col a₂ b₂) (hA : HH (restr G A) col) (hB : HH (restr G Aᶜ) col)
    (hP : P3 (restr G A) col a₁ a₂ (col a₁ b₁) (col a₂ b₂)) : HH G col := by
  have hcs := hp.symm
  have hk₁C := hp.range _ _ e₁
  have hk₂C := hp.range _ _ e₂
  have hab₁₂ : a₁ ≠ b₂ := ne_of_mem_of_not_mem ha₁ hb₂
  have hab₂₁ : a₂ ≠ b₁ := ne_of_mem_of_not_mem ha₂ hb₁
  have restr_zero : ∀ (w : V → V → ℚ) (S : Finset V),
      (∀ x y, (if x ∈ S ∧ y ∈ S then w x y else 0) = 0) → ∀ x y, x ∈ S → y ∈ S → w x y = 0 := by
    intro w S h x y hx hy; have := h x y; rwa [if_pos ⟨hx, hy⟩] at this
  refine ⟨?_, ?_⟩
  · apply sf_of_oriented hcs (P := fun u v => u ∈ A ∨ v ∉ A) _ (orient_cut A)
    intro u v κ huv hκ w hw hP'
    obtain ⟨hs, hwA, hwB⟩ := cut2_facts hcs ha₁ ha₂ hb₁ hb₂ h12 hb12 hcut hw
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · -- both vertices in A
      have h0 : ∑ x ∈ A, load u v κ x = 0 := by
        rw [sum_eq_add_of_mem u v hu hv huv (fun c _ hc => by rw [load_eq, if_neg hc.1, if_neg hc.2])]
        simp [load_eq, huv.symm]
      rw [h0] at hs
      obtain ⟨ht₁, ht₂⟩ := indep hk₁C hk₂C hk hs.symm
      have := hA.1 u v κ huv hκ _ (stress_congr hwA (fun x => by
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, ht₁, ht₂, zero_smul, ite_self, sub_zero]
        · simp only [hx, ↓reduceIte, load_eq]
          rw [if_neg (ne_of_mem_of_not_mem hu hx).symm, if_neg (ne_of_mem_of_not_mem hv hx).symm]))
      exact ⟨this.1.1, this.2⟩
    · -- u ∈ A, v ∉ A
      have h1 : ∑ x ∈ A, load u v κ x = fv κ := by
        rw [sum_eq_single u]
        · simp [load_eq]
        · intro x hx hxu; rw [load_eq, if_neg hxu, if_neg (ne_of_mem_of_not_mem hx hv)]
        · intro h; exact absurd hu h
      rw [h1] at hs
      have hva₁ : v ≠ a₁ := (ne_of_mem_of_not_mem ha₁ hv).symm
      have hva₂ : v ≠ a₂ := (ne_of_mem_of_not_mem ha₂ hv).symm
      have hub₁ : u ≠ b₁ := ne_of_mem_of_not_mem hu hb₁
      have hub₂ : u ≠ b₂ := ne_of_mem_of_not_mem hu hb₂
      -- side B: if t_i = 1, k_i = κ and the other cut edge has weight 0, then v = b_i
      have bside : ∀ (bi ai bj : V) (ti tj : ℚ) (ki kj : ℕ), bi ∉ A → bj ∉ A → bi ≠ bj → ai ∈ A →
          G.Adj ai bi → col ai bi = ki → ki = κ → ti = 1 → tj = 0 →
          IsStress (restr G Aᶜ) col (fun x y => if x ∈ Aᶜ ∧ y ∈ Aᶜ then w x y else 0)
            (fun x => if x ∈ Aᶜ then load u v κ x + (if x = bi then ti • fv ki else 0)
              + (if x = bj then tj • fv kj else 0) else 0) → v = bi := by
        intro bi ai bj ti tj ki kj hbi hbj hbij hai ei hci hki hti htj hst
        by_contra hne
        have hst' := stress_congr hst (ℓ' := load bi v κ) (fun x => by
          by_cases hx : x ∈ Aᶜ
          · rw [if_pos hx]
            have hxu : x ≠ u := (ne_of_mem_of_not_mem hu (mem_compl.mp hx)).symm
            by_cases hxv : x = v
            · subst hxv
              simp [load_eq, hxu, hne, htj]
            · by_cases hxb : x = bi
              · subst hxb; simp [load_eq, hxu, hxv, hti, hki, hbij]
              · simp [load_eq, hxu, hxv, hxb, htj]
          · have hx' : x ∈ A := by simpa using hx
            rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem hx' hbi),
              if_neg (ne_of_mem_of_not_mem hx' hv)])
        obtain ⟨h2, h3⟩ := hB.1 bi v κ (Ne.symm hne) hκ _ hst'
        exact hp.proper bi v ai h2.1 ei.symm (ne_of_mem_of_not_mem hai hv).symm
          (by rw [h3, hcs, hci, hki])
      by_cases hu1 : u = a₁
      · -- u = a₁
        have hst := stress_congr hwA (ℓ' := fun x => w a₂ b₂ • load a₁ a₂ (col a₂ b₂) x) (fun x => by
          by_cases hx : x ∈ A
          · rw [if_pos hx]
            by_cases hx1 : x = a₁
            · subst hx1
              have hx2 : x ≠ a₂ := h12
              simp only [load_eq, hu1, ↓reduceIte, hx2, sub_zero]
              rw [hs]; abel
            · by_cases hx2 : x = a₂
              · subst hx2
                have : x ≠ u := hu1 ▸ hx1
                simp [load_eq, this, hx1, ne_of_mem_of_not_mem hx hv]
              · have : x ≠ u := hu1 ▸ hx1
                simp [load_eq, this, hx1, hx2, ne_of_mem_of_not_mem hx hv]
          · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm,
              if_neg (ne_of_mem_of_not_mem ha₂ hx).symm, smul_zero])
        rcases hh_scaled hA h12 hk₂C hst with ht₂ | ⟨hadj, hc⟩
        · rw [ht₂, zero_smul, add_zero] at hs
          obtain ⟨hkκ, ht₁⟩ := parallel hk₁C hκ hs.symm
          have := bside b₁ a₁ b₂ _ _ _ _ hb₁ hb₂ hb12 ha₁ e₁ rfl hkκ ht₁ ht₂ hwB
          rw [hu1, this]; exact ⟨e₁, hkκ⟩
        · exact absurd (by rw [hcs, hc]) (hp.proper a₂ a₁ b₂ hadj.1.symm e₂ hab₁₂)
      · by_cases hu2 : u = a₂
        · -- u = a₂
          have hst := stress_congr hwA (ℓ' := fun x => w a₁ b₁ • load a₂ a₁ (col a₁ b₁) x)
            (fun x => by
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              by_cases hx2 : x = a₂
              · subst hx2
                have hx1 : x ≠ a₁ := h12.symm
                simp only [load_eq, hu2, ↓reduceIte, hx1, sub_zero]
                rw [hs]; abel
              · by_cases hx1 : x = a₁
                · subst hx1
                  have : x ≠ u := hu2 ▸ hx2
                  simp [load_eq, this, hx2, ne_of_mem_of_not_mem hx hv]
                · have : x ≠ u := hu2 ▸ hx2
                  simp [load_eq, this, hx1, hx2, ne_of_mem_of_not_mem hx hv]
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem ha₂ hx).symm,
                if_neg (ne_of_mem_of_not_mem ha₁ hx).symm, smul_zero])
          rcases hh_scaled hA h12.symm hk₁C hst with ht₁ | ⟨hadj, hc⟩
          · rw [ht₁, zero_smul, zero_add] at hs
            obtain ⟨hkκ, ht₂⟩ := parallel hk₂C hκ hs.symm
            have := bside b₂ a₂ b₁ _ _ _ _ hb₂ hb₁ hb12.symm ha₂ e₂ rfl hkκ ht₂ ht₁
              (stress_congr hwB (fun x => by rw [add_assoc, add_assoc, add_comm (ite _ _ _)]))
            rw [hu2, this]; exact ⟨e₂, hkκ⟩
          · exact absurd (by rw [hcs, hc]) (hp.proper a₁ a₂ b₁ hadj.1.symm e₁ hab₂₁)
        · -- u is not an interface vertex: contradicts (P3)
          exfalso
          apply hP u hu1 hu2 κ hκ (w a₁ b₁) (w a₂ b₂) hs.symm _
            (stress_congr (stress_smul (-1) hwA) (fun x => by
              by_cases hx : x ∈ A
              · rw [if_pos hx]
                by_cases hxu : x = u
                · subst hxu; simp [load_eq, hu1, hu2]
                · by_cases hx1 : x = a₁
                  · subst hx1; simp [load_eq, hxu, h12, ne_of_mem_of_not_mem hx hv]
                  · by_cases hx2 : x = a₂
                    · subst hx2; simp [load_eq, hxu, hx1, ne_of_mem_of_not_mem hx hv]
                    · simp [load_eq, hxu, hx1, hx2, ne_of_mem_of_not_mem hx hv]
              · rw [if_neg hx, smul_zero, if_neg (ne_of_mem_of_not_mem hu hx).symm,
                  if_neg (ne_of_mem_of_not_mem ha₁ hx).symm, if_neg (ne_of_mem_of_not_mem ha₂ hx).symm]))
    · rcases hP' with h | h
      · exact absurd h hu
      · exact absurd hv h
    · -- both vertices in Aᶜ
      have h0 : ∑ x ∈ A, load u v κ x = 0 := by
        apply sum_eq_zero; intro x hx
        rw [load_eq, if_neg (ne_of_mem_of_not_mem hx hu), if_neg (ne_of_mem_of_not_mem hx hv)]
      rw [h0] at hs
      obtain ⟨ht₁, ht₂⟩ := indep hk₁C hk₂C hk hs.symm
      have := hB.1 u v κ huv hκ _ (stress_congr hwB (fun x => by
        by_cases hx : x ∈ Aᶜ
        · simp only [hx, ↓reduceIte, ht₁, ht₂, zero_smul, ite_self, add_zero]
        · have hx' : x ∈ A := by simpa using hx
          simp only [hx, ↓reduceIte, load_eq]
          rw [if_neg (ne_of_mem_of_not_mem hx' hu), if_neg (ne_of_mem_of_not_mem hx' hv)]))
      exact ⟨this.1.1, this.2⟩
  · -- no self-stress
    intro w hw
    obtain ⟨hs, hwA, hwB⟩ := cut2_facts hcs ha₁ ha₂ hb₁ hb₂ h12 hb12 hcut hw
    simp only [Pi.zero_apply, sum_const_zero] at hs
    obtain ⟨ht₁, ht₂⟩ := indep hk₁C hk₂C hk hs.symm
    have zA := restr_zero w A (hA.2 _ (stress_congr hwA (fun x => by simp [ht₁, ht₂])))
    have zB := restr_zero w Aᶜ (hB.2 _ (stress_congr hwB (fun x => by simp [ht₁, ht₂])))
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact zA x y hx hy
    · by_contra hne
      rcases hcut x y hx hy (by_contra fun h => hne (hw.2.1 x y h)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ht₁
      · exact hne ht₂
    · by_contra hne
      rcases hcut y x hy hx (by_contra fun h => hne (hw.2.1 x y (fun h' => h h'.symm))) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (by rw [hw.1, ht₁, neg_zero])
      · exact hne (by rw [hw.1, ht₂, neg_zero])
    · exact zB x y (mem_compl.mpr hx) (mem_compl.mpr hy)

theorem split_one' {t₁ t₂ : ℚ} (h : t₁ + t₂ = 1) (p : ℚ × ℚ) : t₂ • p + t₁ • p = p := by
  rw [← add_smul, add_comm, h, one_smul]

theorem split_one {t₁ t₂ : ℚ} (h : t₁ + t₂ = 1) (p : ℚ × ℚ) : p - t₁ • p = t₂ • p := by
  have e : p = (t₁ + t₂) • p := by rw [h, one_smul]
  calc p - t₁ • p = (t₁ + t₂) • p - t₁ • p := by rw [← e]
    _ = t₂ • p := by rw [add_smul]; abel

/-- Cancellation on the closure edge: if the loads of a stress of the side S are a multiple of the closure edge ab, the multiple is 0 and the stress is 0. -/
theorem closure_cancel {S : SimpleGraph V} (hcs : ∀ x y, col x y = col y x) {a b : V}
    (hab : a ≠ b) (hnab : ¬ S.Adj a b) (hH : HH (addE S a b hab) col) {w : V → V → ℚ} {c : ℚ}
    (hw : IsStress S col w (fun x => c • load a b (col a b) x)) : c = 0 ∧ ∀ x y, w x y = 0 := by
  have hadj : (addE S a b hab).Adj a b := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h1 := stress_add (stress_mono (fun x y h => Or.inl h) hw)
    (stress_smul (-c) (es_stress hcs hadj))
  have h0 := hH.2 _ (stress_congr h1 (fun x => by simp))
  have hc : c = 0 := by
    have := h0 a b
    rw [hw.2.1 a b hnab] at this
    simp [es] at this; exact this
  refine ⟨hc, fun x y => ?_⟩
  have := h0 x y
  rw [hc] at this; simpa using this

/-- If the closure satisfies (H), a stress of the side lies on the side's own edges. -/
theorem closure_sf {S : SimpleGraph V} (hcs : ∀ x y, col x y = col y x) {a b : V}
    (hab : a ≠ b) (hnab : ¬ S.Adj a b) (hH : HH (addE S a b hab) col) {u v : V} {κ : ℕ}
    (huv : u ≠ v) (hκ : κ ∈ ({1,2,3,4} : Finset ℕ)) {w : V → V → ℚ}
    (hw : IsStress S col w (load u v κ)) : S.Adj u v ∧ col u v = κ := by
  obtain ⟨hadj, hc, hes⟩ := hh_unique hH hcs huv hκ (stress_mono (fun x y h => Or.inl h) hw)
  refine ⟨?_, hc⟩
  rcases hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · have := hes u v; rw [hw.2.1 u v hnab] at this; simp [es] at this
  · have := hes u v; rw [hw.2.1 u v (fun h => hnab h.symm)] at this; simp [es] at this

/-- L3: 2-edge cut, both cut edges of the same colour, both closures satisfy (H), and the closure edges use this colour too. -/
theorem glue_cut2_same (hp : ProperCol G col) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∉ A)
    (hb₂ : b₂ ∉ A) (h12 : a₁ ≠ a₂) (hb12 : b₁ ≠ b₂) (e₁ : G.Adj a₁ b₁) (e₂ : G.Adj a₂ b₂)
    (hcut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂))
    (hk : col a₂ b₂ = col a₁ b₁) (hca : col a₁ a₂ = col a₁ b₁) (hcb : col b₁ b₂ = col a₁ b₁)
    (hA : HH (addE (restr G A) a₁ a₂ h12) col) (hB : HH (addE (restr G Aᶜ) b₁ b₂ hb12) col) :
    HH G col := by
  have hcs := hp.symm
  have hkC := hp.range _ _ e₁
  have hab₁₂ : a₁ ≠ b₂ := ne_of_mem_of_not_mem ha₁ hb₂
  have hab₂₁ : a₂ ≠ b₁ := ne_of_mem_of_not_mem ha₂ hb₁
  have hna : ¬ (restr G A).Adj a₁ a₂ := by
    rintro ⟨h, -, -⟩
    exact hp.proper a₁ a₂ b₁ h e₁ hab₂₁ (by rw [hca])
  have hnb : ¬ (restr G Aᶜ).Adj b₁ b₂ := by
    rintro ⟨h, -, -⟩
    exact hp.proper b₁ b₂ a₁ h e₁.symm (Ne.symm hab₁₂) (by rw [hcb, hcs])
  have restr_zero : ∀ (w : V → V → ℚ) (S : Finset V),
      (∀ x y, (if x ∈ S ∧ y ∈ S then w x y else 0) = 0) → ∀ x y, x ∈ S → y ∈ S → w x y = 0 := by
    intro w S h x y hx hy; have := h x y; rwa [if_pos ⟨hx, hy⟩] at this
  -- the load on side A is a multiple of the closure edge ⇒ the multiple is 0
  have canA := fun {w : V → V → ℚ} {c : ℚ}
    (h : IsStress (restr G A) col w (fun x => c • load a₁ a₂ (col a₁ a₂) x)) =>
    closure_cancel hcs h12 hna hA h
  have canB := fun {w : V → V → ℚ} {c : ℚ}
    (h : IsStress (restr G Aᶜ) col w (fun x => c • load b₁ b₂ (col b₁ b₂) x)) =>
    closure_cancel hcs hb12 hnb hB h
  rw [hca] at canA
  rw [hcb] at canB
  set k := col a₁ b₁ with hkdef
  -- two common forms of the loads ℓA, ℓB
  have formA : ∀ (ℓ : V → ℚ × ℚ) (t₁ t₂ c : ℚ), (∀ x ∈ A, ℓ x = 0) → t₂ = -t₁ → c = -t₁ →
      ∀ x, (if x ∈ A then ℓ x - (if x = a₁ then t₁ • fv k else 0)
        - (if x = a₂ then t₂ • fv k else 0) else 0) = c • load a₁ a₂ k x := by
    intro ℓ t₁ t₂ c hℓ ht hc x
    by_cases hx : x ∈ A
    · rw [if_pos hx, hℓ x hx, hc, ht]
      by_cases hx1 : x = a₁
      · subst hx1; simp [load_eq, h12]
      · by_cases hx2 : x = a₂
        · subst hx2; simp [load_eq, hx1]
        · simp [load_eq, hx1, hx2]
    · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm,
        if_neg (ne_of_mem_of_not_mem ha₂ hx).symm, smul_zero]
  have formB : ∀ (ℓ : V → ℚ × ℚ) (t₁ t₂ c : ℚ), (∀ x, x ∉ A → ℓ x = 0) → t₂ = -t₁ → c = t₁ →
      ∀ x, (if x ∈ Aᶜ then ℓ x + (if x = b₁ then t₁ • fv k else 0)
        + (if x = b₂ then t₂ • fv k else 0) else 0) = c • load b₁ b₂ k x := by
    intro ℓ t₁ t₂ c hℓ ht hc x
    by_cases hx : x ∈ Aᶜ
    · rw [if_pos hx, hℓ x (mem_compl.mp hx), hc, ht]
      by_cases hx1 : x = b₁
      · subst hx1; simp [load_eq, hb12]
      · by_cases hx2 : x = b₂
        · subst hx2; simp [load_eq, hx1]
        · simp [load_eq, hx1, hx2]
    · have hx' : x ∈ A := by simpa using hx
      rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem hx' hb₁),
        if_neg (ne_of_mem_of_not_mem hx' hb₂), smul_zero]
  refine ⟨?_, ?_⟩
  · apply sf_of_oriented hcs (P := fun u v => u ∈ A ∨ v ∉ A) _ (orient_cut A)
    intro u v κ huv hκ w hw hP'
    obtain ⟨hs, hwA, hwB⟩ := cut2_facts hcs ha₁ ha₂ hb₁ hb₂ h12 hb12 hcut hw
    rw [hk] at hs hwA hwB
    rw [← hkdef] at hs hwA hwB
    rw [← add_smul] at hs
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · -- both vertices in A: the closure on side B cancels ⇒ the cut edges vanish
      have h0 : ∑ x ∈ A, load u v κ x = 0 := by
        rw [sum_eq_add_of_mem u v hu hv huv (fun c _ hc => by rw [load_eq, if_neg hc.1, if_neg hc.2])]
        simp [load_eq, huv.symm]
      rw [h0] at hs
      have ht : w a₂ b₂ = -w a₁ b₁ := by
        have := smul_fv_eq_zero hkC hs.symm; linarith
      obtain ⟨ht₁, -⟩ := canB (stress_congr hwB (formB _ _ _ _ (fun x hx => by
        rw [load_eq, if_neg (ne_of_mem_of_not_mem hu hx).symm,
          if_neg (ne_of_mem_of_not_mem hv hx).symm]) ht rfl))
      rw [ht₁, neg_zero] at ht
      have := closure_sf hcs h12 hna hA huv hκ (stress_congr hwA (fun x => by
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceIte, ht₁, ht, zero_smul, ite_self, sub_zero]
        · simp only [hx, ↓reduceIte, load_eq]
          rw [if_neg (ne_of_mem_of_not_mem hu hx).symm, if_neg (ne_of_mem_of_not_mem hv hx).symm]))
      exact ⟨this.1.1, this.2⟩
    · -- u ∈ A, v ∉ A
      have h1 : ∑ x ∈ A, load u v κ x = fv κ := by
        rw [sum_eq_single u]
        · simp [load_eq]
        · intro x hx hxu; rw [load_eq, if_neg hxu, if_neg (ne_of_mem_of_not_mem hx hv)]
        · intro h; exact absurd hu h
      rw [h1] at hs
      obtain ⟨hkκ, hsum⟩ := parallel hkC hκ hs.symm
      have hva₁ : v ≠ a₁ := (ne_of_mem_of_not_mem ha₁ hv).symm
      have hva₂ : v ≠ a₂ := (ne_of_mem_of_not_mem ha₂ hv).symm
      -- side B: one cut edge has weight 1 and the other 0 ⇒ v is the corresponding b
      have bside : ∀ (bi ai bj : V) (ti tj : ℚ), bi ∉ A → bj ∉ A → bi ≠ bj → ai ∈ A →
          G.Adj ai bi → col ai bi = k → ti = 1 → tj = 0 →
          IsStress (restr G Aᶜ) col (fun x y => if x ∈ Aᶜ ∧ y ∈ Aᶜ then w x y else 0)
            (fun x => if x ∈ Aᶜ then load u v κ x + (if x = bi then ti • fv k else 0)
              + (if x = bj then tj • fv k else 0) else 0) → v = bi := by
        intro bi ai bj ti tj hbi hbj hbij hai ei hci hti htj hst
        by_contra hne
        have hst' := stress_congr hst (ℓ' := load bi v κ) (fun x => by
          by_cases hx : x ∈ Aᶜ
          · rw [if_pos hx]
            have hxu : x ≠ u := (ne_of_mem_of_not_mem hu (mem_compl.mp hx)).symm
            by_cases hxv : x = v
            · subst hxv; simp [load_eq, hxu, hne, htj]
            · by_cases hxb : x = bi
              · subst hxb; simp [load_eq, hxu, hxv, hti, hkκ, hbij]
              · simp [load_eq, hxu, hxv, hxb, htj]
          · have hx' : x ∈ A := by simpa using hx
            rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem hx' hbi),
              if_neg (ne_of_mem_of_not_mem hx' hv)])
        obtain ⟨h2, h3⟩ := closure_sf hcs hb12 hnb hB (Ne.symm hne) hκ hst'
        exact hp.proper bi v ai h2.1 ei.symm (ne_of_mem_of_not_mem hai hv).symm
          (by rw [h3, hcs, hci, hkκ])
      subst hkκ
      by_cases hu1 : u = a₁
      · have hst := stress_congr hwA (ℓ' := fun x => w a₂ b₂ • load a₁ a₂ k x) (fun x => by
          by_cases hx : x ∈ A
          · rw [if_pos hx]
            by_cases hx1 : x = a₁
            · have e1 : load u v k x = fv k := by rw [load_eq, if_pos (hx1.trans hu1.symm)]
              have e2 : load a₁ a₂ k x = fv k := by rw [load_eq, if_pos hx1]
              rw [e1, e2, if_pos hx1, if_neg (hx1 ▸ h12), sub_zero]
              exact split_one hsum _
            · by_cases hx2 : x = a₂
              · have h2u : a₂ ≠ u := by rw [hu1]; exact h12.symm
                rw [hx2]; simp [load_eq, h2u, hva₂.symm, h12.symm]
              · have : x ≠ u := hu1 ▸ hx1
                simp [load_eq, this, hx1, hx2, ne_of_mem_of_not_mem hx hv]
          · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm,
              if_neg (ne_of_mem_of_not_mem ha₂ hx).symm, smul_zero])
        obtain ⟨ht₂, -⟩ := canA hst
        have ht₁ : w a₁ b₁ = 1 := by rw [ht₂] at hsum; linarith
        have := bside b₁ a₁ b₂ _ _ hb₁ hb₂ hb12 ha₁ e₁ rfl ht₁ ht₂ hwB
        rw [hu1, this]; exact ⟨e₁, rfl⟩
      · by_cases hu2 : u = a₂
        · have hst := stress_congr hwA (ℓ' := fun x => (-w a₁ b₁) • load a₁ a₂ k x) (fun x => by
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              by_cases hx2 : x = a₂
              · have hx1 : x ≠ a₁ := hx2 ▸ h12.symm
                have e1 : load u v k x = fv k := by rw [load_eq, if_pos (hx2.trans hu2.symm)]
                have e2 : load a₁ a₂ k x = -fv k := by rw [load_eq, if_neg hx1, if_pos hx2]
                rw [e1, e2, if_neg hx1, if_pos hx2, sub_zero, smul_neg, neg_smul, neg_neg]
                rw [add_comm] at hsum
                exact split_one hsum _
              · by_cases hx1 : x = a₁
                · have h1u : a₁ ≠ u := by rw [hu2]; exact h12
                  rw [hx1]; simp [load_eq, h1u, hva₁.symm, h12]
                · have : x ≠ u := hu2 ▸ hx2
                  simp [load_eq, this, hx1, hx2, ne_of_mem_of_not_mem hx hv]
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm,
                if_neg (ne_of_mem_of_not_mem ha₂ hx).symm, smul_zero])
          obtain ⟨ht₁', -⟩ := canA hst
          have ht₁ : w a₁ b₁ = 0 := by linarith
          have ht₂ : w a₂ b₂ = 1 := by rw [ht₁] at hsum; linarith
          have := bside b₂ a₂ b₁ _ _ hb₂ hb₁ hb12.symm ha₂ e₂ (hk) ht₂ ht₁
            (stress_congr hwB (fun x => by rw [add_assoc, add_assoc, add_comm (ite _ _ _)]))
          rw [hu2, this]; exact ⟨e₂, hk⟩
        · -- u is not an interface vertex: adding the closure edge on side A gives a (u, a₁, k) stress
          exfalso
          have hadj : (addE (restr G A) a₁ a₂ h12).Adj a₁ a₂ := Or.inr (Or.inl ⟨rfl, rfl⟩)
          have hst := stress_add (stress_mono (fun x y h => Or.inl h) hwA)
            (stress_smul (-w a₂ b₂) (es_stress hcs hadj))
          rw [hca] at hst
          try rw [← hkdef] at hst
          have hst' := stress_congr hst (ℓ' := load u a₁ k) (fun x => by
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              have hxv : x ≠ v := ne_of_mem_of_not_mem hx hv
              by_cases hxu : x = u
              · have hx1 : x ≠ a₁ := hxu ▸ hu1
                have hx2 : x ≠ a₂ := hxu ▸ hu2
                simp [load_eq, hxu, hu1, hu2]
              · by_cases hx1 : x = a₁
                · have hx2 : x ≠ a₂ := hx1 ▸ h12
                  have e1 : load u v k x = 0 := by rw [load_eq, if_neg hxu, if_neg hxv]
                  have e2 : load a₁ a₂ k x = fv k := by rw [load_eq, if_pos hx1]
                  have e3 : load u a₁ k x = -fv k := by rw [load_eq, if_neg hxu, if_pos hx1]
                  rw [e1, e2, e3, if_pos hx1, if_neg hx2, sub_zero, zero_sub]
                  rw [neg_smul, ← neg_add, ← add_smul, hsum, one_smul]
                · by_cases hx2 : x = a₂
                  · have h2u : a₂ ≠ u := hx2 ▸ hxu
                    rw [hx2]; simp [load_eq, h2u, hva₂.symm, h12.symm]
                  · simp [load_eq, hxu, hx1, hx2, hxv]
            · rw [if_neg hx, zero_add, load_eq, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm,
                if_neg (ne_of_mem_of_not_mem ha₂ hx).symm, smul_zero, load_eq,
                if_neg (ne_of_mem_of_not_mem hu hx).symm, if_neg (ne_of_mem_of_not_mem ha₁ hx).symm])
          obtain ⟨h2, h3⟩ := hA.1 u a₁ k hu1 hkC _ hst'
          rcases h2 with h | ⟨h, -⟩ | ⟨h, -⟩
          · exact hp.proper a₁ u b₁ h.1.symm e₁ (ne_of_mem_of_not_mem hu hb₁) (by rw [hcs, h3])
          · exact hu1 h
          · exact hu2 h
    · rcases hP' with h | h
      · exact absurd h hu
      · exact absurd hv h
    · -- both vertices in Aᶜ: the closure on side A cancels
      have h0 : ∑ x ∈ A, load u v κ x = 0 := by
        apply sum_eq_zero; intro x hx
        rw [load_eq, if_neg (ne_of_mem_of_not_mem hx hu), if_neg (ne_of_mem_of_not_mem hx hv)]
      rw [h0] at hs
      have ht : w a₂ b₂ = -w a₁ b₁ := by
        have := smul_fv_eq_zero hkC hs.symm; linarith
      obtain ⟨ht₁', -⟩ := canA (stress_congr hwA (formA _ _ _ _ (fun x hx => by
        rw [load_eq, if_neg (ne_of_mem_of_not_mem hx hu), if_neg (ne_of_mem_of_not_mem hx hv)])
        ht rfl))
      have ht₁ : w a₁ b₁ = 0 := by linarith
      rw [ht₁, neg_zero] at ht
      have := closure_sf hcs hb12 hnb hB huv hκ (stress_congr hwB (fun x => by
        by_cases hx : x ∈ Aᶜ
        · simp only [hx, ↓reduceIte, ht₁, ht, zero_smul, ite_self, add_zero]
        · have hx' : x ∈ A := by simpa using hx
          simp only [hx, ↓reduceIte, load_eq]
          rw [if_neg (ne_of_mem_of_not_mem hx' hu), if_neg (ne_of_mem_of_not_mem hx' hv)]))
      exact ⟨this.1.1, this.2⟩
  · -- no self-stress
    intro w hw
    obtain ⟨hs, hwA, hwB⟩ := cut2_facts hcs ha₁ ha₂ hb₁ hb₂ h12 hb12 hcut hw
    rw [hk] at hs hwA hwB
    rw [← hkdef] at hs hwA hwB
    rw [← add_smul] at hs
    simp only [Pi.zero_apply, sum_const_zero] at hs
    have ht : w a₂ b₂ = -w a₁ b₁ := by
      have := smul_fv_eq_zero hkC hs.symm; linarith
    obtain ⟨ht₁', zA⟩ := canA (stress_congr hwA (formA _ _ _ _ (fun x _ => rfl) ht rfl))
    have ht₁ : w a₁ b₁ = 0 := by linarith
    rw [ht₁, neg_zero] at ht
    obtain ⟨-, zB⟩ := canB (stress_congr hwB (formB _ _ _ _ (fun x _ => rfl) (by rw [ht, ht₁, neg_zero]) rfl))
    have zA' := restr_zero w A zA
    have zB' := restr_zero w Aᶜ zB
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact zA' x y hx hy
    · by_contra hne
      rcases hcut x y hx hy (by_contra fun h => hne (hw.2.1 x y h)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ht₁
      · exact hne ht
    · by_contra hne
      rcases hcut y x hy hx (by_contra fun h => hne (hw.2.1 x y (fun h' => h h'.symm))) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (by rw [hw.1, ht₁, neg_zero])
      · exact hne (by rw [hw.1, ht, neg_zero])
    · exact zB' x y (mem_compl.mpr hx) (mem_compl.mpr hy)

end cut2

end Queens
