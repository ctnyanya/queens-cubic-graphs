import Mathlib
import ColorB
import GlueBase
import GlueTri
import IndBase
import IndGraph
import IndSide

/-!
# Induction step 1: a triangle with distinct outer neighbours

Contract the triangle T = {t₁, t₂, t₃} to t₁ (`ctr`): the result is cubic, connected and has two fewer vertices; by induction it has (H).
Colour the triangle edges c₃, c₁, c₂ (cᵢ is the colour of t₁xᵢ in the contracted graph); by L6, G has (H) (`case_tri`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Contract the triangle to t₁. -/
def ctr (G : SimpleGraph V) (t₁ t₂ t₃ x₁ x₂ x₃ : V) : SimpleGraph V where
  Adj a b := (G.Adj a b ∧ a ≠ t₁ ∧ a ≠ t₂ ∧ a ≠ t₃ ∧ b ≠ t₁ ∧ b ≠ t₂ ∧ b ≠ t₃) ∨
    (a = t₁ ∧ b ≠ t₁ ∧ (b = x₁ ∨ b = x₂ ∨ b = x₃)) ∨ (b = t₁ ∧ a ≠ t₁ ∧ (a = x₁ ∨ a = x₂ ∨ a = x₃))
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h1, -⟩ | h | h
    · exact SimpleGraph.irrefl G h1
    · exact h.2.1 h.1
    · exact h.2.1 h.1⟩

theorem mem_spt_deg {G : SimpleGraph V} {x : V} : x ∈ spt G ↔ deg G x ≠ 0 := by
  rw [mem_spt, deg, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

section tri
variable {G : SimpleGraph V} {t₁ t₂ t₃ x₁ x₂ x₃ : V}

theorem case_tri {n : ℕ}
    (IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col)
    (hc : CubS G) (hcon : ConS G) (hn : (spt G).card = n) (h19 : 19 ≤ n)
    (hT : Tri G t₁ t₂ t₃ x₁ x₂ x₃) (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃) :
    ∃ col, ProperCol G col ∧ HH G col := by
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
  have a12 : x₁ ≠ t₂ := hT.xa_ne.1
  have a13 : x₁ ≠ t₃ := hT.xa_ne.2
  have b23 : x₂ ≠ t₃ := hT.xb_ne.1
  have b21 : x₂ ≠ t₁ := hT.xb_ne.2
  have c31 : x₃ ≠ t₁ := hT.xc_ne.1
  have c32 : x₃ ≠ t₂ := hT.xc_ne.2
  set G' := ctr G t₁ t₂ t₃ x₁ x₂ x₃ with hG'
  have adj' : ∀ a b, G'.Adj a b ↔ (G.Adj a b ∧ a ≠ t₁ ∧ a ≠ t₂ ∧ a ≠ t₃ ∧ b ≠ t₁ ∧ b ≠ t₂ ∧ b ≠ t₃) ∨
      (a = t₁ ∧ b ≠ t₁ ∧ (b = x₁ ∨ b = x₂ ∨ b = x₃)) ∨ (b = t₁ ∧ a ≠ t₁ ∧ (a = x₁ ∨ a = x₂ ∨ a = x₃)) :=
    fun _ _ => Iff.rfl
  -- a vertex outside the triangle: its only possible neighbour in T is the corresponding tᵢ
  have outT : ∀ a z, G.Adj a z → (z = t₁ ∨ z = t₂ ∨ z = t₃) → a ≠ t₁ → a ≠ t₂ → a ≠ t₃ →
      (z = t₁ ∧ a = x₁) ∨ (z = t₂ ∧ a = x₂) ∨ (z = t₃ ∧ a = x₃) := by
    intro a z haz hz h1 h2 h3
    rcases hz with rfl | rfl | rfl
    · rcases hT.Na a haz.symm with e | e | e
      · exact absurd e h2
      · exact absurd e h3
      · exact Or.inl ⟨rfl, e⟩
    · rcases hT.Nb a haz.symm with e | e | e
      · exact absurd e h3
      · exact absurd e h1
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
    · rcases hT.Nc a haz.symm with e | e | e
      · exact absurd e h1
      · exact absurd e h2
      · exact Or.inr (Or.inr ⟨rfl, e⟩)
  -- degrees
  have degx : ∀ x t, G.Adj x t → (x = x₁ ∨ x = x₂ ∨ x = x₃) → x ≠ t₁ → x ≠ t₂ → x ≠ t₃ →
      (∀ z, G.Adj x z → (z = t₁ ∨ z = t₂ ∨ z = t₃) → z = t) → (t = t₁ ∨ t = t₂ ∨ t = t₃) →
      deg G' x = deg G x := by
    intro x t hxt hxX hx1 hx2 hx3 hzt ht
    have ht1 : t₁ ∉ (univ.filter (G.Adj x)).erase t := by
      intro hm
      rw [mem_erase, mem_nbr] at hm
      exact hm.1 (hzt t₁ hm.2 (Or.inl rfl))
    rw [deg_eq_of (s := insert t₁ ((univ.filter (G.Adj x)).erase t)) (fun z => ?_),
      card_insert_of_notMem ht1, card_erase_of_mem (mem_nbr.mpr hxt)]
    · have : 0 < deg G x := card_pos.mpr ⟨t, mem_nbr.mpr hxt⟩
      unfold deg at this ⊢; omega
    · rw [adj', mem_insert, mem_erase, mem_nbr]
      constructor
      · rintro (⟨h1, -, -, -, h5, h6, h7⟩ | ⟨e, -⟩ | ⟨e, -, -⟩)
        · right; refine ⟨fun e => ?_, h1⟩
          rcases ht with rfl | rfl | rfl
          · exact h5 e
          · exact h6 e
          · exact h7 e
        · exact absurd e hx1
        · exact Or.inl e
      · rintro (e | ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨e, hx1, hxX⟩)
        · left
          exact ⟨h2, hx1, hx2, hx3, fun e => h1 (hzt z h2 (Or.inl e)),
            fun e => h1 (hzt z h2 (Or.inr (Or.inl e))), fun e => h1 (hzt z h2 (Or.inr (Or.inr e)))⟩
  have dego : ∀ a, a ≠ t₁ → a ≠ t₂ → a ≠ t₃ → a ≠ x₁ → a ≠ x₂ → a ≠ x₃ → deg G' a = deg G a := by
    intro a h1 h2 h3 h4 h5 h6
    unfold deg; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, adj']
    constructor
    · rintro (⟨h, -⟩ | ⟨e, -⟩ | ⟨-, -, e | e | e⟩)
      · exact h
      · exact absurd e h1
      · exact absurd e h4
      · exact absurd e h5
      · exact absurd e h6
    · intro h
      have hz : ¬ (z = t₁ ∨ z = t₂ ∨ z = t₃) := fun hz => by
        rcases outT a z h hz h1 h2 h3 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
        · exact h4 e
        · exact h5 e
        · exact h6 e
      push Not at hz
      exact Or.inl ⟨h, h1, h2, h3, hz.1, hz.2.1, hz.2.2⟩
  have zt1 : ∀ z, G.Adj x₁ z → (z = t₁ ∨ z = t₂ ∨ z = t₃) → z = t₁ := fun z hz hT' => by
    rcases outT x₁ z hz hT' d11 a12 a13 with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · exact e
    · exact absurd e hx12
    · exact absurd e hx13
  have zt2 : ∀ z, G.Adj x₂ z → (z = t₁ ∨ z = t₂ ∨ z = t₃) → z = t₂ := fun z hz hT' => by
    rcases outT x₂ z hz hT' b21 d22 b23 with ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩
    · exact absurd e hx12.symm
    · exact e
    · exact absurd e hx23
  have zt3 : ∀ z, G.Adj x₃ z → (z = t₁ ∨ z = t₂ ∨ z = t₃) → z = t₃ := fun z hz hT' => by
    rcases outT x₃ z hz hT' c31 c32 d33 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e hx13.symm
    · exact absurd e hx23.symm
    · exact e
  have dnT : ∀ a, a ≠ t₁ → a ≠ t₂ → a ≠ t₃ → deg G' a = deg G a := by
    intro a h1 h2 h3
    by_cases e1 : a = x₁
    · subst e1; exact degx _ t₁ hT.ax.symm (Or.inl rfl) h1 h2 h3 zt1 (Or.inl rfl)
    by_cases e2 : a = x₂
    · subst e2; exact degx _ t₂ hT.bx.symm (Or.inr (Or.inl rfl)) h1 h2 h3 zt2 (Or.inr (Or.inl rfl))
    by_cases e3 : a = x₃
    · subst e3; exact degx _ t₃ hT.cx.symm (Or.inr (Or.inr rfl)) h1 h2 h3 zt3 (Or.inr (Or.inr rfl))
    exact dego a h1 h2 h3 e1 e2 e3
  have dt1 : deg G' t₁ = 3 := by
    rw [deg_eq_of (s := {x₁, x₂, x₃}) (fun z => ?_)]
    · rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23]
    · rw [adj', mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro (⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩)
        · exact absurd rfl h
        · exact h
        · exact absurd rfl h
      · intro h
        refine Or.inr (Or.inl ⟨rfl, ?_, h⟩)
        rcases h with rfl | rfl | rfl
        · exact d11
        · exact b21
        · exact c31
  have dtz : ∀ t, (t = t₂ ∨ t = t₃) → deg G' t = 0 := by
    intro t ht
    rw [deg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_nbr, adj'] at hz
    rcases hz with ⟨-, -, h2, h3, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
    · rcases ht with rfl | rfl
      · exact h2 rfl
      · exact h3 rfl
    · rcases ht with rfl | rfl
      · exact n12 e.symm
      · exact n31 e
    · rcases ht with rfl | rfl <;> rcases e with e | e | e
      · exact a12 e.symm
      · exact d22 e.symm
      · exact c32 e.symm
      · exact a13 e.symm
      · exact b23 e.symm
      · exact d33 e.symm
  have hcG' : CubS G' := by
    intro a
    by_cases h1 : a = t₁
    · subst h1; exact Or.inr dt1
    by_cases h2 : a = t₂
    · subst h2; exact Or.inl (dtz _ (Or.inl rfl))
    by_cases h3 : a = t₃
    · subst h3; exact Or.inl (dtz _ (Or.inr rfl))
    rw [dnT a h1 h2 h3]; exact hc a
  have ht1s : t₁ ∈ spt G := spt_of_adj hT.ab
  have ht2s : t₂ ∈ spt G := spt_of_adj hT.bc
  have ht3s : t₃ ∈ spt G := spt_of_adj hT.ca
  -- support
  have hspt : spt G' = ((spt G).erase t₂).erase t₃ := by
    ext a
    rw [mem_erase, mem_erase, mem_spt_deg, mem_spt_deg]
    by_cases h1 : a = t₁
    · subst h1
      rw [dt1, show deg G a = 3 from deg3 hc ht1s]
      exact ⟨fun _ => ⟨n31.symm, n12, by omega⟩, fun _ => by omega⟩
    by_cases h2 : a = t₂
    · subst h2; rw [dtz _ (Or.inl rfl)]; simp
    by_cases h3 : a = t₃
    · subst h3; rw [dtz _ (Or.inr rfl)]; simp
    rw [dnT a h1 h2 h3]; tauto
  have hcard : (spt G').card = n - 2 := by
    rw [hspt, card_erase_of_mem (mem_erase.mpr ⟨n23.symm, ht3s⟩), card_erase_of_mem ht2s, hn]
    omega
  -- connectivity
  have hcon' : ConS G' := by
    intro B hB
    set Bs : Finset V := B.filter (fun x => x ≠ t₁ ∧ x ≠ t₂ ∧ x ≠ t₃) ∪
      (if t₁ ∈ B then {t₁, t₂, t₃} else ∅) with hBs
    have memBs : ∀ x, x ∈ Bs ↔ (x ∈ B ∧ x ≠ t₁ ∧ x ≠ t₂ ∧ x ≠ t₃) ∨
        (t₁ ∈ B ∧ (x = t₁ ∨ x = t₂ ∨ x = t₃)) := by
      intro x
      rw [hBs, mem_union, mem_filter]
      split_ifs with h <;> simp [h]
    have hcl : Closed G Bs := by
      intro x y hx hy hxy
      rw [memBs] at hx hy
      rcases hx with ⟨hxB, hx1, hx2, hx3⟩ | ⟨ht, hxT⟩
      · by_cases hyT : y = t₁ ∨ y = t₂ ∨ y = t₃
        · have ht1 : t₁ ∉ B := fun ht => hy (Or.inr ⟨ht, hyT⟩)
          have hX : x = x₁ ∨ x = x₂ ∨ x = x₃ := by
            rcases outT x y hxy hyT hx1 hx2 hx3 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr e)
          exact hB x t₁ hxB ht1 ((adj' x t₁).mpr (Or.inr (Or.inr ⟨rfl, hx1, hX⟩)))
        · have hy1 : y ≠ t₁ := fun e => hyT (Or.inl e)
          have hy2 : y ≠ t₂ := fun e => hyT (Or.inr (Or.inl e))
          have hy3 : y ≠ t₃ := fun e => hyT (Or.inr (Or.inr e))
          have hyB : y ∉ B := fun h => hy (Or.inl ⟨h, hy1, hy2, hy3⟩)
          exact hB x y hxB hyB ((adj' x y).mpr (Or.inl ⟨hxy, hx1, hx2, hx3, hy1, hy2, hy3⟩))
      · have hy1 : y ≠ t₁ := fun e => hy (Or.inr ⟨ht, Or.inl e⟩)
        have hy2 : y ≠ t₂ := fun e => hy (Or.inr ⟨ht, Or.inr (Or.inl e)⟩)
        have hy3 : y ≠ t₃ := fun e => hy (Or.inr ⟨ht, Or.inr (Or.inr e)⟩)
        have hyB : y ∉ B := fun h => hy (Or.inl ⟨h, hy1, hy2, hy3⟩)
        have hX : y = x₁ ∨ y = x₂ ∨ y = x₃ := by
          rcases outT y x hxy.symm hxT hy1 hy2 hy3 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr e)
        exact hB t₁ y ht hyB ((adj' t₁ y).mpr (Or.inr (Or.inl ⟨rfl, hy1, hX⟩)))
    rcases hcon Bs hcl with h | h
    · left
      intro x hx hxs
      rw [hspt, mem_erase, mem_erase] at hxs
      by_cases h1 : x = t₁
      · subst h1; exact h x ((memBs x).mpr (Or.inr ⟨hx, Or.inl rfl⟩)) hxs.2.2
      · exact h x ((memBs x).mpr (Or.inl ⟨hx, h1, hxs.2.1, hxs.1⟩)) hxs.2.2
    · right
      intro x hxs
      rw [hspt, mem_erase, mem_erase] at hxs
      rcases (memBs x).mp (h hxs.2.2) with ⟨hx, -⟩ | ⟨ht, e | e | e⟩
      · exact hx
      · exact e ▸ ht
      · exact absurd e hxs.2.1
      · exact absurd e hxs.1
  have hbad' : ¬ Bad G' := by
    rw [Bad, hcard]; omega
  obtain ⟨col', hp', hH'⟩ := IH G' (by omega) hcG' hcon' hbad'
  -- colouring
  have e1 : G'.Adj t₁ x₁ := (adj' _ _).mpr (Or.inr (Or.inl ⟨rfl, d11, Or.inl rfl⟩))
  have e2 : G'.Adj t₁ x₂ := (adj' _ _).mpr (Or.inr (Or.inl ⟨rfl, b21, Or.inr (Or.inl rfl)⟩))
  have e3 : G'.Adj t₁ x₃ := (adj' _ _).mpr (Or.inr (Or.inl ⟨rfl, c31, Or.inr (Or.inr rfl)⟩))
  set c₁ := col' t₁ x₁ with hc₁
  set c₂ := col' t₁ x₂ with hc₂
  set c₃ := col' t₁ x₃ with hc₃
  have c12 : c₁ ≠ c₂ := hp'.proper t₁ x₁ x₂ e1 e2 hx12
  have c13 : c₁ ≠ c₃ := hp'.proper t₁ x₁ x₃ e1 e3 hx13
  have c23 : c₂ ≠ c₃ := hp'.proper t₁ x₂ x₃ e2 e3 hx23
  set col := upd (upd (upd (upd (upd col' t₂ x₂ c₂) t₃ x₃ c₃) t₁ t₂ c₃) t₂ t₃ c₁) t₃ t₁ c₂ with hcol
  have hcs : ∀ a b, col a b = col b a :=
    upd_symm (upd_symm (upd_symm (upd_symm (upd_symm hp'.symm _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
  have v12 : col t₁ t₂ = c₃ := by simp [hcol, upd, hD]
  have v23 : col t₂ t₃ = c₁ := by simp [hcol, upd, hD]
  have v31 : col t₃ t₁ = c₂ := by simp [hcol, upd, hD]
  have vx1 : col t₁ x₁ = c₁ := by simp [hcol, upd, hD]; rfl
  have vx2 : col t₂ x₂ = c₂ := by simp [hcol, upd, hD]
  have vx3 : col t₃ x₃ = c₃ := by simp [hcol, upd, hD]
  have voff : ∀ a b, a ≠ t₁ → a ≠ t₂ → a ≠ t₃ → b ≠ t₁ → b ≠ t₂ → b ≠ t₃ →
      col a b = col' a b := by
    intro a b h1 h2 h3 h4 h5 h6
    simp [hcol, upd, h1, h2, h3, h4, h5, h6]
  -- vertices outside the triangle: treat T as t₁
  let πT : V → V := fun y => if y = t₁ ∨ y = t₂ ∨ y = t₃ then t₁ else y
  have key : ∀ x y, x ≠ t₁ → x ≠ t₂ → x ≠ t₃ → G.Adj x y →
      G'.Adj x (πT y) ∧ col x y = col' x (πT y) := by
    intro x y h1 h2 h3 hxy
    by_cases hyT : y = t₁ ∨ y = t₂ ∨ y = t₃
    · have hπ : πT y = t₁ := if_pos hyT
      rw [hπ]
      rcases outT x y hxy hyT h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e1.symm, by rw [hcs, vx1, hp'.symm]⟩
      · exact ⟨e2.symm, by rw [hcs, vx2, hp'.symm]⟩
      · exact ⟨e3.symm, by rw [hcs, vx3, hp'.symm]⟩
    · have hπ : πT y = y := if_neg hyT
      rw [hπ]
      have hy1 : y ≠ t₁ := fun e => hyT (Or.inl e)
      have hy2 : y ≠ t₂ := fun e => hyT (Or.inr (Or.inl e))
      have hy3 : y ≠ t₃ := fun e => hyT (Or.inr (Or.inr e))
      exact ⟨(adj' x y).mpr (Or.inl ⟨hxy, h1, h2, h3, hy1, hy2, hy3⟩),
        voff x y h1 h2 h3 hy1 hy2 hy3⟩
  have πinj : ∀ x y z, x ≠ t₁ → x ≠ t₂ → x ≠ t₃ → G.Adj x y → G.Adj x z → y ≠ z →
      πT y ≠ πT z := by
    intro x y z h1 h2 h3 hy hz hyz e
    by_cases hyT : y = t₁ ∨ y = t₂ ∨ y = t₃ <;> by_cases hzT : z = t₁ ∨ z = t₂ ∨ z = t₃
    · rcases outT x y hy hyT h1 h2 h3 with ⟨ey, ex⟩ | ⟨ey, ex⟩ | ⟨ey, ex⟩ <;>
        rcases outT x z hz hzT h1 h2 h3 with ⟨ez, ex'⟩ | ⟨ez, ex'⟩ | ⟨ez, ex'⟩
      all_goals first
        | exact hyz (ey.trans ez.symm)
        | exact hx12 (ex.symm.trans ex') | exact hx13 (ex.symm.trans ex')
        | exact hx23 (ex.symm.trans ex') | exact hx12 (ex'.symm.trans ex)
        | exact hx13 (ex'.symm.trans ex) | exact hx23 (ex'.symm.trans ex)
    · have : πT y = t₁ := if_pos hyT
      have h' : πT z = z := if_neg hzT
      exact hzT (Or.inl (h'.symm.trans (e.symm.trans this)))
    · have : πT z = t₁ := if_pos hzT
      have h' : πT y = y := if_neg hyT
      exact hyT (Or.inl (h'.symm.trans (e.trans this)))
    · have h' : πT y = y := if_neg hyT
      have h'' : πT z = z := if_neg hzT
      exact hyz (h'.symm.trans (e.trans h''))
  have hrng : ∀ c ∈ ({c₁, c₂, c₃} : Finset ℕ), c ∈ ({1,2,3,4} : Finset ℕ) := by
    intro c hc'
    simp only [mem_insert, mem_singleton] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact hp'.range _ _ e1
    · exact hp'.range _ _ e2
    · exact hp'.range _ _ e3
  have hp : ProperCol G col := by
    refine ⟨hcs, fun x y hxy => ?_, fun x y z hy hz hyz => ?_⟩
    · by_cases h1 : x = t₁
      · subst h1
        rcases hT.Na y hxy with rfl | rfl | rfl
        · rw [v12]; exact hrng _ (by simp)
        · rw [hcs, v31]; exact hrng _ (by simp)
        · rw [vx1]; exact hrng _ (by simp)
      by_cases h2 : x = t₂
      · subst h2
        rcases hT.Nb y hxy with rfl | rfl | rfl
        · rw [v23]; exact hrng _ (by simp)
        · rw [hcs, v12]; exact hrng _ (by simp)
        · rw [vx2]; exact hrng _ (by simp)
      by_cases h3 : x = t₃
      · subst h3
        rcases hT.Nc y hxy with rfl | rfl | rfl
        · rw [v31]; exact hrng _ (by simp)
        · rw [hcs, v23]; exact hrng _ (by simp)
        · rw [vx3]; exact hrng _ (by simp)
      obtain ⟨hy', hc'⟩ := key x y h1 h2 h3 hxy
      rw [hc']; exact hp'.range _ _ hy'
    · by_cases h1 : x = t₁
      · subst h1
        rcases hT.Na y hy with rfl | rfl | rfl <;> rcases hT.Na z hz with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hyz
          | (simp only [v12, v23, v31, vx1, vx2, vx3, hcs x _]; first | exact c12 | exact c13 | exact c23 | exact c12.symm | exact c13.symm | exact c23.symm)
      by_cases h2 : x = t₂
      · subst h2
        rcases hT.Nb y hy with rfl | rfl | rfl <;> rcases hT.Nb z hz with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hyz
          | (simp only [v12, v23, v31, vx1, vx2, vx3, hcs x _]; first | exact c12 | exact c13 | exact c23 | exact c12.symm | exact c13.symm | exact c23.symm)
      by_cases h3 : x = t₃
      · subst h3
        rcases hT.Nc y hy with rfl | rfl | rfl <;> rcases hT.Nc z hz with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hyz
          | (simp only [v12, v23, v31, vx1, vx2, vx3, hcs x _]; first | exact c12 | exact c13 | exact c23 | exact c12.symm | exact c13.symm | exact c23.symm)
      obtain ⟨hy', hcy⟩ := key x y h1 h2 h3 hy
      obtain ⟨hz', hcz⟩ := key x z h1 h2 h3 hz
      rw [hcy, hcz]
      exact hp'.proper x _ _ hy' hz' (πinj x y z h1 h2 h3 hy hz hyz)
  have hTfin : ∀ a, a ∉ ({t₁, t₂, t₃} : Finset V) ↔ a ≠ t₁ ∧ a ≠ t₂ ∧ a ≠ t₃ := by
    intro a; simp
  refine ⟨col, hp, glue_tri hp hp'.symm hT hx12 hx13 hx23 (G' := G') (fun a b ha hb => ?_)
    ⟨e1, e2, e3⟩ (fun z hz => ?_) (fun a b ha hb hab => ?_) ⟨vx1.symm, vx2.symm, vx3.symm⟩ hH'⟩
  · rw [hTfin] at ha hb
    rw [adj']
    constructor
    · rintro (⟨h, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
      · exact h
      · exact absurd e ha.1
      · exact absurd e hb.1
    · intro h; exact Or.inl ⟨h, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2⟩
  · rcases (adj' t₁ z).mp hz with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact absurd rfl h
    · exact h
    · exact absurd rfl h
  · rw [hTfin] at ha hb
    exact (voff a b ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).symm

end tri

end Queens
