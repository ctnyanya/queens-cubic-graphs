import Mathlib
import ThreeCyc
import IndBase
import IndGraph
import IndTrans
import IndTri
import IndBridge
import IndCut2

/-!
# Theorem 2: the induction

Every graph whose support is connected and cubic, except K₄ and K₃,₃, has a proper colouring satisfying (H) (`thm2`).
Induction on the size of the support: up to 18 vertices by the computer check (hypothesis `BaseCase`); from 19 vertices on, handle a triangle with distinct outer neighbours
(step 1), 3-connected graphs (Theorem 1), bridges (step 3) and 2-edge cuts without bridges (step 4), in this order.
-/

open Finset Classical

namespace Queens

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Theorem 2. -/
theorem thm2 (hB : BaseCase) : ∀ n (G : SimpleGraph V), (spt G).card = n → CubS G → ConS G →
    ¬ Bad G → ∃ col, ProperCol G col ∧ HH G col := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hc hcon hbad
  have IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col := fun H hH => ih _ hH H rfl
  by_cases h0 : n = 0
  · -- no edges
    have he : spt G = ∅ := card_eq_zero.mp (hn.trans h0)
    have hno : ∀ x y, ¬ G.Adj x y := fun x y hxy => by
      have := spt_of_adj hxy; rw [he] at this; simp at this
    exact ⟨fun _ _ => 1, ⟨fun _ _ => rfl, fun x y h => absurd h (hno x y),
      fun x y _ h _ _ => absurd h (hno x y)⟩, hh_empty he _⟩
  have hne : (spt G).Nonempty := card_pos.mp (by omega)
  have hcub := sub_cubic hc
  have hconn := sub_conn hcon hne
  have hcard := card_sub (G := G)
  by_cases h18 : n ≤ 18
  · -- computer check
    obtain ⟨c, hp, hF, hS⟩ := hB _ (sub G) hcub hconn (by omega)
      (fun h4 => hbad (Or.inl (by omega)))
      (fun ⟨h6, htf⟩ => hbad (Or.inr ⟨by omega, trifree_sub htf⟩))
    exact ⟨_, proper_of_sub hp, hh_of_sub ⟨sf_of_faithful hp.symm hF, hS⟩⟩
  have h19 : 19 ≤ n := by omega
  -- step 1: a triangle with distinct outer neighbours
  by_cases hgt : ∃ t₁ t₂ t₃ x₁ x₂ x₃, Tri G t₁ t₂ t₃ x₁ x₂ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃
  · obtain ⟨t₁, t₂, t₃, x₁, x₂, x₃, hT, h12, h13, h23⟩ := hgt
    exact case_tri IH hc hcon hn h19 hT h12 h13 h23
  have hnogt : ∀ t₁ t₂ t₃ x₁ x₂ x₃, Tri G t₁ t₂ t₃ x₁ x₂ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      False := fun t₁ t₂ t₃ x₁ x₂ x₃ hT h12 h13 h23 => hgt ⟨t₁, t₂, t₃, x₁, x₂, x₃, hT, h12, h13, h23⟩
  by_cases h3 : ∀ A, Side G A → 3 ≤ (cutS G A).card
  · -- step 2: 3-connected, use Theorem 1
    have hev := even_card_cubic hcub
    obtain ⟨c, hp, hH⟩ := hh_of_large hcub (sub_three hc h3) (by
      rw [hcard]; rcases hev with ⟨k, hk⟩; rw [hcard] at hk; omega)
    exact ⟨_, proper_of_sub hp, hh_of_sub hH⟩
  push Not at h3
  obtain ⟨A, hA, hA3⟩ := h3
  by_cases hbr : ∃ A, Side G A ∧ (cutS G A).card = 1
  · -- step 3: a bridge
    obtain ⟨A', hA', h1⟩ := hbr
    exact case_bridge IH hc hcon hn hnogt hA' h1
  · -- step 4: a 2-edge cut without bridges
    have hnob : ∀ A, Side G A → (cutS G A).card ≠ 1 := fun A hA h1 => hbr ⟨A, hA, h1⟩
    have hpos := cut_pos hcon hA
    have h2 : (cutS G A).card = 2 := by have := hnob A hA; omega
    exact case_cut2 IH hc hcon hn h19 hnogt hnob hA h2

end Queens
