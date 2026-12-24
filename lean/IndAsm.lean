import Mathlib
import GlueBase
import GlueCut
import IndBase
import IndGraph
import IndClo
import IndSide
import IndBad

/-!
# Putting the colourings of two sides together (assembling L2, L3, L4)

`mix X colX colY cross`: colX inside A, colY outside A, cross on the cut edges. If the colours of the cut edges are free at both ends,
the combined colouring is proper (`mix_proper`). Then L2, L3 or L4 is applied.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hh_iff {H H' : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    (h : ∀ x y, H.Adj x y ↔ H'.Adj x y) (hH : HH H col) : HH H' col :=
  hh_sub hcs (fun x y hxy => (h x y).mpr hxy) hH

theorem proper_iff {H H' : SimpleGraph V} {col : V → V → ℕ}
    (h : ∀ x y, H.Adj x y ↔ H'.Adj x y) (hp : ProperCol H col) : ProperCol H' col :=
  ⟨hp.symm, fun x y hxy => hp.range x y ((h x y).mpr hxy),
    fun x y z hy hz hyz => hp.proper x y z ((h x y).mpr hy) ((h x z).mpr hz) hyz⟩

theorem free_iff {H H' : SimpleGraph V} {col : V → V → ℕ} {x : V} {c : ℕ}
    (h : ∀ x y, H.Adj x y ↔ H'.Adj x y) (hf : Free H col x c) : Free H' col x c :=
  fun y hy => hf y ((h x y).mpr hy)

/-- The colourings of two sides put together. -/
def mix (X : Finset V) (colX colY cross : V → V → ℕ) (x y : V) : ℕ :=
  if x ∈ X ∧ y ∈ X then colX x y else if x ∉ X ∧ y ∉ X then colY x y else cross x y

section mix
variable {G : SimpleGraph V} {X : Finset V} {colX colY cross : V → V → ℕ}

theorem mix_in {x y : V} (hx : x ∈ X) (hy : y ∈ X) : mix X colX colY cross x y = colX x y := by
  simp [mix, hx, hy]

theorem mix_out {x y : V} (hx : x ∉ X) (hy : y ∉ X) : mix X colX colY cross x y = colY x y := by
  simp [mix, hx, hy]

theorem mix_cr {x y : V} (h : (x ∈ X ↔ y ∉ X)) : mix X colX colY cross x y = cross x y := by
  unfold mix
  rw [if_neg (fun h' => (h.mp h'.1) h'.2), if_neg (fun h' => h'.1 (h.mpr h'.2))]

theorem mix_proper (hpX : ProperCol (restr G X) colX) (hpY : ProperCol (restr G Xᶜ) colY)
    (hcs : ∀ x y, cross x y = cross y x)
    (hcr : ∀ x y, (x ∈ X ↔ y ∉ X) → G.Adj x y → cross x y ∈ ({1,2,3,4} : Finset ℕ))
    (hfX : ∀ x z, x ∈ X → z ∉ X → G.Adj x z → Free (restr G X) colX x (cross x z))
    (hfY : ∀ x z, x ∉ X → z ∈ X → G.Adj x z → Free (restr G Xᶜ) colY x (cross x z))
    (hcc : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → (x ∈ X ↔ y ∉ X) → (x ∈ X ↔ z ∉ X) → False) :
    ProperCol G (mix X colX colY cross) := by
  refine ⟨fun x y => ?_, fun x y hxy => ?_, fun x y z hy hz hyz => ?_⟩
  · by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · rw [mix_in hx hy, mix_in hy hx, hpX.symm]
    · rw [mix_cr (by tauto), mix_cr (by tauto), hcs]
    · rw [mix_cr (by tauto), mix_cr (by tauto), hcs]
    · rw [mix_out hx hy, mix_out hy hx, hpY.symm]
  · by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · rw [mix_in hx hy]; exact hpX.range x y ⟨hxy, hx, hy⟩
    · rw [mix_cr (by tauto)]; exact hcr x y (by tauto) hxy
    · rw [mix_cr (by tauto)]; exact hcr x y (by tauto) hxy
    · rw [mix_out hx hy]; exact hpY.range x y ⟨hxy, by simpa using hx, by simpa using hy⟩
  · by_cases hx : x ∈ X
    · by_cases hyX : y ∈ X <;> by_cases hzX : z ∈ X
      · rw [mix_in hx hyX, mix_in hx hzX]; exact hpX.proper x y z ⟨hy, hx, hyX⟩ ⟨hz, hx, hzX⟩ hyz
      · rw [mix_in hx hyX, mix_cr (by tauto)]
        exact hfX x z hx hzX hz y ⟨hy, hx, hyX⟩
      · rw [mix_cr (by tauto), mix_in hx hzX]
        exact (hfX x y hx hyX hy z ⟨hz, hx, hzX⟩).symm
      · exact (hcc x y z hy hz hyz (by tauto) (by tauto)).elim
    · have hx' : x ∈ Xᶜ := by simpa using hx
      by_cases hyX : y ∈ X <;> by_cases hzX : z ∈ X
      · exact (hcc x y z hy hz hyz (by tauto) (by tauto)).elim
      · rw [mix_cr (by tauto), mix_out hx hzX]
        exact (hfY x y hx hyX hy z ⟨hz, hx', by simpa using hzX⟩).symm
      · rw [mix_out hx hyX, mix_cr (by tauto)]
        exact hfY x z hx hzX hz y ⟨hy, hx', by simpa using hyX⟩
      · rw [mix_out hx hyX, mix_out hx hzX]
        exact hpY.proper x y z ⟨hy, hx', by simpa using hyX⟩ ⟨hz, hx', by simpa using hzX⟩ hyz

theorem hh_mixX (hH : HH (restr G X) colX) : HH (restr G X) (mix X colX colY cross) :=
  hh_congr (fun x y h => (mix_in h.2.1 h.2.2).symm) hH

theorem hh_mixY (hH : HH (restr G Xᶜ) colY) : HH (restr G Xᶜ) (mix X colX colY cross) :=
  hh_congr (fun x y h => (mix_out (by simpa using h.2.1) (by simpa using h.2.2)).symm) hH

end mix

section asm
variable {G : SimpleGraph V}

/-- Assembling L2: bridge ab, both sides have (H), and the colour c is free at a and at b. -/
theorem asm_L2 {X : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∉ X) (hab : G.Adj a b)
    (hcut : ∀ x y, x ∈ X → y ∉ X → G.Adj x y → x = a ∧ y = b)
    {colX colY : V → V → ℕ} {c : ℕ} (hc : c ∈ ({1,2,3,4} : Finset ℕ))
    (hpX : ProperCol (restr G X) colX) (hHX : HH (restr G X) colX) (hfX : Free (restr G X) colX a c)
    (hpY : ProperCol (restr G Xᶜ) colY) (hHY : HH (restr G Xᶜ) colY)
    (hfY : Free (restr G Xᶜ) colY b c) :
    ∃ col, ProperCol G col ∧ HH G col := by
  have hp := mix_proper (G := G) hpX hpY (cross := fun _ _ => c) (fun _ _ => rfl)
    (fun _ _ _ _ => hc)
    (fun x z hx hz hxz => by obtain ⟨rfl, -⟩ := hcut x z hx hz hxz; exact hfX)
    (fun x z hx hz hxz => by obtain ⟨rfl, rfl⟩ := hcut z x hz hx hxz.symm; exact hfY)
    (fun x y z hy hz hyz h1 h2 => by
      by_cases hx : x ∈ X
      · obtain ⟨-, rfl⟩ := hcut x y hx (h1.mp hx) hy
        obtain ⟨-, rfl⟩ := hcut x z hx (h2.mp hx) hz
        exact hyz rfl
      · obtain ⟨rfl, -⟩ := hcut y x (by tauto) hx hy.symm
        obtain ⟨rfl, -⟩ := hcut z x (by tauto) hx hz.symm
        exact hyz rfl)
  exact ⟨_, hp, glue_bridge hp ha hb hab hcut (hh_mixX hHX) (hh_mixY hHY)⟩

/-- The cut edges of a 2-edge cut: no other edges cross, and a vertex meets at most one cut edge. -/
theorem cut2_cc {X : Finset V} {x₁ y₁ x₂ y₂ : V} (h : Cut2 G X x₁ y₁ x₂ y₂) (hy : y₁ ≠ y₂) :
    ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → (x ∈ X ↔ y ∉ X) → (x ∈ X ↔ z ∉ X) → False := by
  intro x y z hxy hxz hyz h1 h2
  by_cases hx : x ∈ X
  · rcases h.cut x y hx (h1.mp hx) hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases h.cut x z hx (h2.mp hx) hxz with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact hyz (e2.trans e4.symm)
    · exact h.ne (e1.symm.trans e3)
    · exact h.ne (e3.symm.trans e1)
    · exact hyz (e2.trans e4.symm)
  · rcases h.cut y x (by tauto) hx hxy.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases h.cut z x (by tauto) hx hxz.symm with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact hyz (e1.trans e3.symm)
    · exact hy (e2.symm.trans e4)
    · exact hy (e4.symm.trans e2)
    · exact hyz (e1.trans e3.symm)

/-- Assembling L4. -/
theorem asm_L4 {X : Finset V} {x₁ y₁ x₂ y₂ : V} (h : Cut2 G X x₁ y₁ x₂ y₂) (hy : y₁ ≠ y₂)
    {colX colY : V → V → ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (hk1 : k₁ ∈ ({1,2,3,4} : Finset ℕ))
    (hk2 : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    (hpX : ProperCol (restr G X) colX) (hHX : HH (restr G X) colX)
    (hP : P3 (restr G X) colX x₁ x₂ k₁ k₂)
    (hfX1 : Free (restr G X) colX x₁ k₁) (hfX2 : Free (restr G X) colX x₂ k₂)
    (hpY : ProperCol (restr G Xᶜ) colY) (hHY : HH (restr G Xᶜ) colY)
    (hfY1 : Free (restr G Xᶜ) colY y₁ k₁) (hfY2 : Free (restr G Xᶜ) colY y₂ k₂) :
    ∃ col, ProperCol G col ∧ HH G col := by
  set cross : V → V → ℕ := fun x y => if (x = x₁ ∧ y = y₁) ∨ (x = y₁ ∧ y = x₁) then k₁ else k₂
    with hcross
  have c1 : ∀ x z, x ∈ X → z ∉ X → G.Adj x z →
      (x = x₁ ∧ z = y₁ ∧ cross x z = k₁) ∨ (x = x₂ ∧ z = y₂ ∧ cross x z = k₂) := by
    intro x z hx hz hxz
    rcases h.cut x z hx hz hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl, by simp [hcross]⟩
    · right; refine ⟨rfl, rfl, ?_⟩
      simp only [hcross]
      rw [if_neg]
      rintro (⟨e, -⟩ | ⟨e, -⟩)
      · exact h.ne e.symm
      · exact h.b1 (e ▸ h.a2)
  have hcs : ∀ x y, cross x y = cross y x := by
    intro x y; simp only [hcross]
    by_cases hh : (x = x₁ ∧ y = y₁) ∨ (x = y₁ ∧ y = x₁)
    · rw [if_pos hh, if_pos (by tauto)]
    · rw [if_neg hh, if_neg (by tauto)]
  have hp := mix_proper (G := G) hpX hpY (cross := cross) hcs
    (fun x y hxy hadj => by
      by_cases hx : x ∈ X
      · rcases c1 x y hx (hxy.mp hx) hadj with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
        exacts [hk1, hk2]
      · rw [hcs]
        rcases c1 y x (by tauto) hx hadj.symm with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
        exacts [hk1, hk2])
    (fun x z hx hz hxz => by
      rcases c1 x z hx hz hxz with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ <;> rw [e]
      exacts [hfX1, hfX2])
    (fun x z hx hz hxz => by
      rw [hcs]
      rcases c1 z x hz hx hxz.symm with ⟨-, rfl, e⟩ | ⟨-, rfl, e⟩ <;> rw [e]
      exacts [hfY1, hfY2])
    (cut2_cc h hy)
  have v1 : mix X colX colY cross x₁ y₁ = k₁ := by
    rw [mix_cr ⟨fun _ => h.b1, fun _ => h.a1⟩]
    rcases c1 x₁ y₁ h.a1 h.b1 h.e1 with ⟨-, -, e⟩ | ⟨e, -, -⟩
    · exact e
    · exact absurd e h.ne
  have v2 : mix X colX colY cross x₂ y₂ = k₂ := by
    rw [mix_cr ⟨fun _ => h.b2, fun _ => h.a2⟩]
    rcases c1 x₂ y₂ h.a2 h.b2 h.e2 with ⟨e, -, -⟩ | ⟨-, -, e⟩
    · exact absurd e.symm h.ne
    · exact e
  refine ⟨_, hp, glue_cut2_diff hp h.a1 h.a2 h.b1 h.b2 h.ne hy h.e1 h.e2 h.cut
    (by rw [v1, v2]; exact hk) (hh_mixX hHX) (hh_mixY hHY) ?_⟩
  rw [v1, v2]
  exact p3_congr (fun x y hxy => (mix_in hxy.2.1 hxy.2.2).symm) hP

/-- Assembling L3: both closures have (H), and both closure edges have colour k. -/
theorem asm_L3 {X : Finset V} {x₁ y₁ x₂ y₂ : V} (h : Cut2 G X x₁ y₁ x₂ y₂) (hy : y₁ ≠ y₂)
    (hnx : ¬ G.Adj x₁ x₂) (hny : ¬ G.Adj y₁ y₂) {colX colY : V → V → ℕ} {k : ℕ}
    (hpX : ProperCol (addE (restr G X) x₁ x₂ h.ne) colX) (hHX : HH (addE (restr G X) x₁ x₂ h.ne) colX)
    (hkX : colX x₁ x₂ = k)
    (hpY : ProperCol (addE (restr G Xᶜ) y₁ y₂ hy) colY) (hHY : HH (addE (restr G Xᶜ) y₁ y₂ hy) colY)
    (hkY : colY y₁ y₂ = k) :
    ∃ col, ProperCol G col ∧ HH G col := by
  have hxX : ∀ a b, (addE (restr G X) x₁ x₂ h.ne).Adj a b → a ∈ X ∧ b ∈ X := by
    rintro a b (⟨-, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h.a1, h.a2⟩
    · exact ⟨h.a2, h.a1⟩
  have hyY : ∀ a b, (addE (restr G Xᶜ) y₁ y₂ hy).Adj a b → a ∉ X ∧ b ∉ X := by
    rintro a b (⟨-, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simpa using h1, by simpa using h2⟩
    · exact ⟨h.b1, h.b2⟩
    · exact ⟨h.b2, h.b1⟩
  have hkC : k ∈ ({1,2,3,4} : Finset ℕ) := by
    rw [← hkX]; exact hpX.range _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have frX : ∀ x, x = x₁ ∨ x = x₂ → Free (restr G X) colX x k := by
    intro x hx z hz
    rcases hx with rfl | rfl
    · rw [← hkX]
      exact hpX.proper x z x₂ (Or.inl hz) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun e => hnx (e ▸ hz.1))
    · rw [← hkX, hpX.symm x₁ x]
      exact hpX.proper x z x₁ (Or.inl hz) (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (fun e => hnx (e ▸ hz.1.symm))
  have frY : ∀ x, x = y₁ ∨ x = y₂ → Free (restr G Xᶜ) colY x k := by
    intro x hx z hz
    rcases hx with rfl | rfl
    · rw [← hkY]
      exact hpY.proper x z y₂ (Or.inl hz) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun e => hny (e ▸ hz.1))
    · rw [← hkY, hpY.symm y₁ x]
      exact hpY.proper x z y₁ (Or.inl hz) (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (fun e => hny (e ▸ hz.1.symm))
  have hp := mix_proper (G := G) (proper_sub (fun a b hab => Or.inl hab) hpX)
    (proper_sub (fun a b hab => Or.inl hab) hpY) (cross := fun _ _ => k) (fun _ _ => rfl)
    (fun _ _ _ _ => hkC)
    (fun x z hx hz hxz => by
      rcases h.cut x z hx hz hxz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact frX _ (Or.inl rfl)
      · exact frX _ (Or.inr rfl))
    (fun x z hx hz hxz => by
      rcases h.cut z x hz hx hxz.symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact frY _ (Or.inl rfl)
      · exact frY _ (Or.inr rfl))
    (cut2_cc h hy)
  have vX : ∀ a b, (addE (restr G X) x₁ x₂ h.ne).Adj a b → colX a b = mix X colX colY (fun _ _ => k) a b :=
    fun a b hab => (mix_in (hxX a b hab).1 (hxX a b hab).2).symm
  have vY : ∀ a b, (addE (restr G Xᶜ) y₁ y₂ hy).Adj a b → colY a b = mix X colX colY (fun _ _ => k) a b :=
    fun a b hab => (mix_out (hyY a b hab).1 (hyY a b hab).2).symm
  have v1 : mix X colX colY (fun _ _ => k) x₁ y₁ = k :=
    mix_cr ⟨fun _ => h.b1, fun _ => h.a1⟩
  have v2 : mix X colX colY (fun _ _ => k) x₂ y₂ = k :=
    mix_cr ⟨fun _ => h.b2, fun _ => h.a2⟩
  refine ⟨_, hp, glue_cut2_same hp h.a1 h.a2 h.b1 h.b2 h.ne hy h.e1 h.e2 h.cut
    (by rw [v1, v2]) (by rw [v1, mix_in h.a1 h.a2, hkX]) (by rw [v1, mix_out h.b1 h.b2, hkY])
    (hh_congr vX hHX) (hh_congr vY hHY)⟩

end asm

end Queens
