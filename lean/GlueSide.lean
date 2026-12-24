import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueCut
import GlueRung

/-!
# Basic facts about sides

The text asks only that a side be faithful: a graph in which every edge can be reached from a vertex of degree ≤ 2 and all degrees are ≤ 3
has no nonzero self-stress (`nss_of_low`), so "the side is faithful" is HH here. Also: a single edge satisfies (H) (`hh_edge`); if the closure
satisfies (H), so does the side (`hh_of_closure`, the regular end of a ladder side); two parts with no edges between them, each with (H), together have (H) (`glue_disj`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A sum of at most two terms with distinct colours vanishes only if all coefficients vanish. -/
theorem small_zero {x : V} {col : V → V → ℕ} (S : Finset V) (hS : S.card ≤ 2)
    (hr : ∀ a ∈ S, col x a ∈ ({1,2,3,4} : Finset ℕ))
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → col x a ≠ col x b) {c : V → ℚ}
    (h : ∑ y ∈ S, c y • fv (col x y) = 0) : ∀ y ∈ S, c y = 0 := by
  interval_cases hc : S.card
  · simp [card_eq_zero.mp hc]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    simp only [sum_singleton] at h
    intro y hy; rw [mem_singleton.mp hy]; exact smul_fv_eq_zero (hr a (mem_singleton_self a)) h
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    rw [sum_pair hab] at h
    obtain ⟨h1, h2⟩ := indep (hr a (by simp)) (hr b (by simp)) (hd a (by simp) b (by simp) hab) h
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with h' | h' <;> rw [h']
    exacts [h1, h2]

/-- A side has no nonzero self-stress: all degrees are ≤ 3 and every edge can be reached from a vertex of degree ≤ 2. -/
theorem nss_of_low {G : SimpleGraph V} {col : V → V → ℕ} (hp : ProperCol G col)
    (hdeg : ∀ x, (G.neighborFinset x).card ≤ 3)
    (hR : ∀ x y, G.Adj x y → ∃ p, (G.neighborFinset p).card ≤ 2 ∧ G.Reachable p x) :
    NSS G col := by
  intro w hw
  have hbal : ∀ x, ∑ y ∈ G.neighborFinset x, w x y • fv (col x y) = 0 := by
    intro x
    have hb := bal_vec hw x
    rw [Pi.zero_apply] at hb
    rw [← hb]
    apply sum_subset (subset_univ _)
    intro y _ hy
    rw [hw.2.1 x y (fun h => hy ((G.mem_neighborFinset x y).mpr h)), zero_smul]
  have loc : ∀ x, ((∃ y₀, G.Adj x y₀ ∧ w x y₀ = 0) ∨ (G.neighborFinset x).card ≤ 2) →
      ∀ y, w x y = 0 := by
    intro x hx y
    have hr : ∀ a ∈ G.neighborFinset x, col x a ∈ ({1,2,3,4} : Finset ℕ) :=
      fun a ha => hp.range x a ((G.mem_neighborFinset x a).mp ha)
    have hd : ∀ a ∈ G.neighborFinset x, ∀ b ∈ G.neighborFinset x, a ≠ b → col x a ≠ col x b :=
      fun a ha b hb hab => hp.proper x a b ((G.mem_neighborFinset x a).mp ha)
        ((G.mem_neighborFinset x b).mp hb) hab
    by_cases hy : G.Adj x y
    · have hyN : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hy
      rcases hx with ⟨y₀, h0, hw0⟩ | h2
      · by_cases hyy : y = y₀
        · rw [hyy, hw0]
        · have hy0N : y₀ ∈ G.neighborFinset x := (G.mem_neighborFinset x y₀).mpr h0
          have hc : ((G.neighborFinset x).erase y₀).card ≤ 2 := by
            rw [card_erase_of_mem hy0N]; have := hdeg x; omega
          have hs : ∑ z ∈ (G.neighborFinset x).erase y₀, w x z • fv (col x z) = 0 := by
            rw [sum_erase _ (by rw [hw0, zero_smul])]; exact hbal x
          exact small_zero _ hc (fun a ha => hr a (mem_of_mem_erase ha))
            (fun a ha b hb => hd a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) hs y
            (mem_erase.mpr ⟨hyy, hyN⟩)
      · exact small_zero _ h2 hr hd (hbal x) y hyN
    · exact hw.2.1 x y hy
  have prop : ∀ u v (q : G.Walk u v), (∀ y, w u y = 0) → ∀ y, w v y = 0 := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      exact loc _ (Or.inl ⟨_, h.symm, by rw [hw.1, hu, neg_zero]⟩)
  intro x y
  by_cases hxy : G.Adj x y
  · obtain ⟨p, hp2, ⟨q⟩⟩ := hR x y hxy
    exact prop p x q (loc p (Or.inr hp2)) y
  · exact hw.2.1 x y hxy

/-- A single edge ab satisfies (H). -/
theorem hh_edge {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x) {a b : V}
    (hab : G.Adj a b) (hE : ∀ x y, G.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hc : col a b ∈ ({1,2,3,4} : Finset ℕ)) : HH G col := by
  have hne := G.ne_of_adj hab
  have one : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ →
      w a b • fv (col a b) = ℓ a ∧ ∀ z, z ≠ a → z ≠ b → ℓ z = 0 := by
    intro w ℓ hw
    refine ⟨?_, fun z hza hzb => ?_⟩
    · rw [← bal_vec hw a, sum_eq_single b (fun y _ hyb => by
        rw [hw.2.1 a y (fun h => by rcases hE a y h with h' | h'; exact hyb h'.2; exact hne h'.1),
          zero_smul]) (fun h => absurd (mem_univ b) h)]
    · rw [← bal_vec hw z]
      exact sum_eq_zero (fun y _ => by
        rw [hw.2.1 z y (fun h => by rcases hE z y h with h' | h'; exact hza h'.1; exact hzb h'.1),
          zero_smul])
  have zero_of : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ → w a b = 0 →
      ∀ x y, w x y = 0 := by
    intro w ℓ hw h0 x y
    by_cases h : G.Adj x y
    · rcases hE x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact h0
      · rw [hw.1, h0, neg_zero]
    · exact hw.2.1 x y h
  refine ⟨fun u v κ huv hκ w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨e1, e2⟩ := one w _ hw
    have hu : u = a ∨ u = b := by
      by_contra h; push Not at h
      have := e2 u h.1 h.2; rw [load_eq, if_pos rfl] at this; exact fv_ne_zero hκ this
    have hv : v = a ∨ v = b := by
      by_contra h; push Not at h
      have := e2 v h.1 h.2; rw [load_eq, if_neg (Ne.symm huv), if_pos rfl] at this
      exact fv_ne_zero hκ (neg_eq_zero.mp this)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · rw [hu, hv, load_eq, if_pos rfl] at e1
      rw [hu, hv]; exact ⟨hab, (parallel hc hκ e1).1⟩
    · rw [hu, hv, load_eq, if_neg hne, if_pos rfl] at e1
      rw [hu, hv, hcs]
      refine ⟨hab.symm, (parallel hc hκ (a := -w a b) ?_).1⟩
      rw [neg_smul, e1, neg_neg]
    · exact absurd (hu.trans hv.symm) huv
  · exact zero_of w 0 hw (smul_fv_eq_zero hc (one w 0 hw).1)

/-- If the closure satisfies (H), so does the side. -/
theorem hh_of_closure {S : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    {a b : V} (hab : a ≠ b) (hnab : ¬ S.Adj a b) (hH : HH (addE S a b hab) col) : HH S col :=
  ⟨fun _ _ _ huv hκ _ hw => closure_sf hcs hab hnab hH huv hκ hw,
    fun w hw => hH.2 w (stress_mono (fun _ _ h => Or.inl h) hw)⟩

/-- Two parts with no edges between them, each satisfying (H), together satisfy (H). -/
theorem glue_disj {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    {A : Finset V} (hcut : ∀ x y, x ∈ A → y ∉ A → ¬ G.Adj x y)
    (hA : HH (restr G A) col) (hB : HH (restr G Aᶜ) col) : HH G col := by
  have side : ∀ (B : Finset V), (∀ x y, x ∈ B → y ∉ B → ¬ G.Adj x y) →
      ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ →
      IsStress (restr G B) col (fun x y => if x ∈ B ∧ y ∈ B then w x y else 0)
        (fun x => if x ∈ B then ℓ x else 0) := by
    intro B hcB w ℓ hw
    refine stress_congr (stress_restr hw B) (fun x => ?_)
    by_cases hx : x ∈ B
    · rw [if_pos hx, if_pos hx, cross_zero (fun y hy => hw.2.1 x y (hcB x y hx hy)), sub_zero]
    · rw [if_neg hx, if_neg hx]
  have hcutB : ∀ x y, x ∈ Aᶜ → y ∉ Aᶜ → ¬ G.Adj x y := fun x y hx hy h =>
    hcut y x (by simpa using hy) (by simpa using hx) h.symm
  refine ⟨fun u v κ huv hκ w hw => ?_, fun w hw => ?_⟩
  · have sA := side A hcut w _ hw
    have sB := side Aᶜ hcutB w _ hw
    have hl := load_eq u v κ
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · obtain ⟨h1, h2⟩ := hA.1 u v κ huv hκ _ (stress_congr sA (fun x => by
        by_cases hx : x ∈ A
        · rw [if_pos hx]
        · rw [if_neg hx, hl, if_neg (ne_of_mem_of_not_mem hu hx).symm,
            if_neg (ne_of_mem_of_not_mem hv hx).symm]))
      exact ⟨h1.1, h2⟩
    · exfalso
      have := load_total hcs sA
      rw [sum_eq_single u (fun x _ hxu => by
          by_cases hx : x ∈ A
          · rw [if_pos hx, hl, if_neg hxu, if_neg (ne_of_mem_of_not_mem hx hv)]
          · rw [if_neg hx]) (fun h => absurd (mem_univ u) h), if_pos hu, hl, if_pos rfl] at this
      exact fv_ne_zero hκ this
    · exfalso
      have := load_total hcs sA
      rw [sum_eq_single v (fun x _ hxv => by
          by_cases hx : x ∈ A
          · rw [if_pos hx, hl, if_neg (ne_of_mem_of_not_mem hx hu), if_neg hxv]
          · rw [if_neg hx]) (fun h => absurd (mem_univ v) h), if_pos hv, hl,
        if_neg (Ne.symm huv), if_pos rfl] at this
      exact fv_ne_zero hκ (neg_eq_zero.mp this)
    · have hu' : u ∈ Aᶜ := by simpa using hu
      have hv' : v ∈ Aᶜ := by simpa using hv
      obtain ⟨h1, h2⟩ := hB.1 u v κ huv hκ _ (stress_congr sB (fun x => by
        by_cases hx : x ∈ Aᶜ
        · rw [if_pos hx]
        · rw [if_neg hx, hl, if_neg (ne_of_mem_of_not_mem hu' hx).symm,
            if_neg (ne_of_mem_of_not_mem hv' hx).symm]))
      exact ⟨h1.1, h2⟩
  · have zA := hA.2 _ (stress_congr (side A hcut w _ hw) (fun x => by
      by_cases hx : x ∈ A
      · rw [if_pos hx]
      · rw [if_neg hx]; rfl))
    have zB := hB.2 _ (stress_congr (side Aᶜ hcutB w _ hw) (fun x => by
      by_cases hx : x ∈ Aᶜ
      · rw [if_pos hx]
      · rw [if_neg hx]; rfl))
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have := zA x y; rwa [if_pos ⟨hx, hy⟩] at this
    · exact hw.2.1 x y (hcut x y hx hy)
    · rw [hw.1]; rw [hw.2.1 y x (hcut y x hy hx), neg_zero]
    · have := zB x y
      rwa [if_pos ⟨by simpa using hx, by simpa using hy⟩] at this

end Queens
