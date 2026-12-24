import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueCut
import GlueSub

/-!
# Gluing lemma L5 (ladder sides): adding one rung

A side S′ satisfies (H), with interface vertices p and q; add two new vertices p₀, q₀ and three edges p₀p, q₀q, p₀q₀ with a proper colouring;
then the new side S satisfies (H). A ladder side is an end block with rungs added one at a time, so L5 follows rung by rung.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The loads of a stress add up to 0. -/
theorem load_total {G : SimpleGraph V} {col : V → V → ℕ} {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hcs : ∀ x y, col x y = col y x) (hw : IsStress G col w ℓ) : ∑ x, ℓ x = 0 := by
  rw [side_sum hcs hw univ]
  exact sum_eq_zero (fun x _ => sum_eq_zero (fun y hy => by simp at hy))

/-- L5′: adding one rung. -/
theorem glue_rung {S' S : SimpleGraph V} {col : V → V → ℕ} {p q p₀ q₀ : V}
    (hp : ProperCol S col) (hpq : p ≠ q) (h0 : p₀ ≠ q₀) (hpp : p₀ ≠ p) (hpq0 : p₀ ≠ q)
    (hqp : q₀ ≠ p) (hqq : q₀ ≠ q)
    (hS : ∀ a b, S.Adj a b ↔ S'.Adj a b ∨ (a = p₀ ∧ b = p) ∨ (a = p ∧ b = p₀) ∨
      (a = q₀ ∧ b = q) ∨ (a = q ∧ b = q₀) ∨ (a = p₀ ∧ b = q₀) ∨ (a = q₀ ∧ b = p₀))
    (hiso : ∀ z, ¬ S'.Adj p₀ z ∧ ¬ S'.Adj q₀ z) (hH : HH S' col) : HH S col := by
  have hcs := hp.symm
  have hle : ∀ a b, S'.Adj a b → S.Adj a b := fun a b h => (hS a b).mpr (Or.inl h)
  have e1 : S.Adj p₀ p := (hS _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have e2 : S.Adj q₀ q := (hS _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have e0 : S.Adj p₀ q₀ := (hS _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hNp : ∀ b, S.Adj p₀ b → b = p ∨ b = q₀ := by
    intro b hb
    rcases (hS p₀ b).mp hb with h | h | h | h | h | h | h
    · exact absurd h (hiso b).1
    · exact Or.inl h.2
    · exact absurd h.1 hpp
    · exact absurd h.1 h0
    · exact absurd h.1 hpq0
    · exact Or.inr h.2
    · exact absurd h.1 h0
  have hNq : ∀ b, S.Adj q₀ b → b = q ∨ b = p₀ := by
    intro b hb
    rcases (hS q₀ b).mp hb with h | h | h | h | h | h | h
    · exact absurd h (hiso b).2
    · exact absurd h.1 h0.symm
    · exact absurd h.1 hqp
    · exact Or.inl h.2
    · exact absurd h.1 hqq
    · exact absurd h.1 h0.symm
    · exact Or.inr h.2
  have hc1 := hp.range _ _ e1
  have hc2 := hp.range _ _ e2
  have hc0 := hp.range _ _ e0
  have h10 : col p₀ p ≠ col p₀ q₀ := hp.proper p₀ p q₀ e1 e0 hqp.symm
  have h20 : col q₀ q ≠ col q₀ p₀ := hp.proper q₀ q p₀ e2 e0.symm hpq0.symm
  -- the vertex set without p₀, q₀
  set A : Finset V := (univ.erase p₀).erase q₀ with hA
  have memA : ∀ z, z ∈ A ↔ z ≠ p₀ ∧ z ≠ q₀ := by intro z; simp [hA, and_comm]
  have hrS : ∀ a b, (restr S A).Adj a b → S'.Adj a b := by
    rintro a b ⟨h, ha, hb⟩
    rw [memA] at ha hb
    rcases (hS a b).mp h with h' | h' | h' | h' | h' | h' | h'
    · exact h'
    all_goals (first | exact absurd h'.1 ha.1 | exact absurd h'.1 ha.2 | exact absurd h'.2 hb.1 | exact absurd h'.2 hb.2)
  have res : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress S col w ℓ →
      IsStress S' col (fun x y => if x ∈ A ∧ y ∈ A then w x y else 0)
        (fun x => if x ∈ A then ℓ x - (if x = p then w p p₀ • fv (col p₀ p) else 0)
          - (if x = q then w q q₀ • fv (col q₀ q) else 0) else 0) ∧
      w p₀ p • fv (col p₀ p) + w p₀ q₀ • fv (col p₀ q₀) = ℓ p₀ ∧
      w q₀ q • fv (col q₀ q) + w q₀ p₀ • fv (col q₀ p₀) = ℓ q₀ := by
    intro w ℓ hw
    have hnz : ∀ x y, w x y ≠ 0 → S.Adj x y := fun x y hne => by
      by_contra h; exact hne (hw.2.1 x y h)
    refine ⟨stress_congr (stress_mono hrS (stress_restr hw A)) (fun x => ?_),
      bal_two hw hqp.symm hNp, bal_two hw hpq0.symm hNq⟩
    by_cases hx : x ∈ A
    · rw [if_pos hx, if_pos hx, sub_sub]
      congr 1
      have hx' := (memA x).mp hx
      have hF : univ.filter (· ∉ A) = {p₀, q₀} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, memA, mem_insert, mem_singleton]
        tauto
      rw [hF, sum_pair h0]
      congr 1
      · by_cases hxp : x = p
        · rw [if_pos hxp, hxp, hcs p p₀]
        · rw [if_neg hxp, hw.2.1 x p₀ (fun h => by
            rcases hNp x h.symm with h' | h'; exact hxp h'; exact hx'.2 h'), zero_smul]
      · by_cases hxq : x = q
        · rw [if_pos hxq, hxq, hcs q q₀]
        · rw [if_neg hxq, hw.2.1 x q₀ (fun h => by
            rcases hNq x h.symm with h' | h'; exact hxq h'; exact hx'.1 h'), zero_smul]
    · rw [if_neg hx, if_neg hx]
  have pA : p ∈ A := (memA p).mpr ⟨hpp.symm, hqp.symm⟩
  have qA : q ∈ A := (memA q).mpr ⟨hpq0.symm, hqq.symm⟩
  have hcp : col p₀ p = col p p₀ := hcs _ _
  have hc0' := hp.range _ _ e0.symm
  have hwz : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress S col w ℓ →
      (∀ x, x ∈ A → ∀ y, y ∈ A → (if x ∈ A ∧ y ∈ A then w x y else 0) = 0) →
      w p₀ p = 0 → w p₀ q₀ = 0 → w q₀ q = 0 → ∀ a b, w a b = 0 := by
    intro w ℓ hw hA0 h1 h2 h3 a b
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · have := hA0 a ha b hb; rwa [if_pos ⟨ha, hb⟩] at this
    all_goals
      first
      | (rw [memA] at ha; push Not at ha
         rcases (show a = p₀ ∨ a = q₀ by tauto) with h | h <;> rw [h]
         · by_cases hbp : b = p; · rw [hbp, h1]
           by_cases hbq : b = q₀; · rw [hbq, h2]
           exact hw.2.1 _ _ (fun hh => by rcases hNp b hh with h' | h'; exact hbp h'; exact hbq h')
         · by_cases hbq : b = q; · rw [hbq, h3]
           by_cases hbp : b = p₀; · rw [hbp, hw.1, h2, neg_zero]
           exact hw.2.1 _ _ (fun hh => by rcases hNq b hh with h' | h'; exact hbq h'; exact hbp h'))
      | (rw [memA] at hb; push Not at hb
         rw [hw.1]
         rcases (show b = p₀ ∨ b = q₀ by tauto) with h | h <;> rw [h]
         · by_cases hap : a = p; · rw [hap, h1, neg_zero]
           by_cases haq : a = q₀; · rw [haq, h2, neg_zero]
           rw [hw.2.1 _ _ (fun hh => by rcases hNp a hh with h' | h'; exact hap h'; exact haq h'),
             neg_zero]
         · by_cases haq : a = q; · rw [haq, h3, neg_zero]
           by_cases hap : a = p₀; · rw [hap, hw.1, h2, neg_zero, neg_zero]
           rw [hw.2.1 _ _ (fun hh => by rcases hNq a hh with h' | h'; exact haq h'; exact hap h'),
             neg_zero])
  refine ⟨?_, ?_⟩
  · apply sf_of_oriented hcs (P := fun u u' => (u' ≠ p₀ ∧ u' ≠ q₀) ∨ (u = p₀ ∧ u' = q₀)) _
      (fun u u' huu' => by
        by_cases h1 : u' ≠ p₀ ∧ u' ≠ q₀
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : u ≠ p₀ ∧ u ≠ q₀
          · exact Or.inr (Or.inl h2)
          · have h1' : u' = p₀ ∨ u' = q₀ := by tauto
            have h2' : u = p₀ ∨ u = q₀ := by tauto
            rcases h2' with hu | hu <;> rcases h1' with hu' | hu'
            · exact absurd (hu.trans hu'.symm) huu'
            · exact Or.inl (Or.inr ⟨hu, hu'⟩)
            · exact Or.inr (Or.inr ⟨hu', hu⟩)
            · exact absurd (hu.trans hu'.symm) huu')
    intro u u' κ huu' hκ w hw hP'
    obtain ⟨hres, hb1, hb2⟩ := res w _ hw
    rcases hP' with ⟨hu'p, hu'q⟩ | ⟨hu, hu'⟩
    · have hu'A : u' ∈ A := (memA u').mpr ⟨hu'p, hu'q⟩
      by_cases hup : u = p₀
      · -- u = p₀
        rw [load_eq, if_neg (fun h => h0 (h.trans hup).symm), if_neg (Ne.symm hu'q)] at hb2
        obtain ⟨hq0, hqp0⟩ := indep hc2 hc0' h20 hb2
        rw [load_eq, if_pos hup.symm, hw.1 p₀ q₀, hqp0, neg_zero, zero_smul, add_zero] at hb1
        obtain ⟨hcκ, ht⟩ := parallel hc1 hκ hb1
        by_cases hu'pp : u' = p
        · rw [hup, hu'pp]; exact ⟨e1, hcκ⟩
        · exfalso
          have hst := stress_congr hres (ℓ' := load p u' κ) (fun x => by
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              have hxu : x ≠ u := fun h => ((memA x).mp hx).1 (h.trans hup)
              by_cases hxp : x = p
              · rw [hxp] at hxu ⊢
                simp [load_eq, hxu, Ne.symm hu'pp, hw.1 p p₀, ht, hcκ, hpq]
              · by_cases hxq : x = q
                · rw [hxq] at hxu hxp ⊢
                  simp [load_eq, hxu, hxp, hw.1 q q₀, hq0]
                · simp [load_eq, hxu, hxp, hxq]
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem pA hx).symm, if_neg (ne_of_mem_of_not_mem hu'A hx).symm])
          obtain ⟨h1, h2⟩ := hH.1 p u' κ (Ne.symm hu'pp) hκ _ hst
          exact hp.proper p u' p₀ (hle _ _ h1) e1.symm hu'p (by rw [h2, ← hcp, hcκ])
      · by_cases huq : u = q₀
        · -- u = q₀
          rw [load_eq, if_neg (fun h => h0 (h.trans huq)), if_neg (Ne.symm hu'p)] at hb1
          obtain ⟨hp0, hpq0'⟩ := indep hc1 hc0 h10 hb1
          rw [load_eq, if_pos huq.symm, hw.1 q₀ p₀, hpq0', neg_zero, zero_smul, add_zero] at hb2
          obtain ⟨hcκ, ht⟩ := parallel hc2 hκ hb2
          by_cases hu'qq : u' = q
          · rw [huq, hu'qq]; exact ⟨e2, hcκ⟩
          · exfalso
            have hst := stress_congr hres (ℓ' := load q u' κ) (fun x => by
              by_cases hx : x ∈ A
              · rw [if_pos hx]
                have hxu : x ≠ u := fun h => ((memA x).mp hx).2 (h.trans huq)
                by_cases hxq : x = q
                · rw [hxq] at hxu ⊢
                  simp [load_eq, hxu, Ne.symm hu'qq, hw.1 q q₀, ht, hcκ, hpq.symm]
                · by_cases hxp : x = p
                  · rw [hxp] at hxu hxq ⊢
                    simp [load_eq, hxu, hxq, hw.1 p p₀, hp0]
                  · simp [load_eq, hxu, hxp, hxq]
              · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem qA hx).symm, if_neg (ne_of_mem_of_not_mem hu'A hx).symm])
            obtain ⟨h1, h2⟩ := hH.1 q u' κ (Ne.symm hu'qq) hκ _ hst
            exact hp.proper q u' q₀ (hle _ _ h1) e2.symm hu'q (by rw [h2, hcs q q₀, hcκ])
        · -- neither vertex is new
          rw [load_eq, if_neg (Ne.symm hup), if_neg (Ne.symm hu'p)] at hb1
          rw [load_eq, if_neg (Ne.symm huq), if_neg (Ne.symm hu'q)] at hb2
          obtain ⟨hp0, -⟩ := indep hc1 hc0 h10 hb1
          obtain ⟨hq0, -⟩ := indep hc2 hc0' h20 hb2
          have huA : u ∈ A := (memA u).mpr ⟨hup, huq⟩
          have := hH.1 u u' κ huu' hκ _ (stress_congr hres (fun x => by
            by_cases hx : x ∈ A
            · rw [if_pos hx, hw.1 p p₀, hp0, hw.1 q q₀, hq0]; simp
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem huA hx).symm, if_neg (ne_of_mem_of_not_mem hu'A hx).symm]))
          exact ⟨hle _ _ this.1, this.2⟩
    · -- u = p₀, u' = q₀
      rw [load_eq, if_pos hu.symm] at hb1
      rw [load_eq, if_neg (fun h : q₀ = u => h0 (h.trans hu).symm), if_pos hu'.symm] at hb2
      have lp : load u u' κ p = 0 := by
        rw [load_eq, if_neg (fun h : p = u => hpp (h.trans hu).symm),
          if_neg (fun h : p = u' => hqp (h.trans hu').symm)]
      have lq : load u u' κ q = 0 := by
        rw [load_eq, if_neg (fun h : q = u => hpq0 (h.trans hu).symm),
          if_neg (fun h : q = u' => hqq (h.trans hu').symm)]
      have htot := load_total hcs hres
      rw [sum_eq_add_of_mem p q (mem_univ _) (mem_univ _) hpq (fun c _ hc => by
        by_cases hcA : c ∈ A
        · have hc1' : c ≠ u := fun h => ((memA c).mp hcA).1 (h.trans hu)
          have hc2' : c ≠ u' := fun h => ((memA c).mp hcA).2 (h.trans hu')
          rw [if_pos hcA, load_eq, if_neg hc1', if_neg hc2', if_neg hc.1, if_neg hc.2]; simp
        · rw [if_neg hcA])] at htot
      simp only [pA, qA, lp, lq, hpq, hpq.symm, ↓reduceIte, zero_sub, sub_zero] at htot
      have htot' : w p₀ p • fv (col p₀ p) + w q₀ q • fv (col q₀ q) = 0 := by
        rw [hw.1 p₀ p, hw.1 q₀ q, neg_smul, neg_smul]
        simpa using htot
      have hp0 : w p₀ p = 0 := by
        by_cases hc12 : col p₀ p = col q₀ q
        · rw [← hc12] at htot'
          have hst := stress_congr hres (ℓ' := fun x => w p₀ p • load p q (col p₀ p) x) (fun x => by
            have ht2 : w q₀ q = -w p₀ p := by
              have := smul_fv_eq_zero hc1 (by rw [add_smul]; exact htot'); linarith
            by_cases hx : x ∈ A
            · rw [if_pos hx]
              have hxu : x ≠ u := fun h => ((memA x).mp hx).1 (h.trans hu)
              have hxu' : x ≠ u' := fun h => ((memA x).mp hx).2 (h.trans hu')
              by_cases hxp : x = p
              · rw [hxp] at hxu hxu' ⊢
                simp [load_eq, hxu, hxu', hpq, hw.1 p p₀]
              · by_cases hxq : x = q
                · rw [hxq] at hxu hxu' hxp ⊢
                  simp [load_eq, hxu, hxu', hxp, hw.1 q q₀, ht2, ← hc12, hcs q q₀]
                · simp [load_eq, hxu, hxu', hxp, hxq]
            · rw [if_neg hx, load_eq, if_neg (ne_of_mem_of_not_mem pA hx).symm,
                if_neg (ne_of_mem_of_not_mem qA hx).symm, smul_zero])
          rcases hh_scaled hH hpq hc1 hst with h | ⟨h1, h2⟩
          · exact h
          · exact absurd (by rw [h2, hcp]) (hp.proper p q p₀ (hle _ _ h1) e1.symm hpq0.symm)
        · exact (indep hc1 hc2 hc12 htot').1
      rw [hp0, zero_smul, zero_add] at hb1
      obtain ⟨hcκ, -⟩ := parallel hc0 hκ hb1
      rw [hu, hu']; exact ⟨e0, hcκ⟩
  · intro w hw
    obtain ⟨hres, hb1, hb2⟩ := res w _ hw
    simp only [Pi.zero_apply] at hb1 hb2
    obtain ⟨hp0, hpq0'⟩ := indep hc1 hc0 h10 hb1
    obtain ⟨hq0, -⟩ := indep hc2 hc0' h20 hb2
    have h0' := hH.2 _ (stress_congr hres (fun x => by
      by_cases hx : x ∈ A
      · rw [if_pos hx, hw.1 p p₀, hp0, hw.1 q q₀, hq0]; simp
      · rw [if_neg hx]; rfl))
    exact hwz w 0 hw (fun x _ y _ => h0' x y) hp0 hpq0' hq0

end Queens
