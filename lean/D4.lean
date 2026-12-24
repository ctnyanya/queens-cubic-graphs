import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueCut
import IndBase

/-!
# The colour symmetry D₄

The three linear maps (x, y) ↦ (−y, x), (x, y) ↦ (x, −y), (x, y) ↦ (x + y, x − y) permute the four directions
(up to nonzero multiples), giving the colour permutations (12)(34), (34), (13)(24). Applying these permutations (and their compositions) to a whole side
preserves proper colourings, (H) and (P3) (`D4.hh`, `D4.p3`). D₄ is transitive on colours (`col_trans`) and on ordered colour pairs of the same type
(`pair_trans`; type: both colours axis {1,2} or both diagonal {3,4} is the same class, otherwise mixed).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

def gR : ℕ → ℕ | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | n => n
def gS : ℕ → ℕ | 3 => 4 | 4 => 3 | n => n
def gT : ℕ → ℕ | 1 => 3 | 3 => 1 | 2 => 4 | 4 => 2 | n => n

/-- The linear map (x, y) ↦ (a x + b y, c x + d y). -/
def lin (a b c d : ℚ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  (a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ).prod
    (c • LinearMap.fst ℚ ℚ ℚ + d • LinearMap.snd ℚ ℚ ℚ)

theorem lin_apply (a b c d : ℚ) (p : ℚ × ℚ) :
    lin a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := by
  simp [lin]

/-- A generator: a colour permutation g (an involution) and a linear map M sending f_k to a nonzero multiple cf k of f_{g k}. -/
structure Gen (g : ℕ → ℕ) (M : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (cf : ℕ → ℚ) : Prop where
  mem : ∀ k ∈ ({1,2,3,4} : Finset ℕ), g k ∈ ({1,2,3,4} : Finset ℕ)
  inv : ∀ k ∈ ({1,2,3,4} : Finset ℕ), g (g k) = k
  ne : ∀ k ∈ ({1,2,3,4} : Finset ℕ), cf k ≠ 0
  map : ∀ k ∈ ({1,2,3,4} : Finset ℕ), M (fv k) = cf k • fv (g k)

def cfR (k : ℕ) : ℚ := if k = 2 ∨ k = 3 then -1 else 1
def cfS (k : ℕ) : ℚ := if k = 2 then -1 else 1
def cfT (k : ℕ) : ℚ := if k = 3 ∨ k = 4 then 2 else 1

theorem genR : Gen gR (lin 0 (-1) 1 0) cfR := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;> simp only [mem_insert, mem_singleton] at hk <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    simp [gR, cfR, lin_apply, fv, fx, fy, Prod.ext_iff]

theorem genS : Gen gS (lin 1 0 0 (-1)) cfS := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;> simp only [mem_insert, mem_singleton] at hk <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    simp [gS, cfS, lin_apply, fv, fx, fy, Prod.ext_iff]

theorem genT : Gen gT (lin 1 1 1 (-1)) cfT := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;> simp only [mem_insert, mem_singleton] at hk <;>
    rcases hk with rfl | rfl | rfl | rfl <;>
    simp [gT, cfT, lin_apply, fv, fx, fy, Prod.ext_iff] <;> norm_num

section tr
variable {G : SimpleGraph V} {col : V → V → ℕ} {g : ℕ → ℕ} {M : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ}
  {cf : ℕ → ℚ}

/-- The linear map M turns a stress into a stress for the colouring g ∘ col. -/
theorem stress_tr (hgen : Gen g M cf) (hcs : ∀ x y, col x y = col y x)
    (hr : ∀ x y, G.Adj x y → col x y ∈ ({1,2,3,4} : Finset ℕ)) {w : V → V → ℚ}
    {ℓ : V → ℚ × ℚ} (hw : IsStress G col w ℓ) :
    IsStress G (fun x y => g (col x y)) (fun x y => cf (col x y) * w x y) (fun x => M (ℓ x)) := by
  refine mk_stress (fun x y => ?_) (fun x y h => ?_) (fun x => ?_)
  · rw [hcs x y, hw.1 x y]; ring
  · rw [hw.2.1 x y h, mul_zero]
  · rw [← bal_vec hw x, map_sum]
    refine sum_congr rfl (fun y _ => ?_)
    by_cases h : G.Adj x y
    · rw [map_smul, hgen.map _ (hr x y h), smul_smul, mul_comm]
    · rw [hw.2.1 x y h, mul_zero, zero_smul, zero_smul, map_zero]

theorem proper_tr (hgen : Gen g M cf) (hp : ProperCol G col) :
    ProperCol G (fun x y => g (col x y)) :=
  ⟨fun x y => by rw [hp.symm], fun x y h => hgen.mem _ (hp.range x y h),
    fun x y z hy hz hyz e => hp.proper x y z hy hz hyz (by
      have := congrArg g e
      rwa [hgen.inv _ (hp.range x y hy), hgen.inv _ (hp.range x z hz)] at this)⟩

/-- After two transformations the colouring is col again. -/
theorem stress_back (hgen : Gen g M cf) (hp : ProperCol G col) {w : V → V → ℚ}
    {ℓ : V → ℚ × ℚ} (hw : IsStress G (fun x y => g (col x y)) w ℓ) :
    IsStress G col (fun x y => cf (g (col x y)) * w x y) (fun x => M (ℓ x)) := by
  have hp' := proper_tr hgen hp
  have h2 := stress_tr hgen hp'.symm hp'.range hw
  refine stress_col (fun x y hne => ?_) h2
  have hadj : G.Adj x y := by
    by_contra h; exact hne (by beta_reduce; rw [hw.2.1 x y h, mul_zero])
  exact (hgen.inv _ (hp.range x y hadj)).symm

theorem hh_tr (hgen : Gen g M cf) (hp : ProperCol G col) (hH : HH G col) :
    HH G (fun x y => g (col x y)) := by
  refine ⟨fun u v k huv hk w hw => ?_, fun w hw => ?_⟩
  · have h3 := stress_back hgen hp hw
    have hl : ∀ x, M (load u v k x) = cf k • load u v (g k) x := by
      intro x
      rw [load_eq, load_eq]
      by_cases hxu : x = u
      · rw [if_pos hxu, if_pos hxu, hgen.map k hk]
      · rw [if_neg hxu, if_neg hxu]
        by_cases hxv : x = v
        · rw [if_pos hxv, if_pos hxv, map_neg, hgen.map k hk, smul_neg]
        · rw [if_neg hxv, if_neg hxv, map_zero, smul_zero]
    rcases hh_scaled hH huv (hgen.mem k hk) (stress_congr h3 hl) with h | ⟨h1, h2⟩
    · exact absurd h (hgen.ne k hk)
    · refine ⟨h1, ?_⟩
      simp only; rw [h2, hgen.inv k hk]
  · have h3 := stress_back hgen hp hw
    have h0 := hH.2 _ (stress_congr h3 (fun x => by simp))
    intro x y
    by_cases hadj : G.Adj x y
    · have := h0 x y
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (hgen.ne _ (hgen.mem _ (hp.range x y hadj)))
      · exact h
    · exact hw.2.1 x y hadj

theorem p3_tr (hgen : Gen g M cf) {S : SimpleGraph V} (hp : ProperCol S col) {a₁ a₂ : V}
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (hk₂ : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    (hP : P3 S col a₁ a₂ k₁ k₂) : P3 S (fun x y => g (col x y)) a₁ a₂ (g k₁) (g k₂) := by
  intro u hu1 hu2 κ hκ γ₁ γ₂ hγ w hw
  have h3 := stress_back hgen hp hw
  have hc := hgen.ne κ hκ
  have m1 := hgen.mem k₁ hk₁
  have m2 := hgen.mem k₂ hk₂
  apply hP u hu1 hu2 (g κ) (hgen.mem κ hκ) (γ₁ * cf (g k₁) / cf κ) (γ₂ * cf (g k₂) / cf κ) ?_
    (fun x y => (cf κ)⁻¹ * (cf (g (col x y)) * w x y))
  · refine stress_congr (stress_smul (cf κ)⁻¹ h3) (fun x => ?_)
    by_cases hxu : x = u
    · simp only [if_pos hxu, map_neg, hgen.map κ hκ, smul_neg, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    · simp only [if_neg hxu]
      by_cases hx1 : x = a₁
      · simp only [if_pos hx1, map_smul, hgen.map _ m1, hgen.inv k₁ hk₁, smul_smul]
        congr 1; field_simp
      · simp only [if_neg hx1]
        by_cases hx2 : x = a₂
        · simp only [if_pos hx2, map_smul, hgen.map _ m2, hgen.inv k₂ hk₂, smul_smul]
          congr 1; field_simp
        · simp only [if_neg hx2, map_zero, smul_zero]
  · have := congrArg M hγ
    rw [map_add, map_smul, map_smul, hgen.map _ m1, hgen.map _ m2, hgen.map κ hκ,
      hgen.inv k₁ hk₁, hgen.inv k₂ hk₂, smul_smul, smul_smul] at this
    have e := congrArg (fun p => (cf κ)⁻¹ • p) this
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul] at e
    rw [← e]; congr 2 <;> field_simp

end tr

/-- D₄: colour permutations obtained by composing the three generators (on the left). -/
inductive D4 : (ℕ → ℕ) → Prop
  | id : D4 id
  | R {σ : ℕ → ℕ} : D4 σ → D4 (gR ∘ σ)
  | S {σ : ℕ → ℕ} : D4 σ → D4 (gS ∘ σ)
  | T {σ : ℕ → ℕ} : D4 σ → D4 (gT ∘ σ)

section d4
variable {G : SimpleGraph V} {col : V → V → ℕ}

theorem D4.mem {σ : ℕ → ℕ} (hσ : D4 σ) {k : ℕ} (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    σ k ∈ ({1,2,3,4} : Finset ℕ) := by
  induction hσ with
  | id => exact hk
  | R _ ih => exact genR.mem _ ih
  | S _ ih => exact genS.mem _ ih
  | T _ ih => exact genT.mem _ ih

theorem D4.inj {σ : ℕ → ℕ} (hσ : D4 σ) {k k' : ℕ} (hk : k ∈ ({1,2,3,4} : Finset ℕ))
    (hk' : k' ∈ ({1,2,3,4} : Finset ℕ)) (h : σ k = σ k') : k = k' := by
  induction hσ with
  | id => exact h
  | R hσ ih =>
    apply ih
    have := congrArg gR h
    simp only [Function.comp] at this
    rwa [genR.inv _ (hσ.mem hk), genR.inv _ (hσ.mem hk')] at this
  | S hσ ih =>
    apply ih
    have := congrArg gS h
    simp only [Function.comp] at this
    rwa [genS.inv _ (hσ.mem hk), genS.inv _ (hσ.mem hk')] at this
  | T hσ ih =>
    apply ih
    have := congrArg gT h
    simp only [Function.comp] at this
    rwa [genT.inv _ (hσ.mem hk), genT.inv _ (hσ.mem hk')] at this

theorem D4.proper {σ : ℕ → ℕ} (hσ : D4 σ) (hp : ProperCol G col) :
    ProperCol G (fun x y => σ (col x y)) := by
  induction hσ with
  | id => exact hp
  | @R σ' _ ih => exact proper_tr (col := fun x y => σ' (col x y)) genR ih
  | @S σ' _ ih => exact proper_tr (col := fun x y => σ' (col x y)) genS ih
  | @T σ' _ ih => exact proper_tr (col := fun x y => σ' (col x y)) genT ih

theorem D4.hh {σ : ℕ → ℕ} (hσ : D4 σ) (hp : ProperCol G col) (hH : HH G col) :
    HH G (fun x y => σ (col x y)) := by
  induction hσ with
  | id => exact hH
  | @R σ' hσ ih => exact hh_tr (col := fun x y => σ' (col x y)) genR (hσ.proper hp) ih
  | @S σ' hσ ih => exact hh_tr (col := fun x y => σ' (col x y)) genS (hσ.proper hp) ih
  | @T σ' hσ ih => exact hh_tr (col := fun x y => σ' (col x y)) genT (hσ.proper hp) ih

theorem D4.p3 {σ : ℕ → ℕ} (hσ : D4 σ) {S : SimpleGraph V} (hp : ProperCol S col) {a₁ a₂ : V}
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (hk₂ : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    (hP : P3 S col a₁ a₂ k₁ k₂) : P3 S (fun x y => σ (col x y)) a₁ a₂ (σ k₁) (σ k₂) := by
  induction hσ with
  | id => exact hP
  | @R σ' hσ ih => exact p3_tr (col := fun x y => σ' (col x y)) genR (hσ.proper hp) (hσ.mem hk₁) (hσ.mem hk₂) ih
  | @S σ' hσ ih => exact p3_tr (col := fun x y => σ' (col x y)) genS (hσ.proper hp) (hσ.mem hk₁) (hσ.mem hk₂) ih
  | @T σ' hσ ih => exact p3_tr (col := fun x y => σ' (col x y)) genT (hσ.proper hp) (hσ.mem hk₁) (hσ.mem hk₂) ih

end d4

/-- The eight elements of D₄. -/
def elt : Fin 8 → ℕ → ℕ
  | 0 => id
  | 1 => gS ∘ id
  | 2 => gR ∘ (gS ∘ id)
  | 3 => gR ∘ id
  | 4 => gT ∘ id
  | 5 => gT ∘ (gR ∘ id)
  | 6 => gT ∘ (gS ∘ id)
  | 7 => gS ∘ (gT ∘ id)

theorem elt_d4 (i : Fin 8) : D4 (elt i) := by
  fin_cases i
  · exact D4.id
  · exact D4.S D4.id
  · exact D4.R (D4.S D4.id)
  · exact D4.R D4.id
  · exact D4.T D4.id
  · exact D4.T (D4.R D4.id)
  · exact D4.T (D4.S D4.id)
  · exact D4.S (D4.T D4.id)

theorem col_trans_fin : ∀ f ∈ [1,2,3,4], ∀ c ∈ [1,2,3,4], ∃ i : Fin 8, elt i f = c := by decide

theorem pair_trans_fin : ∀ f₁ ∈ [1,2,3,4], ∀ f₂ ∈ [1,2,3,4], ∀ c₁ ∈ [1,2,3,4], ∀ c₂ ∈ [1,2,3,4],
    f₁ ≠ f₂ → c₁ ≠ c₂ → ((f₁ ≤ 2 ↔ f₂ ≤ 2) ↔ (c₁ ≤ 2 ↔ c₂ ≤ 2)) →
    ∃ i : Fin 8, elt i f₁ = c₁ ∧ elt i f₂ = c₂ := by decide

/-- D₄ is transitive on colours. -/
theorem col_trans {f c : ℕ} (hf : f ∈ ({1,2,3,4} : Finset ℕ)) (hc : c ∈ ({1,2,3,4} : Finset ℕ)) :
    ∃ σ, D4 σ ∧ σ f = c := by
  obtain ⟨i, hi⟩ := col_trans_fin f (by simp at hf ⊢; omega) c (by simp at hc ⊢; omega)
  exact ⟨elt i, elt_d4 i, hi⟩

/-- D₄ is transitive on ordered colour pairs of the same type. -/
theorem pair_trans {f₁ f₂ c₁ c₂ : ℕ} (hf₁ : f₁ ∈ ({1,2,3,4} : Finset ℕ))
    (hf₂ : f₂ ∈ ({1,2,3,4} : Finset ℕ)) (hc₁ : c₁ ∈ ({1,2,3,4} : Finset ℕ))
    (hc₂ : c₂ ∈ ({1,2,3,4} : Finset ℕ)) (hf : f₁ ≠ f₂) (hc : c₁ ≠ c₂)
    (ht : (f₁ ≤ 2 ↔ f₂ ≤ 2) ↔ (c₁ ≤ 2 ↔ c₂ ≤ 2)) :
    ∃ σ, D4 σ ∧ σ f₁ = c₁ ∧ σ f₂ = c₂ := by
  obtain ⟨i, hi⟩ := pair_trans_fin f₁ (by simp at hf₁ ⊢; omega) f₂ (by simp at hf₂ ⊢; omega)
    c₁ (by simp at hc₁ ⊢; omega) c₂ (by simp at hc₂ ⊢; omega) hf hc ht
  exact ⟨elt i, elt_d4 i, hi⟩

end Queens
