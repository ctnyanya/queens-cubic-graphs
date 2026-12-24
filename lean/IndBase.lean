import Mathlib
import Core
import Dual
import Stress
import ThreeCyc
import GlueBase
import GlueCut
import GlueTri
import GlueSide

/-!
# Basic tools for the induction

* The easy direction of duality: a stress ⇒ every realization satisfies the corresponding alignment (`forced_of_stress`); so SF is equivalent to faithfulness as defined in the text.
* Queens-placement certificate: a point set aligned along the edges and with no extra alignments elsewhere ⇒ SF (`sf_of_place`). The exceptional blocks are checked in Lean with it.
* (H) passes to subgraphs (`hh_sub`) and only depends on the colours of edges (`hh_congr`, `p3_congr`).
* Theorem 1 in (H) form (`hh_of_T`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Easy direction of duality: a (u, v, k) stress ⇒ u and v are aligned in direction k in every realization. -/
theorem forced_of_stress {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    {w : V → V → ℚ} {u v : V} {k : ℕ} (huv : u ≠ v) (hw : IsStress G col w (load u v k))
    {P : V → ℚ × ℚ} (hP : Realizes G col P) : fval k (P u) = fval k (P v) := by
  -- pair the balance at each vertex with P and sum
  have hpair : ∀ x, (load u v k x).1 * (P x).1 + (load u v k x).2 * (P x).2 =
      ∑ y, w x y * fval (col x y) (P x) := by
    intro x
    rw [← hw.2.2 x]
    simp only [fval, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have hA : ∀ x y, w x y * fval (col x y) (P x) = w x y * fval (col x y) (P y) := by
    intro x y
    by_cases h : G.Adj x y
    · rw [hP x y h]
    · rw [hw.2.1 x y h, zero_mul, zero_mul]
  have hsym := anti_sum (M := ℚ) univ (g := fun x y => fval (col x y) (P x) + fval (col x y) (P y))
    hw.1 (fun x y => by rw [hcs x y, add_comm])
  have htot : ∑ x, ∑ y, w x y * fval (col x y) (P x) = 0 := by
    have e : ∑ x, ∑ y, w x y • (fval (col x y) (P x) + fval (col x y) (P y)) =
        2 * ∑ x, ∑ y, w x y * fval (col x y) (P x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [smul_eq_mul, mul_add, ← hA x y]; ring
    rw [e] at hsym
    linarith
  have hl : ∑ x, ((load u v k x).1 * (P x).1 + (load u v k x).2 * (P x).2) =
      fval k (P u) - fval k (P v) := by
    rw [sum_eq_add_of_mem u v (mem_univ _) (mem_univ _) huv (fun c _ hc => by
      simp [load, hc.1, hc.2])]
    simp [load, huv.symm, fval]; ring
  rw [Finset.sum_congr rfl (fun x _ => hpair x), htot] at hl
  linarith

/-- Faithful (as defined in the text) ⇒ SF. -/
theorem sf_of_faithful {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    (hF : Faithful G col) : SF G col :=
  fun u v k huv hk w hw => hF u v k huv hk (fun _ hP => forced_of_stress hcs huv hw hP)

/-- SF ⇒ faithful (as defined in the text). -/
theorem faithful_of_sf {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    (hS : SF G col) : Faithful G col := by
  intro u v k huv hk hforced
  obtain ⟨w, hw⟩ := stress_of_forced G col hcs u v huv k hforced
  exact hS u v k huv hk w hw

/-- A vertex with nonzero load has at least one edge. -/
theorem adj_of_load {G : SimpleGraph V} {col : V → V → ℕ} {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hw : IsStress G col w ℓ) {x : V} (hx : ℓ x ≠ 0) : ∃ y, G.Adj x y := by
  by_contra h
  push Not at h
  apply hx
  rw [← bal_vec hw x]
  exact sum_eq_zero (fun y _ => by rw [hw.2.1 x y (h y), zero_smul])

/-- A queens-placement certificate ⇒ SF. -/
theorem sf_of_place {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    {P : V → ℚ × ℚ} (hP : Realizes G col P)
    (hsep : ∀ u v, u ≠ v → (∃ y, G.Adj u y) → (∃ y, G.Adj v y) →
      ∀ k ∈ ({1,2,3,4} : Finset ℕ), fval k (P u) = fval k (P v) → G.Adj u v ∧ col u v = k) :
    SF G col := by
  intro u v k huv hk w hw
  have hu := adj_of_load hw (ℓ := load u v k) (x := u) (by
    rw [load_eq, if_pos rfl]; exact fv_ne_zero hk)
  have hv := adj_of_load hw (ℓ := load u v k) (x := v) (by
    rw [load_eq, if_neg huv.symm, if_pos rfl]; exact neg_ne_zero.mpr (fv_ne_zero hk))
  exact hsep u v huv hu hv k hk (forced_of_stress hcs huv hw hP)

/-- (H) passes to subgraphs (fewer edges). -/
theorem hh_sub {G H : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    (hle : ∀ x y, H.Adj x y → G.Adj x y) (hH : HH G col) : HH H col := by
  refine ⟨fun u v k huv hk w hw => ?_, fun w hw => hH.2 w (stress_mono hle hw)⟩
  obtain ⟨_, hc, hes⟩ := hh_unique hH hcs huv hk (stress_mono hle hw)
  refine ⟨?_, hc⟩
  by_contra h
  have := hes u v
  rw [hw.2.1 u v h] at this
  simp [es] at this

/-- Only the colours of edges matter: SF. -/
theorem sf_congr {G : SimpleGraph V} {col col' : V → V → ℕ}
    (h : ∀ x y, G.Adj x y → col x y = col' x y) (hS : SF G col) : SF G col' := by
  intro u v k huv hk w hw
  have hw' := stress_col (col' := col) (fun x y hne => by
    by_contra hc; exact hne (hw.2.1 x y (fun ha => hc (h x y ha)))) hw
  obtain ⟨hadj, hc⟩ := hS u v k huv hk w hw'
  exact ⟨hadj, (h u v hadj).symm.trans hc⟩

/-- Only the colours of edges matter: (H). -/
theorem hh_congr {G : SimpleGraph V} {col col' : V → V → ℕ}
    (h : ∀ x y, G.Adj x y → col x y = col' x y) (hH : HH G col) : HH G col' := by
  refine ⟨sf_congr h hH.1, fun w hw => hH.2 w ?_⟩
  exact stress_col (fun x y hne => by
    by_contra hc; exact hne (hw.2.1 x y (fun ha => hc (h x y ha)))) hw

/-- Only the colours of edges matter: (P3). -/
theorem p3_congr {S : SimpleGraph V} {col col' : V → V → ℕ} {a₁ a₂ : V} {k₁ k₂ : ℕ}
    (h : ∀ x y, S.Adj x y → col x y = col' x y) (hP : P3 S col a₁ a₂ k₁ k₂) :
    P3 S col' a₁ a₂ k₁ k₂ := by
  intro u hu1 hu2 κ hκ γ₁ γ₂ hγ w hw
  exact hP u hu1 hu2 κ hκ γ₁ γ₂ hγ w (stress_col (fun x y hne => by
    by_contra hc; exact hne (hw.2.1 x y (fun ha => hc (h x y ha)))) hw)

/-- Only the colours of edges matter: proper colouring. -/
theorem proper_congr {G : SimpleGraph V} {col col' : V → V → ℕ}
    (h : ∀ x y, G.Adj x y → col x y = col' x y) (hs : ∀ x y, col' x y = col' y x)
    (hp : ProperCol G col) : ProperCol G col' :=
  ⟨hs, fun x y hxy => h x y hxy ▸ hp.range x y hxy,
    fun x y z hy hz hyz => by rw [← h x y hy, ← h x z hz]; exact hp.proper x y z hy hz hyz⟩

/-- Theorem 2.4 in (H) form. -/
theorem hh_of_T {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → ℕ} (hc : Cubic G)
    (hp : ProperCol G col) (h3 : ThreeConn G) (hT : PropT G col) : HH G col := by
  obtain ⟨hF, hS⟩ := faithful_of_T hc hp h3 hT
  exact ⟨sf_of_faithful hp.symm hF, hS⟩

/-- Theorem 1 in (H) form: a 3-connected cubic graph with at least 20 vertices has a proper colouring satisfying (H). -/
theorem hh_of_large {G : SimpleGraph V} [DecidableRel G.Adj] (hc : Cubic G) (h3 : ThreeConn G)
    (hn : 20 ≤ Fintype.card V) : ∃ col : V → V → ℕ, ProperCol G col ∧ HH G col := by
  obtain ⟨col, hp, hT⟩ := colT_of_large hc h3 hn
  exact ⟨col, hp, hh_of_T hc hp h3 hT⟩

end Queens
