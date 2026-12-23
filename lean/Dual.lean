import Mathlib
import Core

/-!
# Duality: a forced alignment gives a stress (PROOF.md, Lemma 2.1)

A placement is P : V → ℚ × ℚ. The direction form of colour k is f_k(p) = fx k · p.1 + fy k · p.2.
Realization space: the two ends of every edge xy are aligned in the direction of its colour col x y.
If a linear form f_k(p_u) − f_k(p_v) vanishes on the whole realization space, there are antisymmetric
edge weights w whose resultant Σ_y w x y · f_{col x y} at every vertex x equals the load (f_k at u, −f_k at v, 0 elsewhere).
-/

open Finset

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value of the direction form f_k at the point p. -/
def fval (k : ℕ) (p : ℚ × ℚ) : ℚ := (fx k : ℚ) * p.1 + (fy k : ℚ) * p.2

variable (G : SimpleGraph V) [DecidableRel G.Adj] (col : V → V → ℕ)

/-- P lies in the realization space: the ends of every edge are aligned in the direction of its colour. -/
def Realizes (P : V → ℚ × ℚ) : Prop :=
  ∀ x y, G.Adj x y → fval (col x y) (P x) = fval (col x y) (P y)

/-- A stress: antisymmetric edge weights, zero off the edges, whose resultant at every vertex (as a pair of coefficients) equals the load. -/
def IsStress (w : V → V → ℚ) (ℓ : V → ℚ × ℚ) : Prop :=
  (∀ x y, w x y = - w y x) ∧ (∀ x y, ¬ G.Adj x y → w x y = 0) ∧
  ∀ x, ((∑ y, w x y * (fx (col x y) : ℚ)), (∑ y, w x y * (fy (col x y) : ℚ))) = ℓ x

/-- The loads of a (u, v, k) stress: f_k at u, −f_k at v. -/
def load (u v : V) (k : ℕ) (x : V) : ℚ × ℚ :=
  if x = u then ((fx k : ℚ), (fy k : ℚ)) else if x = v then (-(fx k : ℚ), -(fy k : ℚ)) else 0

/-- The constraint map: P ↦ (the constraint values on all ordered pairs). -/
def constraintMap : (V → ℚ × ℚ) →ₗ[ℚ] (V × V → ℚ) where
  toFun P e := if G.Adj e.1 e.2 then fval (col e.1 e.2) (P e.1) - fval (col e.1 e.2) (P e.2) else 0
  map_add' P Q := by
    ext e; simp only [fval, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> ring
  map_smul' c P := by
    ext e
    simp only [fval, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The linear form P ↦ f_k(p_u) − f_k(p_v). -/
def alignForm (u v : V) (k : ℕ) : Module.Dual ℚ (V → ℚ × ℚ) where
  toFun P := fval k (P u) - fval k (P v)
  map_add' P Q := by simp only [fval, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
  map_smul' c P := by
    simp only [fval, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

lemma fval_zero (k : ℕ) : fval k 0 = 0 := by simp [fval]

/-- Lemma 2.1 (the direction needed): if f_k(p_u) = f_k(p_v) on the whole realization space, there is a (u, v, k) stress. -/
theorem stress_of_forced (hsymm : ∀ x y, col x y = col y x) (u v : V) (huv : u ≠ v) (k : ℕ)
    (h : ∀ P, Realizes G col P → fval k (P u) = fval k (P v)) :
    ∃ w, IsStress G col w (load u v k) := by
  have hmem : alignForm u v k ∈ (LinearMap.ker (constraintMap G col)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro P hP
    have hR : Realizes G col P := by
      intro x y hxy
      have := congrFun (LinearMap.mem_ker.mp hP) (x, y)
      simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, hxy, ite_true, Pi.zero_apply] at this
      linarith
    simp [alignForm, h P hR]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  set a : V × V → ℚ := fun e => ψ (Pi.single e 1) with ha
  have hψeval : ∀ g : V × V → ℚ, ψ g = ∑ e, g e * a e := by
    intro g
    have hg : g = ∑ e, g e • Pi.single e (1:ℚ) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    simp [map_sum, map_smul, ha]
  have key : ∀ (x : V) (q : ℚ × ℚ), alignForm u v k (Pi.single x q) =
      ∑ y, (if G.Adj x y then a (x, y) - a (y, x) else 0) * fval (col x y) q := by
    intro x q
    have h1 : alignForm u v k (Pi.single x q) = ψ (constraintMap G col (Pi.single x q)) := by
      rw [← hψ]; rfl
    rw [h1, hψeval, Fintype.sum_prod_type]
    simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit : ∀ y z : V, (if G.Adj y z then fval (col y z) ((Pi.single x q : V → ℚ × ℚ) y) -
        fval (col y z) ((Pi.single x q : V → ℚ × ℚ) z) else 0) * a (y, z) =
        (if y = x ∧ G.Adj x z then fval (col x z) q * a (x, z) else 0) -
        (if z = x ∧ G.Adj y x then fval (col y x) q * a (y, x) else 0) := by
      intro y z
      by_cases hyz : G.Adj y z
      · by_cases hy : y = x
        · subst hy
          have hz : z ≠ y := (G.ne_of_adj hyz).symm
          simp [hyz, hz, Pi.single_apply, fval_zero]
        · by_cases hz : z = x
          · subst hz; simp [hyz, hy, Pi.single_apply, fval_zero]
          · simp [hyz, hy, hz, Pi.single_apply, fval_zero]
      · have n1 : ¬ (y = x ∧ G.Adj x z) := by rintro ⟨rfl, h'⟩; exact hyz h'
        have n2 : ¬ (z = x ∧ G.Adj y x) := by rintro ⟨rfl, h'⟩; exact hyz h'
        simp only [hyz, n1, n2, ↓reduceIte]; simp
    simp only [hsplit, Finset.sum_sub_distrib]
    have s1 : ∑ y, ∑ z, (if y = x ∧ G.Adj x z then fval (col x z) q * a (x, z) else 0) =
        ∑ z, (if G.Adj x z then fval (col x z) q * a (x, z) else 0) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    have s2 : ∑ y, ∑ z, (if z = x ∧ G.Adj y x then fval (col y x) q * a (y, x) else 0) =
        ∑ y, (if G.Adj y x then fval (col y x) q * a (y, x) else 0) := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    rw [s1, s2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hxy : G.Adj x y
    · simp only [hxy, hxy.symm, ↓reduceIte, hsymm y x]; ring
    · have : ¬ G.Adj y x := fun h' => hxy h'.symm
      simp only [hxy, this, ↓reduceIte]; ring
  refine ⟨fun x y => if G.Adj x y then a (x, y) - a (y, x) else 0, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxy : G.Adj x y
    · dsimp only; simp only [hxy, hxy.symm, ↓reduceIte]; ring
    · have : ¬ G.Adj y x := fun h' => hxy h'.symm
      dsimp only; simp only [hxy, this, ↓reduceIte]; ring
  · intro x y hxy; simp [hxy]
  · intro x
    have hA : ∀ q : ℚ × ℚ, alignForm u v k (Pi.single x q) =
        (if x = u then fval k q else 0) - (if x = v then fval k q else 0) := by
      intro q
      simp only [alignForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hxu : x = u
      · subst hxu; simp [huv, Ne.symm huv, fval_zero]
      · by_cases hxv : x = v
        · subst hxv; simp [hxu, Ne.symm hxu, fval_zero]
        · simp [hxu, hxv, Ne.symm hxu, Ne.symm hxv, fval_zero]
    have e1 := (hA (1, 0)).symm.trans (key x (1, 0))
    have e2 := (hA (0, 1)).symm.trans (key x (0, 1))
    simp only [fval, mul_one, mul_zero, add_zero, zero_add] at e1 e2
    have hl : load u v k x = ((if x = u then (fx k : ℚ) else 0) - (if x = v then (fx k : ℚ) else 0),
        (if x = u then (fy k : ℚ) else 0) - (if x = v then (fy k : ℚ) else 0)) := by
      simp only [load]
      by_cases hxu : x = u
      · subst hxu; simp [huv]
      · by_cases hxv : x = v
        · subst hxv; simp [hxu]
        · simp [hxu, hxv]; rfl
    rw [hl, e1, e2]

end Queens
