import Mathlib
import Core
import Dual
import Stress

/-!
# Faithful ⇒ queens (PROOF.md, Lemma 1.1)

Take a generic rational point of the realization space, avoiding finitely many bad alignments, then clear denominators.
-/

open Finset

namespace Queens

/-- Finitely many linear forms, none identically zero on a subspace, are simultaneously nonzero at some point of it. -/
theorem avoid {M : Type*} [AddCommGroup M] [Module ℚ M] (L : Submodule ℚ M) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (φ : ι → M →ₗ[ℚ] ℚ) (h : ∀ i ∈ s, ∃ x ∈ L, φ i x ≠ 0) :
    ∃ x ∈ L, ∀ i ∈ s, φ i x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, L.zero_mem, by simp⟩
  | insert j s hj ih =>
    obtain ⟨x, hxL, hx⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨y, hyL, hy⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert j s).image (fun i => -(φ i x) / (φ i y)))
    refine ⟨x + t • y, L.add_mem hxL (L.smul_mem t hyL), fun i hi => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hiy : φ i y = 0
    · have his : i ∈ s := by
        rcases Finset.mem_insert.mp hi with rfl | h'
        · exact absurd hiy hy
        · exact h'
      rw [hiy, mul_zero, add_zero]; exact hx i his
    · intro h0
      apply ht
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      field_simp
      linarith

/-- Two lattice points share a column, a row or a diagonal (the queens attack each other, ignoring blocking). -/
def Attack (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2

/-- Three lattice points lie on one column, row or diagonal. -/
def OnOneLine (p q s : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ p.1 = s.1) ∨ (p.2 = q.2 ∧ p.2 = s.2) ∨
  (p.1 + p.2 = q.1 + q.2 ∧ p.1 + p.2 = s.1 + s.2) ∨ (p.1 - p.2 = q.1 - q.2 ∧ p.1 - p.2 = s.1 - s.2)

/-- The value of a lattice point in direction k. -/
def lval (k : ℕ) (p : ℤ × ℤ) : ℤ := fx k * p.1 + fy k * p.2

theorem attack_iff (p q : ℤ × ℤ) :
    Attack p q ↔ ∃ k ∈ ({1,2,3,4} : Finset ℕ), lval k p = lval k q := by
  simp only [Attack, lval, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨1, by simp, by simp [fx, fy, h]⟩
    · exact ⟨2, by simp, by simp [fx, fy, h]⟩
    · exact ⟨3, by simp, by simp [fx, fy]; linarith⟩
    · exact ⟨4, by simp, by simp [fx, fy]; linarith⟩
  · rintro ⟨k, hk, h⟩
    rcases hk with rfl | rfl | rfl | rfl <;> simp [fx, fy] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem online_iff (p q s : ℤ × ℤ) :
    OnOneLine p q s ↔ ∃ k ∈ ({1,2,3,4} : Finset ℕ), lval k p = lval k q ∧ lval k p = lval k s := by
  simp only [OnOneLine, lval, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨1, by simp, by simp [fx, fy]; exact h⟩
    · exact ⟨2, by simp, by simp [fx, fy]; exact h⟩
    · exact ⟨3, by simp, by simp [fx, fy]; constructor <;> linarith [h.1, h.2]⟩
    · exact ⟨4, by simp, by simp [fx, fy]; constructor <;> linarith [h.1, h.2]⟩
  · rintro ⟨k, hk, h1, h2⟩
    rcases hk with rfl | rfl | rfl | rfl <;> simp [fx, fy] at h1 h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

theorem int_of_den_dvd (q : ℚ) (D : ℕ) (h : q.den ∣ D) : ∃ n : ℤ, (D : ℚ) * q = n := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q]; ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {col : V → V → ℕ}

/-- Lemma 1.1: a faithful colouring gives queens with integer coordinates: adjacent ⟺ attacking, and no three queens on one line. -/
theorem queens_of_faithful (hp : ProperCol G col) (hF : Faithful G col) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧
      (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) := by
  classical
  set L := LinearMap.ker (constraintMap G col) with hL
  have memL : ∀ P, P ∈ L ↔ Realizes G col P := by
    intro P
    constructor
    · intro hP x y hxy
      have := congrFun (LinearMap.mem_ker.mp hP) (x, y)
      simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, hxy, ite_true,
        Pi.zero_apply] at this
      linarith
    · intro hP
      apply LinearMap.mem_ker.mpr
      funext e
      simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · rw [hP _ _ h, sub_self]
      · rfl
  -- bad triples
  let bad : Finset (V × V × ℕ) := (Finset.univ ×ˢ Finset.univ ×ˢ ({1,2,3,4} : Finset ℕ)).filter
    (fun t => t.1 ≠ t.2.1 ∧ ¬ (G.Adj t.1 t.2.1 ∧ col t.1 t.2.1 = t.2.2))
  obtain ⟨P, hPL, hP⟩ := avoid L bad (fun t => alignForm t.1 t.2.1 t.2.2) (by
    intro t ht
    simp only [bad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    by_contra hall
    push Not at hall
    apply ht.2.2
    apply hF _ _ _ ht.2.1 ht.1
    intro P hP
    have := hall P ((memL P).mpr hP)
    simp only [alignForm, LinearMap.coe_mk, AddHom.coe_mk] at this
    linarith)
  have hgood : ∀ u v k, u ≠ v → k ∈ ({1,2,3,4} : Finset ℕ) → fval k (P u) = fval k (P v) →
      G.Adj u v ∧ col u v = k := by
    intro u v k huv hk heq
    by_contra hn
    have hmem : (u, v, k) ∈ bad := by
      simp only [bad, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hk, huv, hn⟩
    apply hP _ hmem
    simp only [alignForm, LinearMap.coe_mk, AddHom.coe_mk]
    linarith
  have hR := (memL P).mp hPL
  -- common denominator
  let D : ℕ := ∏ v, ((P v).1.den * (P v).2.den)
  have hD : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ =>
      Nat.mul_ne_zero (P v).1.den_nz (P v).2.den_nz)
    exact_mod_cast this
  have hdv : ∀ v, (P v).1.den ∣ D ∧ (P v).2.den ∣ D := by
    intro v
    have h := Finset.dvd_prod_of_mem (fun v => (P v).1.den * (P v).2.den) (Finset.mem_univ v)
    exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩
  have hi1 : ∀ v, ∃ n : ℤ, (D : ℚ) * (P v).1 = n := fun v => int_of_den_dvd _ _ (hdv v).1
  have hi2 : ∀ v, ∃ n : ℤ, (D : ℚ) * (P v).2 = n := fun v => int_of_den_dvd _ _ (hdv v).2
  choose n1 hn1 using hi1
  choose n2 hn2 using hi2
  let Z : V → ℤ × ℤ := fun v => (n1 v, n2 v)
  have hlv : ∀ k x y, lval k (Z x) = lval k (Z y) ↔ fval k (P x) = fval k (P y) := by
    intro k x y
    have e : ∀ v, ((lval k (Z v) : ℤ) : ℚ) = D * fval k (P v) := by
      intro v
      simp only [lval, Z, fval]; push_cast; rw [← hn1 v, ← hn2 v]; ring
    constructor
    · intro h
      have := congrArg (fun z : ℤ => (z : ℚ)) h
      simp only [e] at this
      exact mul_left_cancel₀ hD this
    · intro h
      have : ((lval k (Z x) : ℤ) : ℚ) = ((lval k (Z y) : ℤ) : ℚ) := by rw [e, e, h]
      exact_mod_cast this
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro x y hxy
    by_contra hne
    have h1 := hgood x y 1 hne (by simp) ((hlv 1 x y).mp (by rw [hxy]))
    have h2 := hgood x y 2 hne (by simp) ((hlv 2 x y).mp (by rw [hxy]))
    rw [h1.2] at h2; exact absurd h2.2 (by decide)
  · intro x y hxy
    rw [attack_iff]
    constructor
    · rintro ⟨k, hk, h⟩
      exact (hgood x y k hxy hk ((hlv k x y).mp h)).1
    · intro hadj
      exact ⟨col x y, hp.range x y hadj, (hlv _ x y).mpr (hR x y hadj)⟩
  · intro x y z hxy hxz hyz hon
    rw [online_iff] at hon
    obtain ⟨k, hk, h1, h2⟩ := hon
    have a1 := hgood x y k hxy hk ((hlv k x y).mp h1)
    have a2 := hgood x z k hxz hk ((hlv k x z).mp h2)
    exact hp.proper x y z a1.1 a2.1 hyz (a1.2.trans a2.2.symm)

end Queens
