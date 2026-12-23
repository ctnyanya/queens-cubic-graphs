import Mathlib
import Core
import Stress

/-!
# Lemma A: the colouring of a cycle always exists, and its cycle ratio is not 1 (PROOF.md, Sections 3 and 4)

The vertices of the cycle are numbered by ZMod n: vertex i has third colour o i, and cycle edge i (from i to i+1) has colour c i.
Construction: the colour of edge i is determined by the nearest transition edge ahead of it. A transition edge gets the rule colour;
any other edge gets the other colour in the class of the next edge's colour (`flipC`). We prove that these colours are always valid
and proper, and that the exponent of 2 in the cycle ratio equals the number of axis blocks (≥ 1), so the ratio is not 1.
-/

open Finset

namespace Queens

/-- The other colour of the same class: 1 ↔ 2, 3 ↔ 4. -/
def flipC (c : ℕ) : ℕ := if c ≤ 2 then 3 - c else 7 - c

theorem flip_facts : ∀ c ∈ [1,2,3,4], flipC c ∈ [1,2,3,4] ∧ isA (flipC c) = isA c ∧
    flipC c ≠ c ∧ flipC (flipC c) = c := by decide

theorem rule_facts : ∀ o ∈ [1,2,3,4], ∀ o' ∈ [1,2,3,4], isA o ≠ isA o' →
    ruleColor o o' ∈ [1,2,3,4] ∧ isA (ruleColor o o') = !isA o ∧ ruleColor o o' ≠ o' := by decide

section seq

variable {n : ℕ} [NeZero n] (o : ZMod n → ℕ)

/-- Edge i is a transition: its ends have third colours of different classes. -/
def Trans (i : ZMod n) : Prop := isA (o i) ≠ isA (o (i + 1))

instance (i : ZMod n) : Decidable (Trans o i) := by unfold Trans; infer_instance

/-- If the third colours include both classes, there is an axis→diagonal transition. -/
theorem exists_ab (hA : ∃ i, isA (o i) = true) (hD : ∃ i, isA (o i) = false) :
    ∃ t, isA (o t) = true ∧ isA (o (t + 1)) = false := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hD
  have hall : ∀ k : ℕ, isA (o (i + k)) = true := by
    intro k
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      have := h _ ih
      simp only [ne_eq, Bool.not_eq_false] at this
      push_cast; rwa [← add_assoc]
  have e : i + (((j - i).val : ℕ) : ZMod n) = j := by rw [ZMod.natCast_zmod_val]; ring
  have := hall (j - i).val
  rw [e, hj] at this
  exact absurd this (by decide)

theorem exists_trans (hA : ∃ i, isA (o i) = true) (hD : ∃ i, isA (o i) = false) :
    ∃ t, Trans o t := by
  obtain ⟨t, h1, h2⟩ := exists_ab o hA hD
  exact ⟨t, by unfold Trans; rw [h1, h2]; decide⟩

theorem exists_dist (h : ∃ t, Trans o t) (i : ZMod n) : ∃ d : ℕ, Trans o (i + d) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(t - i).val, ?_⟩
  have e : i + (((t - i).val : ℕ) : ZMod n) = t := by rw [ZMod.natCast_zmod_val]; ring
  rwa [e]

/-- The distance from edge i forward to the nearest transition edge. -/
noncomputable def dist (h : ∃ t, Trans o t) (i : ZMod n) : ℕ := Nat.find (exists_dist o h i)

/-- The constructed colours of the cycle edges. -/
noncomputable def cyc (h : ∃ t, Trans o t) (i : ZMod n) : ℕ :=
  if Even (dist o h i) then ruleColor (o (i + dist o h i)) (o (i + dist o h i + 1))
  else flipC (ruleColor (o (i + dist o h i)) (o (i + dist o h i + 1)))

variable {o}

theorem dist_zero (h : ∃ t, Trans o t) (i : ZMod n) : dist o h i = 0 ↔ Trans o i := by
  unfold dist
  rw [Nat.find_eq_zero]; simp

theorem dist_spec (h : ∃ t, Trans o t) (i : ZMod n) : Trans o (i + dist o h i) :=
  Nat.find_spec (exists_dist o h i)

theorem dist_succ (h : ∃ t, Trans o t) (i : ZMod n) (hi : ¬ Trans o i) :
    dist o h i = dist o h (i + 1) + 1 := by
  have hpos : dist o h i ≠ 0 := fun h0 => hi ((dist_zero h i).mp h0)
  apply le_antisymm
  · apply Nat.find_min' (exists_dist o h i)
    have := dist_spec h (i + 1)
    push_cast
    rwa [show i + ((dist o h (i + 1) : ZMod n) + 1) = i + 1 + dist o h (i + 1) by ring]
  · have : dist o h (i + 1) ≤ dist o h i - 1 := by
      apply Nat.find_min' (exists_dist o h (i + 1))
      have := dist_spec h i
      rw [Nat.cast_sub (by omega)]
      push_cast
      rwa [show i + 1 + ((dist o h i : ZMod n) - 1) = i + dist o h i by ring]
    omega

variable (ho : ∀ i, o i ∈ [1,2,3,4])
include ho

theorem rule_at (h : ∃ t, Trans o t) (i : ZMod n) :
    ruleColor (o (i + dist o h i)) (o (i + dist o h i + 1)) ∈ [1,2,3,4] ∧
    isA (ruleColor (o (i + dist o h i)) (o (i + dist o h i + 1))) = !isA (o (i + dist o h i)) :=
  let r := rule_facts _ (ho _) _ (ho _) (dist_spec h i)
  ⟨r.1, r.2.1⟩

theorem cyc_trans (h : ∃ t, Trans o t) (i : ZMod n) (hi : Trans o i) :
    cyc o h i = ruleColor (o i) (o (i + 1)) := by
  have h0 := (dist_zero h i).mpr hi
  simp [cyc, h0]

theorem cyc_step (h : ∃ t, Trans o t) (i : ZMod n) (hi : ¬ Trans o i) :
    cyc o h i = flipC (cyc o h (i + 1)) := by
  have hd := dist_succ h i hi
  have e : i + (dist o h i : ZMod n) = i + 1 + dist o h (i + 1) := by rw [hd]; push_cast; ring
  have hr := (rule_at ho h (i + 1)).1
  have hff := (flip_facts _ hr).2.2.2
  unfold cyc
  rw [e, hd]
  by_cases hev : Even (dist o h (i + 1))
  · have : ¬ Even (dist o h (i + 1) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
    simp only [this, hev, ↓reduceIte]
  · have : Even (dist o h (i + 1) + 1) := by rw [Nat.even_add_one]; exact hev
    simp only [this, hev, ↓reduceIte, hff]

theorem cyc_class (h : ∃ t, Trans o t) (i : ZMod n) :
    cyc o h i ∈ [1,2,3,4] ∧ isA (cyc o h i) = !isA (o i) := by
  suffices ∀ k, ∀ i, dist o h i = k → cyc o h i ∈ [1,2,3,4] ∧ isA (cyc o h i) = !isA (o i) from
    this _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    have hi := (dist_zero h i).mp hk
    rw [cyc_trans ho h i hi]
    have := rule_facts _ (ho i) _ (ho (i + 1)) hi
    exact ⟨this.1, this.2.1⟩
  | succ k ih =>
    intro i hk
    have hi : ¬ Trans o i := fun ht => by rw [(dist_zero h i).mpr ht] at hk; omega
    have hd := dist_succ h i hi
    obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
    rw [cyc_step ho h i hi]
    have hf := flip_facts _ h1
    refine ⟨hf.1, ?_⟩
    rw [hf.2.1, h2]
    unfold Trans at hi; push Not at hi; rw [hi]

theorem cyc_valid (h : ∃ t, Trans o t) (i : ZMod n) :
    cyc o h i ≠ o i ∧ cyc o h i ≠ o (i + 1) := by
  have hc := cyc_class ho h i
  constructor
  · intro he; have := hc.2; rw [he] at this; cases hh : isA (o i) <;> simp [hh] at this
  · by_cases hi : Trans o i
    · rw [cyc_trans ho h i hi]; exact (rule_facts _ (ho i) _ (ho (i + 1)) hi).2.2
    · intro he
      unfold Trans at hi; push Not at hi
      have := hc.2; rw [he, ← hi] at this; cases hh : isA (o i) <;> simp [hh] at this

theorem cyc_proper (h : ∃ t, Trans o t) (i : ZMod n) : cyc o h i ≠ cyc o h (i + 1) := by
  by_cases hi : Trans o i
  · intro he
    have h1 := (cyc_class ho h i).2
    have h2 := (cyc_class ho h (i + 1)).2
    rw [he, h2] at h1
    unfold Trans at hi
    apply hi
    cases ha : isA (o i) <;> cases hb : isA (o (i + 1)) <;> simp_all
  · rw [cyc_step ho h i hi]
    exact (flip_facts _ (cyc_class ho h (i + 1)).1).2.2.1

/-- The 2-adic contribution of each edge: 1 for an axis→diagonal transition, 0 otherwise. -/
theorem cyc_contrib (h : ∃ t, Trans o t) (i : ZMod n) :
    contrib (o i) (o (i + 1)) (cyc o h i) =
      if isA (o i) = true ∧ isA (o (i + 1)) = false then 1 else 0 := by
  have hc := cyc_class ho h i
  have hv := cyc_valid ho h i
  have hval : validEdge (o i) (o (i + 1)) (cyc o h i) = true := by
    simp only [validEdge, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨by simpa using hc.1, hv.1⟩, hv.2⟩
  have ht := contrib_table _ (ho i) _ (ho (i + 1)) _ hc.1 hval
  by_cases hs : isA (o i) = isA (o (i + 1))
  · rw [ht.1 hs]
    split_ifs with hab
    · rw [hab.1, hab.2] at hs; exact absurd hs (by decide)
    · rfl
  · have htr : Trans o i := hs
    cases ha : isA (o i) <;> cases hb : isA (o (i + 1))
    · rw [ha, hb] at hs; exact absurd rfl hs
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      exact ht.2.2 ha hb (cyc_trans ho h i htr)
    · simp only [and_self, ↓reduceIte]
      exact ht.2.1 ha hb (cyc_trans ho h i htr)
    · rw [ha, hb] at hs; exact absurd rfl hs

/-- The contributions sum to at least 1. -/
theorem cyc_total (hA : ∃ i, isA (o i) = true) (hD : ∃ i, isA (o i) = false) :
    1 ≤ ∑ i, contrib (o i) (o (i + 1)) (cyc o (exists_trans o hA hD) i) := by
  simp only [cyc_contrib ho]
  obtain ⟨t, h1, h2⟩ := exists_ab o hA hD
  calc (1 : ℤ) = (if isA (o t) = true ∧ isA (o (t + 1)) = false then 1 else 0) := by simp [h1, h2]
    _ ≤ _ := Finset.single_le_sum (f := fun i =>
          if isA (o i) = true ∧ isA (o (i + 1)) = false then (1 : ℤ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ t)

end seq

theorem absH (o c : ℕ) (ho : o ∈ [1,2,3,4]) (hc : c ∈ [1,2,3,4]) (h : o ≠ c) :
    |(H o c : ℚ)| = (2 : ℚ) ^ (v2H o c) := by
  rcases v2H_correct o ho c hc h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> rw [h1, h2] <;> norm_num

theorem H_ne (o c : ℕ) (ho : o ∈ [1,2,3,4]) (hc : c ∈ [1,2,3,4]) (h : o ≠ c) :
    (H o c : ℚ) ≠ 0 := by
  intro h0
  have := absH o c ho hc h
  rw [h0, abs_zero] at this
  exact absurd this.symm (zpow_ne_zero _ (by norm_num))

theorem two_zpow_sum {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, (2 : ℚ) ^ (e i) = (2 : ℚ) ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add₀ (by norm_num)]

theorem mem4 {c : ℕ} (h : c ∈ [1,2,3,4]) : c ∈ ({1,2,3,4} : Finset ℕ) := by simpa using h

section rho

variable {n : ℕ} [NeZero n]

/-- The missing colour at cycle vertex j (in-edge c (j-1), out-edge c j, third edge o j). -/
def mseq (o c : ZMod n → ℕ) (j : ZMod n) : ℕ := 10 - (c (j - 1) + c j + o j)

/-- The cycle ratio is not 1: the vertex factor formula turns it into a product of ratios of H, whose absolute value is 2 to the power of the total contribution. -/
theorem rho_seq_ne_one (o c : ZMod n → ℕ) (ho : ∀ i, o i ∈ [1,2,3,4]) (hc : ∀ i, c i ∈ [1,2,3,4])
    (h1 : ∀ i, c i ≠ o i) (h2 : ∀ i, c i ≠ o (i + 1)) (h3 : ∀ i, c i ≠ c (i + 1))
    (hpos : 1 ≤ ∑ i, contrib (o i) (o (i + 1)) (c i)) :
    ∏ i, (-(r (mseq o c i) (c i) : ℚ) / (r (mseq o c (i + 1)) (c i) : ℚ)) ≠ 1 := by
  have hin : ∀ j, c (j - 1) ≠ c j ∧ c (j - 1) ≠ o j := by
    intro j; have a := h3 (j - 1); have b := h2 (j - 1)
    simp only [sub_add_cancel] at a b; exact ⟨a, b⟩
  have hm : ∀ j, mseq o c j ∈ ({1,2,3,4} : Finset ℕ) ∧ c (j - 1) ≠ mseq o c j ∧
      c j ≠ mseq o c j := by
    intro j
    have := miss_facts _ _ _ (mem4 (hc (j - 1))) (mem4 (hc j)) (mem4 (ho j)) (hin j).1 (hin j).2
      (h1 j)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  set κ : ZMod n → ℚ := fun j => (r (mseq o c j) (c (j - 1)) : ℚ) / (H (o j) (c (j - 1)) : ℚ)
    with hκ
  have hκne : ∀ j, κ j ≠ 0 := by
    intro j
    exact div_ne_zero (r_ne_zero _ _ (hm j).1 (mem4 (hc (j - 1))) (hm j).2.1)
      (H_ne _ _ (ho j) (hc (j - 1)) (hin j).2.symm)
  have hfac : ∀ j, (-(r (mseq o c j) (c j) : ℚ) / (r (mseq o c (j + 1)) (c j) : ℚ)) =
      κ j / κ (j + 1) * ((H (o j) (c j) : ℚ) / (H (o (j + 1)) (c j) : ℚ)) := by
    intro j
    have vf := vertex_factor (o j) (ho j) (c (j - 1)) (hc (j - 1)) (c j) (hc j) (hin j).2.symm
      (h1 j).symm (hin j).1
    have hmiss : miss (o j) (c (j - 1)) (c j) = mseq o c j := by unfold miss mseq; omega
    rw [hmiss] at vf
    have vq : -((r (mseq o c j) (c j) : ℤ) : ℚ) * (H (o j) (c (j - 1)) : ℚ) =
        (H (o j) (c j) : ℚ) * (r (mseq o c j) (c (j - 1)) : ℚ) := by exact_mod_cast vf
    have hHa := H_ne _ _ (ho j) (hc (j - 1)) (hin j).2.symm
    have hHb := H_ne _ _ (ho (j + 1)) (hc j) (h2 j).symm
    have hr1 := r_ne_zero _ _ (hm (j + 1)).1 (mem4 (hc j)) (by
      have := (hm (j + 1)).2.1; simpa using this)
    have hr0 := r_ne_zero _ _ (hm j).1 (mem4 (hc (j - 1))) (hm j).2.1
    simp only [hκ, add_sub_cancel_right]
    field_simp
    linear_combination vq
  rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have hshift : ∏ j, κ (j + 1) = ∏ j, κ j :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
  rw [hshift, div_self (Finset.prod_ne_zero_iff.mpr (fun j _ => hκne j)), one_mul]
  intro hone
  have habs := congrArg abs hone
  rw [abs_one, Finset.abs_prod] at habs
  have : ∀ j, |(H (o j) (c j) : ℚ) / (H (o (j + 1)) (c j) : ℚ)| =
      (2 : ℚ) ^ (contrib (o j) (o (j + 1)) (c j)) := by
    intro j
    rw [abs_div, absH _ _ (ho j) (hc j) (h1 j).symm, absH _ _ (ho (j + 1)) (hc j) (h2 j).symm,
      ← zpow_sub₀ (by norm_num)]
    rfl
  rw [Finset.prod_congr rfl (fun j _ => this j), two_zpow_sum] at habs
  have := one_lt_zpow₀ (by norm_num : (1 : ℚ) < 2) (by omega : 0 < ∑ i, contrib (o i) (o (i + 1)) (c i))
  linarith

end rho

end Queens
