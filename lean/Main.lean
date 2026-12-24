import Mathlib
import Core
import Dual
import Stress
import Generic
import LemmaA

/-!
# The main line: three disjoint cycles ⇒ property T ⇒ faithful ⇒ queens

* `lemmaA_graph`: on the actual graph, recolouring only the edges of one cycle gives a proper colouring in which that cycle has ratio ≠ 1 (Lemma A).
* `queens_of_three_cycles`: a 3-connected cubic graph with three pairwise disjoint cycles and a proper colouring of the edges off the cycles,
  in which the third edges of each cycle include both classes (the output of Lemma B), is a queens graph (second half of Theorem 1).
* `queens_of_T`: a 3-connected cubic graph with a colouring that has property T is a queens graph (Theorem 2.4 + Lemma 1.1).
-/

open Finset

namespace Queens

theorem two_ne_zero_zmod {n : ℕ} (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).mp h')
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {col : V → V → ℕ}

/-- A cycle: x : ZMod n → V injective, consecutive vertices adjacent, n ≥ 3. -/
structure IsCycle (G : SimpleGraph V) (n : ℕ) [NeZero n] (x : ZMod n → V) : Prop where
  three : 3 ≤ n
  inj : Function.Injective x
  adj : ∀ i, G.Adj (x i) (x (i + 1))

/-- {a, b} is an edge of the cycle x. -/
def CycEdge {n : ℕ} (x : ZMod n → V) (a b : V) : Prop :=
  ∃ i, (a = x i ∧ b = x (i + 1)) ∨ (a = x (i + 1) ∧ b = x i)

/-- A colouring that is proper except on the edges in E (which are not coloured yet). -/
structure ProperOn (G : SimpleGraph V) (col : V → V → ℕ) (E : V → V → Prop) : Prop where
  symm : ∀ a b, col a b = col b a
  range : ∀ a b, G.Adj a b → ¬ E a b → col a b ∈ ({1,2,3,4} : Finset ℕ)
  proper : ∀ a y z, G.Adj a y → G.Adj a z → y ≠ z → ¬ E a y → ¬ E a z → col a y ≠ col a z

/-- The third edges of the cycle (the edges at its vertices that are not on the cycle) include both classes of colours. -/
def BothClasses (G : SimpleGraph V) (col : V → V → ℕ) {n : ℕ} (x : ZMod n → V) : Prop :=
  (∃ i y, G.Adj (x i) y ∧ y ≠ x (i - 1) ∧ y ≠ x (i + 1) ∧ isA (col (x i) y) = true) ∧
  (∃ i y, G.Adj (x i) y ∧ y ≠ x (i - 1) ∧ y ≠ x (i + 1) ∧ isA (col (x i) y) = false)

section cycle

variable {n : ℕ} [NeZero n] {x : ZMod n → V}

theorem cyc_ne (hx : IsCycle G n x) (i : ZMod n) : x (i - 1) ≠ x (i + 1) := by
  intro h
  have := hx.inj h
  apply two_ne_zero_zmod hx.three
  linear_combination this.symm

theorem adj_prev (hx : IsCycle G n x) (i : ZMod n) : G.Adj (x i) (x (i - 1)) := by
  have := hx.adj (i - 1); rw [sub_add_cancel] at this; exact this.symm

/-- In a cubic graph every vertex of a cycle has exactly one third edge. -/
theorem exists_third (hc : Cubic G) (hx : IsCycle G n x) (i : ZMod n) :
    ∃ t, G.neighborFinset (x i) = {x (i - 1), x (i + 1), t} ∧ t ≠ x (i - 1) ∧ t ≠ x (i + 1) := by
  have hne := cyc_ne hx i
  have ha : x (i - 1) ∈ G.neighborFinset (x i) := by simpa using adj_prev hx i
  have hb : x (i + 1) ∈ G.neighborFinset (x i) := by simpa using hx.adj i
  have hb' : x (i + 1) ∈ (G.neighborFinset (x i)).erase (x (i - 1)) :=
    Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hcard : (((G.neighborFinset (x i)).erase (x (i - 1))).erase (x (i + 1))).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hc (x i)]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
  have htm : t ∈ (((G.neighborFinset (x i)).erase (x (i - 1))).erase (x (i + 1))) := by
    rw [ht]; simp
  simp only [Finset.mem_erase] at htm
  obtain ⟨h1, h2, h3⟩ := htm
  refine ⟨t, ?_, h2, h1⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · rw [hc (x i), Finset.card_eq_three.mpr ⟨_, _, _, hne, h2.symm, h1.symm, rfl⟩]

/-- Recolour the edges of the cycle x by c, keeping all other colours. -/
noncomputable def recol (x : ZMod n → V) (c : ZMod n → ℕ) (col : V → V → ℕ) (a b : V) : ℕ := by
  classical
  exact if h : CycEdge x a b then c (Classical.choose h) else col a b

theorem recol_off (c : ZMod n → ℕ) {a b : V} (h : ¬ CycEdge x a b) : recol x c col a b = col a b := by
  unfold recol; rw [dif_neg h]

theorem not_cycEdge_of {a b : V} (ha : ∀ i, a ≠ x i) : ¬ CycEdge x a b := by
  rintro ⟨i, ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact ha _ h
  · exact ha _ h

theorem cycEdge_symm {a b : V} (h : CycEdge x a b) : CycEdge x b a := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨i, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨i, Or.inl ⟨h2, h1⟩⟩

theorem recol_edge (hx : IsCycle G n x) (c : ZMod n → ℕ) (i : ZMod n) :
    recol x c col (x i) (x (i + 1)) = c i ∧ recol x c col (x (i + 1)) (x i) = c i := by
  have two := two_ne_zero_zmod hx.three
  constructor
  · have h : CycEdge x (x i) (x (i + 1)) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    unfold recol; rw [dif_pos h]
    rcases Classical.choose_spec h with ⟨e1, _⟩ | ⟨e1, e2⟩
    · rw [← hx.inj e1]
    · have a := hx.inj e1; have b := hx.inj e2
      exact absurd (by linear_combination b - a) two
  · have h : CycEdge x (x (i + 1)) (x i) := ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    unfold recol; rw [dif_pos h]
    rcases Classical.choose_spec h with ⟨e1, e2⟩ | ⟨_, e2⟩
    · have a := hx.inj e1; have b := hx.inj e2
      exact absurd (by linear_combination a - b) two
    · rw [← hx.inj e2]

theorem third_not_cycEdge (hx : IsCycle G n x) {i : ZMod n} {t : V} (h1 : t ≠ x (i - 1))
    (h2 : t ≠ x (i + 1)) : ¬ CycEdge x (x i) t := by
  rintro ⟨j, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · rw [hx.inj e1] at h2; exact h2 e2
  · have := hx.inj e1
    rw [show i - 1 = j by rw [this]; ring] at h1; exact h1 e2

/-- Lemma A on the graph: recolouring only the edges of x gives a colouring proper except on E, in which the cycle ratio of x is not 1.
    E consists of other edges not coloured yet; their ends are not on x. -/
theorem lemmaA_graph (hc : Cubic G) (hx : IsCycle G n x) {E : V → V → Prop}
    (hE : ∀ a b, E a b → (∀ i, a ≠ x i) ∧ (∀ i, b ≠ x i))
    (hp : ProperOn G col (fun a b => CycEdge x a b ∨ E a b)) (hb : BothClasses G col x) :
    ∃ col', ProperOn G col' E ∧ (∀ a b, ¬ CycEdge x a b → col' a b = col a b) ∧
      ∏ i, rho G col' (x i) (x (i + 1)) ≠ 1 := by
  choose t ht using exists_third hc hx
  have hnotE : ∀ i a, ¬ E (x i) a := fun i a h => (hE _ _ h).1 i rfl
  have hnotE' : ∀ i a, ¬ E a (x i) := fun i a h => (hE _ _ h).2 i rfl
  set o : ZMod n → ℕ := fun i => col (x i) (t i) with ho_def
  have hadj_t : ∀ i, G.Adj (x i) (t i) := by
    intro i; have : t i ∈ G.neighborFinset (x i) := by rw [(ht i).1]; simp
    simpa using this
  have hnc : ∀ i, ¬ CycEdge x (x i) (t i) := fun i => third_not_cycEdge hx (ht i).2.1 (ht i).2.2
  have ho : ∀ i, o i ∈ [1,2,3,4] := by
    intro i
    have := hp.range _ _ (hadj_t i) (by rintro (h | h); exact hnc i h; exact hnotE i _ h)
    simpa using this
  -- the third edge is t i
  have hthird : ∀ i y, G.Adj (x i) y → y ≠ x (i - 1) → y ≠ x (i + 1) → y = t i := by
    intro i y hy h1 h2
    have : y ∈ G.neighborFinset (x i) := by simpa using hy
    rw [(ht i).1] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  have hA : ∃ i, isA (o i) = true := by
    obtain ⟨i, y, hy, h1, h2, h3⟩ := hb.1
    exact ⟨i, by show isA (col (x i) (t i)) = true; rw [← hthird i y hy h1 h2]; exact h3⟩
  have hD : ∃ i, isA (o i) = false := by
    obtain ⟨i, y, hy, h1, h2, h3⟩ := hb.2
    exact ⟨i, by show isA (col (x i) (t i)) = false; rw [← hthird i y hy h1 h2]; exact h3⟩
  set c := cyc o (exists_trans o hA hD) with hc_def
  have hcc : ∀ i, c i ∈ [1,2,3,4] := fun i => (cyc_class ho _ i).1
  have hv := cyc_valid ho (exists_trans o hA hD)
  have hpr := cyc_proper ho (exists_trans o hA hD)
  have hedge := recol_edge (col := col) hx c
  have hthird' : ∀ i, recol x c col (x i) (t i) = o i := fun i => recol_off c (hnc i)
  -- the new colours of the three edges at cycle vertex j
  have hprev : ∀ j, (recol x c col) (x j) (x (j - 1)) = c (j - 1) := by
    intro j; have := (hedge (j - 1)).2; rwa [sub_add_cancel] at this
  have hnext : ∀ j, (recol x c col) (x j) (x (j + 1)) = c j := fun j => (hedge j).1
  have hdist : ∀ j, c (j - 1) ≠ c j ∧ c (j - 1) ≠ o j ∧ c j ≠ o j := by
    intro j
    have a := hpr (j - 1); have b := (hv (j - 1)).2
    simp only [sub_add_cancel] at a b
    exact ⟨a, b, (hv j).1⟩
  refine ⟨recol x c col, ⟨?_, ?_, ?_⟩, fun a b h => recol_off c h, ?_⟩
  · -- symmetry
    intro a b
    by_cases h : CycEdge x a b
    · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · rw [(hedge i).1, (hedge i).2]
      · rw [(hedge i).1, (hedge i).2]
    · have h' : ¬ CycEdge x b a := fun h' => h (cycEdge_symm h')
      rw [recol_off c h, recol_off c h', hp.symm]
  · -- range of the colours
    intro a b hab hE'
    by_cases h : CycEdge x a b
    · obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · rw [(hedge i).1]; simpa using hcc i
      · rw [(hedge i).2]; simpa using hcc i
    · rw [recol_off c h]
      exact hp.range a b hab (by rintro (h' | h'); exact h h'; exact hE' h')
  · -- properness
    intro a y z hy hz hyz hEy hEz
    by_cases ha : ∃ j, a = x j
    · obtain ⟨j, rfl⟩ := ha
      have hmem : ∀ w, G.Adj (x j) w → w = x (j - 1) ∨ w = x (j + 1) ∨ w = t j := by
        intro w hw
        have : w ∈ G.neighborFinset (x j) := by simpa using hw
        rw [(ht j).1] at this; simpa using this
      obtain ⟨d1, d2, d3⟩ := hdist j
      rcases hmem y hy with rfl | rfl | rfl <;> rcases hmem z hz with rfl | rfl | rfl <;>
        simp only [hprev, hnext, hthird', ne_eq] <;>
        first | exact absurd rfl hyz | exact d1 | exact d2 | exact d3 | exact Ne.symm d1 |
          exact Ne.symm d2 | exact Ne.symm d3
    · push Not at ha
      have hy' : ¬ CycEdge x a y := not_cycEdge_of (fun i h => ha i h)
      have hz' : ¬ CycEdge x a z := not_cycEdge_of (fun i h => ha i h)
      rw [recol_off c hy', recol_off c hz']
      exact hp.proper a y z hy hz hyz (by rintro (h | h); exact hy' h; exact hEy h)
        (by rintro (h | h); exact hz' h; exact hEz h)
  · -- cycle ratio ≠ 1
    have hm : ∀ j, mcol G (recol x c col) (x j) = mseq o c j := by
      intro j
      unfold mcol mseq
      rw [(ht j).1, Finset.sum_insert (by simp [cyc_ne hx j, (ht j).2.1.symm]),
        Finset.sum_insert (by simp [(ht j).2.2.symm]), Finset.sum_singleton, hprev, hnext,
        hthird', add_assoc]
    have hpos := cyc_total ho hA hD
    have key := rho_seq_ne_one o c ho hcc (fun i => (hv i).1) (fun i => (hv i).2) hpr hpos
    unfold rho
    simp only [hm, hnext]
    exact key

end cycle

/-- ρ depends only on the colours of the edges at the two vertices involved. -/
theorem rho_congr {col col' : V → V → ℕ} {S : V → Prop} (h : ∀ a b, S a → col' a b = col a b)
    {a b : V} (ha : S a) (hb : S b) : rho G col' a b = rho G col a b := by
  have hm : ∀ v, S v → mcol G col' v = mcol G col v := by
    intro v hv; unfold mcol; rw [Finset.sum_congr rfl (fun w _ => h v w hv)]
  unfold rho; rw [hm a ha, hm b hb, h a b ha]

/-- A cycle on ZMod n as a closed walk of length n. -/
theorem rhoWalk_zmod {n : ℕ} [NeZero n] (col : V → V → ℕ) (x : ZMod n → V) :
    rhoWalk G col n (fun k => x (k : ZMod n)) = ∏ i, rho G col (x i) (x (i + 1)) := by
  unfold rhoWalk
  apply Finset.prod_nbij' (fun k : ℕ => (k : ZMod n)) (fun i : ZMod n => i.val)
  · intro a _; simp
  · intro a _; simp [ZMod.val_lt]
  · intro a ha; simp only [Finset.mem_range] at ha; exact ZMod.val_natCast_of_lt ha
  · intro a _; simp
  · intro a _; push_cast; rfl

theorem walk_of_cycle {n : ℕ} [NeZero n] {x : ZMod n → V} (hx : IsCycle G n x) (u v : V)
    (hu : ∀ i, x i ≠ u) (hv : ∀ i, x i ≠ v) (hr : ∏ i, rho G col (x i) (x (i + 1)) ≠ 1) :
    ∃ (m : ℕ) (z : ℕ → V), (∀ i ≤ m, z i ≠ u ∧ z i ≠ v) ∧
      (∀ i < m, G.Adj (z i) (z (i + 1))) ∧ z m = z 0 ∧ rhoWalk G col m z ≠ 1 := by
  refine ⟨n, fun k => x (k : ZMod n), fun i _ => ⟨hu _, hv _⟩, fun i _ => ?_, ?_, ?_⟩
  · have := hx.adj (i : ZMod n); push_cast; exact this
  · simp
  · rw [rhoWalk_zmod]; exact hr

/-- Theorem 2.4 + Lemma 1.1: a 3-connected cubic graph with a colouring that has property T is a queens graph. -/
theorem queens_of_T (hc : Cubic G) (h3 : ThreeConn G) (hp : ProperCol G col) (hT : PropT G col) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧ (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) :=
  queens_of_faithful hp (faithful_of_T hc hp h3 hT).1

theorem properCol_of {col : V → V → ℕ} (h : ProperOn G col (fun _ _ => False)) : ProperCol G col :=
  ⟨h.symm, fun a b hab => h.range a b hab id, fun a y z hy hz hyz => h.proper a y z hy hz hyz id id⟩

theorem properOn_mono {col : V → V → ℕ} {E E' : V → V → Prop} (h : ProperOn G col E)
    (hE : ∀ a b, E a b → E' a b) : ProperOn G col E' :=
  ⟨h.symm, fun a b hab h' => h.range a b hab (fun h'' => h' (hE _ _ h'')),
    fun a y z hy hz hyz h1 h2 => h.proper a y z hy hz hyz (fun h' => h1 (hE _ _ h'))
      (fun h' => h2 (hE _ _ h'))⟩

theorem bothClasses_congr {col col' : V → V → ℕ} {n : ℕ} {x : ZMod n → V}
    (h : ∀ i b, col' (x i) b = col (x i) b) (hb : BothClasses G col x) : BothClasses G col' x := by
  obtain ⟨⟨i, y, h1, h2, h3, h4⟩, ⟨j, z, g1, g2, g3, g4⟩⟩ := hb
  exact ⟨⟨i, y, h1, h2, h3, by rw [h]; exact h4⟩, ⟨j, z, g1, g2, g3, by rw [h]; exact g4⟩⟩

/-- Second half of Theorem 1 (colouring): three pairwise disjoint cycles ⇒ a proper colouring with property T. -/
theorem colT_of_three_cycles (hc : Cubic G) (h3 : ThreeConn G)
    {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {x₁ : ZMod n₁ → V} {x₂ : ZMod n₂ → V} {x₃ : ZMod n₃ → V}
    (hx₁ : IsCycle G n₁ x₁) (hx₂ : IsCycle G n₂ x₂) (hx₃ : IsCycle G n₃ x₃)
    (d12 : ∀ i j, x₁ i ≠ x₂ j) (d13 : ∀ i j, x₁ i ≠ x₃ j) (d23 : ∀ i j, x₂ i ≠ x₃ j)
    (hp : ProperOn G col (fun a b => CycEdge x₁ a b ∨ CycEdge x₂ a b ∨ CycEdge x₃ a b))
    (hb₁ : BothClasses G col x₁) (hb₂ : BothClasses G col x₂) (hb₃ : BothClasses G col x₃) :
    ∃ col' : V → V → ℕ, ProperCol G col' ∧ PropT G col' := by
  -- first cycle
  obtain ⟨col₁, hp₁, hag₁, hr₁⟩ := lemmaA_graph hc hx₁ (E := fun a b => CycEdge x₂ a b ∨ CycEdge x₃ a b)
    (by
      intro a b h
      rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun j h => d12 j _ h.symm, fun j h => d12 j _ h.symm⟩
      · exact ⟨fun j h => d12 j _ h.symm, fun j h => d12 j _ h.symm⟩
      · exact ⟨fun j h => d13 j _ h.symm, fun j h => d13 j _ h.symm⟩
      · exact ⟨fun j h => d13 j _ h.symm, fun j h => d13 j _ h.symm⟩)
    hp hb₁
  have off₁₂ : ∀ i b, col₁ (x₂ i) b = col (x₂ i) b := fun i b =>
    hag₁ _ _ (not_cycEdge_of (fun j h => d12 j i h.symm))
  have off₁₃ : ∀ i b, col₁ (x₃ i) b = col (x₃ i) b := fun i b =>
    hag₁ _ _ (not_cycEdge_of (fun j h => d13 j i h.symm))
  -- second cycle
  obtain ⟨col₂, hp₂, hag₂, hr₂⟩ := lemmaA_graph hc hx₂ (E := fun a b => CycEdge x₃ a b)
    (by
      intro a b h
      rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨fun j h => d23 j _ h.symm, fun j h => d23 j _ h.symm⟩
      · exact ⟨fun j h => d23 j _ h.symm, fun j h => d23 j _ h.symm⟩)
    hp₁ (bothClasses_congr off₁₂ hb₂)
  have off₂₁ : ∀ i b, col₂ (x₁ i) b = col₁ (x₁ i) b := fun i b =>
    hag₂ _ _ (not_cycEdge_of (fun j h => d12 i j h))
  have off₂₃ : ∀ i b, col₂ (x₃ i) b = col₁ (x₃ i) b := fun i b =>
    hag₂ _ _ (not_cycEdge_of (fun j h => d23 j i h.symm))
  -- third cycle
  obtain ⟨col₃, hp₃, hag₃, hr₃⟩ := lemmaA_graph hc hx₃ (E := fun _ _ => False)
    (by intro a b h; exact h.elim)
    (properOn_mono hp₂ (fun a b h => by simpa using h))
    (bothClasses_congr (fun i b => by rw [off₂₃, off₁₃]) hb₃)
  have off₃₁ : ∀ i b, col₃ (x₁ i) b = col₂ (x₁ i) b := fun i b =>
    hag₃ _ _ (not_cycEdge_of (fun j h => d13 i j h))
  have off₃₂ : ∀ i b, col₃ (x₂ i) b = col₂ (x₂ i) b := fun i b =>
    hag₃ _ _ (not_cycEdge_of (fun j h => d23 i j h))
  have hp' : ProperCol G col₃ := properCol_of hp₃
  -- the cycle ratios of the three cycles in the final colouring
  have r₁ : ∏ i, rho G col₃ (x₁ i) (x₁ (i + 1)) ≠ 1 := by
    rwa [Finset.prod_congr rfl (fun i _ => rho_congr (S := fun a => ∃ j, a = x₁ j)
      (col := col₁) (col' := col₃)
      (by rintro a b ⟨j, rfl⟩; rw [off₃₁, off₂₁]) ⟨i, rfl⟩ ⟨i + 1, rfl⟩)]
  have r₂ : ∏ i, rho G col₃ (x₂ i) (x₂ (i + 1)) ≠ 1 := by
    rwa [Finset.prod_congr rfl (fun i _ => rho_congr (S := fun a => ∃ j, a = x₂ j)
      (col := col₂) (col' := col₃)
      (by rintro a b ⟨j, rfl⟩; rw [off₃₂]) ⟨i, rfl⟩ ⟨i + 1, rfl⟩)]
  -- property T: any two vertices meet at most two of the three cycles
  have hT : PropT G col₃ := by
    intro u v
    by_cases h1 : (∀ i, x₁ i ≠ u) ∧ (∀ i, x₁ i ≠ v)
    · exact walk_of_cycle hx₁ u v h1.1 h1.2 r₁
    by_cases h2 : (∀ i, x₂ i ≠ u) ∧ (∀ i, x₂ i ≠ v)
    · exact walk_of_cycle hx₂ u v h2.1 h2.2 r₂
    apply walk_of_cycle hx₃ u v _ _ hr₃
    all_goals
      intro i hi; subst hi
      simp only [not_and_or, not_forall, not_not] at h1 h2
      rcases h1 with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
        first
        | exact d12 _ _ (hj.trans hk.symm)
        | exact d13 _ _ hj
        | exact d23 _ _ hk
  exact ⟨col₃, hp', hT⟩

/-- Second half of Theorem 1: a 3-connected cubic graph with three pairwise disjoint cycles and a proper colouring of the edges
    off the cycles, in which the third edges of each cycle include both classes (the output of Lemma B), is a queens graph. -/
theorem queens_of_three_cycles (hc : Cubic G) (h3 : ThreeConn G)
    {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {x₁ : ZMod n₁ → V} {x₂ : ZMod n₂ → V} {x₃ : ZMod n₃ → V}
    (hx₁ : IsCycle G n₁ x₁) (hx₂ : IsCycle G n₂ x₂) (hx₃ : IsCycle G n₃ x₃)
    (d12 : ∀ i j, x₁ i ≠ x₂ j) (d13 : ∀ i j, x₁ i ≠ x₃ j) (d23 : ∀ i j, x₂ i ≠ x₃ j)
    (hp : ProperOn G col (fun a b => CycEdge x₁ a b ∨ CycEdge x₂ a b ∨ CycEdge x₃ a b))
    (hb₁ : BothClasses G col x₁) (hb₂ : BothClasses G col x₂) (hb₃ : BothClasses G col x₃) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧ (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) := by
  obtain ⟨col', hp', hT⟩ := colT_of_three_cycles hc h3 hx₁ hx₂ hx₃ d12 d13 d23 hp hb₁ hb₂ hb₃
  exact queens_of_T hc h3 hp' hT

end Queens
