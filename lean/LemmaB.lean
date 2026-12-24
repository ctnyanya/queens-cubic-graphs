import Mathlib
import Core
import Main
import ColorB
import KempeB
import GoodB

/-!
# Lemma B (PROOF.md, Section 5) and "three disjoint cycles ⇒ queens"

A connected cubic graph with three pairwise disjoint cycles. After removing the edges of the three cycles, every cycle vertex has exactly one edge (its third edge) in the remaining graph Q.
`exists_pcol` gives a proper 4-colouring of Q, and `exists_good` turns it into one in which the third edges of every cycle have both classes.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remove the edges in E. -/
def offE (G : SimpleGraph V) (E : V → V → Prop) (hE : ∀ a b, E a b → E b a) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ E a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (hE _ _ h')⟩⟩
  loopless := ⟨fun _ h => SimpleGraph.irrefl G h.1⟩

theorem deg_cubic (hc : Cubic G) (v : V) : deg G v = 3 := by
  rw [← hc v]; unfold deg; congr 1; ext y; simp

theorem deg_mono {Q : SimpleGraph V} (h : ∀ a b, Q.Adj a b → G.Adj a b) (v : V) :
    deg Q v ≤ deg G v :=
  card_le_card (fun y hy => by
    simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h _ _ hy)

/-- A cycle vertex has exactly one neighbour after the cycle edges are removed: the other end of its third edge. -/
theorem cyc_offE_adj {n : ℕ} [NeZero n] {x : ZMod n → V} (hx : IsCycle G n x)
    {E : V → V → Prop} (hE : ∀ a b, E a b → E b a) (hsup : ∀ a b, CycEdge x a b → E a b)
    (hEx : ∀ i y, E (x i) y → CycEdge x (x i) y) (i : ZMod n) {t : V}
    (ht : G.neighborFinset (x i) = {x (i - 1), x (i + 1), t} ∧ t ≠ x (i - 1) ∧ t ≠ x (i + 1))
    (y : V) : (offE G E hE).Adj (x i) y ↔ y = t := by
  constructor
  · rintro ⟨hy, hne⟩
    have : y ∈ G.neighborFinset (x i) := by simpa using hy
    rw [ht.1] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · subst h; exact absurd (hsup _ _ ⟨i - 1, Or.inr ⟨by rw [sub_add_cancel], rfl⟩⟩) hne
    · subst h; exact absurd (hsup _ _ ⟨i, Or.inl ⟨rfl, rfl⟩⟩) hne
    · exact h
  · intro h
    subst h
    refine ⟨?_, fun h => third_not_cycEdge hx ht.2.1 ht.2.2 (hEx i _ h)⟩
    have : y ∈ G.neighborFinset (x i) := by rw [ht.1]; simp
    simpa using this

theorem cyc_of_edge {n : ℕ} {x : ZMod n → V} {a b : V} (h : CycEdge x a b) : ∃ i, a = x i := by
  obtain ⟨i, ⟨h, -⟩ | ⟨h, -⟩⟩ := h
  exacts [⟨i, h⟩, ⟨i + 1, h⟩]

/-- Lemma B: for three pairwise disjoint cycles in a connected cubic graph, the edges off the cycles have a proper 4-colouring in which the third edges of each cycle have both classes. -/
theorem lemmaB (hc : Cubic G) (hconn : G.Preconnected)
    {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {x₁ : ZMod n₁ → V} {x₂ : ZMod n₂ → V} {x₃ : ZMod n₃ → V}
    (hx₁ : IsCycle G n₁ x₁) (hx₂ : IsCycle G n₂ x₂) (hx₃ : IsCycle G n₃ x₃)
    (d12 : ∀ i j, x₁ i ≠ x₂ j) (d13 : ∀ i j, x₁ i ≠ x₃ j) (d23 : ∀ i j, x₂ i ≠ x₃ j) :
    ∃ col, ProperOn G col (fun a b => CycEdge x₁ a b ∨ CycEdge x₂ a b ∨ CycEdge x₃ a b) ∧
      BothClasses G col x₁ ∧ BothClasses G col x₂ ∧ BothClasses G col x₃ := by
  set E : V → V → Prop := fun a b => CycEdge x₁ a b ∨ CycEdge x₂ a b ∨ CycEdge x₃ a b with hEdef
  have hE : ∀ a b, E a b → E b a := by
    rintro a b (h | h | h)
    exacts [Or.inl (cycEdge_symm h), Or.inr (Or.inl (cycEdge_symm h)),
      Or.inr (Or.inr (cycEdge_symm h))]
  set Q := offE G E hE with hQ
  have hE1 : ∀ i y, E (x₁ i) y → CycEdge x₁ (x₁ i) y := by
    rintro i y (h | h | h)
    · exact h
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj (d12 i j)
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj (d13 i j)
  have hE2 : ∀ i y, E (x₂ i) y → CycEdge x₂ (x₂ i) y := by
    rintro i y (h | h | h)
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj.symm (d12 j i)
    · exact h
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj (d23 i j)
  have hE3 : ∀ i y, E (x₃ i) y → CycEdge x₃ (x₃ i) y := by
    rintro i y (h | h | h)
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj.symm (d13 j i)
    · obtain ⟨j, hj⟩ := cyc_of_edge h; exact absurd hj.symm (d23 j i)
    · exact h
  choose t₁ ht₁ using exists_third hc hx₁
  choose t₂ ht₂ using exists_third hc hx₂
  choose t₃ ht₃ using exists_third hc hx₃
  have a1 := cyc_offE_adj hx₁ hE (fun a b h => Or.inl h) hE1
  have a2 := cyc_offE_adj hx₂ hE (fun a b h => Or.inr (Or.inl h)) hE2
  have a3 := cyc_offE_adj hx₃ hE (fun a b h => Or.inr (Or.inr h)) hE3
  -- the "unique neighbour" of each vertex in Q
  let q : V → V := fun v => if h : ∃ y, Q.Adj v y then Classical.choose h else v
  have hq : ∀ v y, (∀ y', Q.Adj v y' ↔ y' = y) → q v = y := by
    intro v y hy
    have hex : ∃ y', Q.Adj v y' := ⟨y, (hy y).mpr rfl⟩
    simp only [q, hex, ↓reduceDIte]
    exact (hy _).mp (Classical.choose_spec hex)
  have q1 : ∀ i, q (x₁ i) = t₁ i := fun i => hq _ _ (a1 i (ht₁ i))
  have q2 : ∀ i, q (x₂ i) = t₂ i := fun i => hq _ _ (a2 i (ht₂ i))
  have q3 : ∀ i, q (x₃ i) = t₃ i := fun i => hq _ _ (a3 i (ht₃ i))
  let Lv : Fin 3 → Finset V := ![univ.image x₁, univ.image x₂, univ.image x₃]
  have hLv : ∀ t z, z ∈ Lv t → ∃ (n : ℕ) (_ : NeZero n) (x : ZMod n → V) (tt : ZMod n → V) (i : ZMod n),
      z = x i ∧ q z = tt i ∧ (∀ y, Q.Adj z y ↔ y = tt i) := by
    intro t z hz
    fin_cases t <;> simp only [Lv, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, mem_image, mem_univ, true_and] at hz <;>
      obtain ⟨i, rfl⟩ := hz
    · exact ⟨n₁, inferInstance, x₁, t₁, i, rfl, q1 i, a1 i (ht₁ i)⟩
    · exact ⟨n₂, inferInstance, x₂, t₂, i, rfl, q2 i, a2 i (ht₂ i)⟩
    · exact ⟨n₃, inferInstance, x₃, t₃, i, rfl, q3 i, a3 i (ht₃ i)⟩
  have hD : LeafData Q Lv q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s t hst
      rw [Finset.disjoint_left]
      fin_cases s <;> fin_cases t <;> simp only [Lv, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, mem_image, mem_univ,
        true_and, ne_eq, not_true_eq_false] at hst ⊢ <;> try exact absurd rfl hst
      all_goals
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        first
        | exact d12 i j hj.symm | exact d13 i j hj.symm | exact d23 i j hj.symm
        | exact d12 j i hj | exact d13 j i hj | exact d23 j i hj
    · intro t
      fin_cases t <;> simp only [Lv, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
      · rw [card_image_of_injective _ hx₁.inj, card_univ, ZMod.card]; exact hx₁.three
      · rw [card_image_of_injective _ hx₂.inj, card_univ, ZMod.card]; exact hx₂.three
      · rw [card_image_of_injective _ hx₃.inj, card_univ, ZMod.card]; exact hx₃.three
    · intro t z hz
      obtain ⟨n, _, x, tt, i, -, hqz, hadj⟩ := hLv t z hz
      rw [hqz]; exact (hadj _).mpr rfl
    · intro t z hz y hy
      obtain ⟨n, _, x, tt, i, -, hqz, hadj⟩ := hLv t z hz
      rw [hqz]; exact (hadj y).mp hy
  -- a proper colouring of Q exists
  have hdeg1 : ∀ t z, z ∈ Lv t → deg Q z = 1 := by
    intro t z hz
    unfold deg; rw [Finset.card_eq_one]
    refine ⟨q z, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hD.uniq t z hz y, fun h => h ▸ hD.adj t z hz⟩
  have isCV : ∀ a b, E a b → ∃ t, a ∈ Lv t := by
    rintro a b (h | h | h)
    · obtain ⟨i, rfl⟩ := cyc_of_edge h
      exact ⟨0, by simp [Lv]⟩
    · obtain ⟨i, rfl⟩ := cyc_of_edge h
      exact ⟨1, by simp [Lv]⟩
    · obtain ⟨i, rfl⟩ := cyc_of_edge h
      exact ⟨2, by simp [Lv]⟩
  have hreach : ∀ v w (p : G.Walk v w), (∃ t, w ∈ Lv t) → ∃ c, Q.Reachable v c ∧ ∃ t, c ∈ Lv t := by
    intro v w p
    induction p with
    | nil => intro h; exact ⟨_, SimpleGraph.Reachable.refl _, h⟩
    | @cons a b c h p ih =>
      intro hw
      obtain ⟨d, hd, hdt⟩ := ih hw
      by_cases hEab : E a b
      · exact ⟨a, SimpleGraph.Reachable.refl _, isCV a b hEab⟩
      · exact ⟨d, (SimpleGraph.Adj.reachable (G := Q) ⟨h, hEab⟩).trans hd, hdt⟩
  obtain ⟨col0, hcol0⟩ := exists_pcol Q (fun v => (deg_mono (Q := Q) (fun a b (h : Q.Adj a b) => h.1) v).trans
    (deg_cubic hc v).le) (by
      intro v
      obtain ⟨p⟩ := hconn v (x₁ 0)
      obtain ⟨c, hc', t, hct⟩ := hreach v _ p ⟨0, by simp [Lv]⟩
      exact ⟨c, hc', by rw [hdeg1 t c hct]; omega⟩)
  obtain ⟨col, hcol, hgood⟩ := exists_good hD ⟨col0, hcol0⟩
  have hPO : ProperOn G col E :=
    ⟨hcol.symm, fun a b hab hEab => hcol.range a b ⟨hab, hEab⟩,
      fun a y z hy hz hyz h1 h2 => hcol.proper a y z ⟨hy, h1⟩ ⟨hz, h2⟩ hyz⟩
  have hBC : ∀ {n : ℕ} [NeZero n] (x : ZMod n → V) (tt : ZMod n → V) (t : Fin 3),
      (∀ z, z ∈ Lv t ↔ ∃ i, x i = z) → (∀ i, q (x i) = tt i) →
      (∀ i, G.Adj (x i) (tt i) ∧ tt i ≠ x (i - 1) ∧ tt i ≠ x (i + 1)) →
      BothClasses G col x := by
    intro n _ x tt t hmem hqx hti
    obtain ⟨⟨z, hz, e⟩, ⟨z', hz', e'⟩⟩ := hgood t
    obtain ⟨i, rfl⟩ := (hmem z).mp hz
    obtain ⟨j, rfl⟩ := (hmem z').mp hz'
    rw [hqx] at e e'
    exact ⟨⟨i, tt i, (hti i).1, (hti i).2.1, (hti i).2.2, e⟩,
      ⟨j, tt j, (hti j).1, (hti j).2.1, (hti j).2.2, e'⟩⟩
  have tadj : ∀ {n : ℕ} [NeZero n] (x : ZMod n → V) (tt : ZMod n → V) (i : ZMod n),
      G.neighborFinset (x i) = {x (i - 1), x (i + 1), tt i} ∧ tt i ≠ x (i - 1) ∧ tt i ≠ x (i + 1) →
      G.Adj (x i) (tt i) ∧ tt i ≠ x (i - 1) ∧ tt i ≠ x (i + 1) := by
    intro n _ x tt i h
    refine ⟨?_, h.2⟩
    have : tt i ∈ G.neighborFinset (x i) := by rw [h.1]; simp
    simpa using this
  refine ⟨col, hPO, ?_, ?_, ?_⟩
  · exact hBC x₁ t₁ 0 (fun z => by simp [Lv]) q1 (fun i => tadj x₁ t₁ i (ht₁ i))
  · exact hBC x₂ t₂ 1 (fun z => by simp [Lv]) q2 (fun i => tadj x₂ t₂ i (ht₂ i))
  · exact hBC x₃ t₃ 2 (fun z => by simp [Lv]) q3 (fun i => tadj x₃ t₃ i (ht₃ i))

/-- 3-connected ⇒ connected (for cubic graphs). -/
theorem preconnected_of_threeConn (hc : Cubic G) (h3 : ThreeConn G) : G.Preconnected := by
  intro a b
  obtain ⟨c, hc', hcb⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset a).card by
    rw [hc a]; norm_num) b
  have hca : c ≠ a := (G.ne_of_adj (by simpa using hc')).symm
  have := h3 c c ⟨a, ⟨hca.symm, hca.symm⟩⟩ ⟨b, ⟨hcb.symm, hcb.symm⟩⟩
  exact this.map (SimpleGraph.Embedding.induce _).toHom

/-- Second half of Theorem 1 (with Lemma B formalized): a 3-connected cubic graph with three pairwise disjoint cycles is a queens graph. -/
theorem queens_of_disjoint_cycles (hc : Cubic G) (h3 : ThreeConn G)
    {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {x₁ : ZMod n₁ → V} {x₂ : ZMod n₂ → V} {x₃ : ZMod n₃ → V}
    (hx₁ : IsCycle G n₁ x₁) (hx₂ : IsCycle G n₂ x₂) (hx₃ : IsCycle G n₃ x₃)
    (d12 : ∀ i j, x₁ i ≠ x₂ j) (d13 : ∀ i j, x₁ i ≠ x₃ j) (d23 : ∀ i j, x₂ i ≠ x₃ j) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧ (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) := by
  obtain ⟨col, hp, hb1, hb2, hb3⟩ :=
    lemmaB hc (preconnected_of_threeConn hc h3) hx₁ hx₂ hx₃ d12 d13 d23
  exact queens_of_three_cycles hc h3 hx₁ hx₂ hx₃ d12 d13 d23 hp hb1 hb2 hb3

/-- Second half of Theorem 1 (colouring): a 3-connected cubic graph with three pairwise disjoint cycles has a proper colouring with property T. -/
theorem colT_of_disjoint_cycles (hc : Cubic G) (h3 : ThreeConn G)
    {n₁ n₂ n₃ : ℕ} [NeZero n₁] [NeZero n₂] [NeZero n₃]
    {x₁ : ZMod n₁ → V} {x₂ : ZMod n₂ → V} {x₃ : ZMod n₃ → V}
    (hx₁ : IsCycle G n₁ x₁) (hx₂ : IsCycle G n₂ x₂) (hx₃ : IsCycle G n₃ x₃)
    (d12 : ∀ i j, x₁ i ≠ x₂ j) (d13 : ∀ i j, x₁ i ≠ x₃ j) (d23 : ∀ i j, x₂ i ≠ x₃ j) :
    ∃ col : V → V → ℕ, ProperCol G col ∧ PropT G col := by
  obtain ⟨col, hp, hb1, hb2, hb3⟩ :=
    lemmaB hc (preconnected_of_threeConn hc h3) hx₁ hx₂ hx₃ d12 d13 d23
  exact colT_of_three_cycles hc h3 hx₁ hx₂ hx₃ d12 d13 d23 hp hb1 hb2 hb3

end Queens
