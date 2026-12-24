import Mathlib
import Main
import ColorB
import LemmaB
import Cyc
import Girth
import TwoCyc

/-!
# The three-cycle lemma and Theorem 1 (PROOF.md, Section 5)

In a cubic graph with at least 20 vertices a shortest cycle has length g with 2g + 8 ≤ N (Moore bound); deleting it leaves a graph with edges ≥ vertices + 4,
which has two more disjoint cycles. With three pairwise disjoint cycles, Lemmas A and B and Theorem 2.4 give a queens placement.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cycle of an induced subgraph is a cycle of the graph. -/
theorem isCycle_val {s : Set V} {n : ℕ} [NeZero n] {x : ZMod n → s}
    (hx : IsCycle (G.induce s) n x) : IsCycle G n (fun i => (x i).1) :=
  ⟨hx.three, fun i j h => hx.inj (Subtype.ext h), fun i => hx.adj i⟩

/-- Three-cycle lemma: a cubic graph with at least 20 vertices has three pairwise disjoint cycles. -/
theorem three_cycles (hc : Cubic G) (hn : 20 ≤ Fintype.card V) :
    ∃ (n₁ n₂ n₃ : ℕ) (_ : NeZero n₁) (_ : NeZero n₂) (_ : NeZero n₃)
      (x₁ : ZMod n₁ → V) (x₂ : ZMod n₂ → V) (x₃ : ZMod n₃ → V),
      IsCycle G n₁ x₁ ∧ IsCycle G n₂ x₂ ∧ IsCycle G n₃ x₃ ∧
      (∀ i j, x₁ i ≠ x₂ j) ∧ (∀ i j, x₁ i ≠ x₃ j) ∧ (∀ i j, x₂ i ≠ x₃ j) := by
  have h3' : ∀ x, deg G x = 3 := deg_cubic hc
  have hsum3 : ∑ x, deg G x = 3 * Fintype.card V := by simp [h3', mul_comm]
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hex : ∃ g, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = g := by
    obtain ⟨u, c, hcy⟩ := exists_walk_cycle (H := G) (by omega)
    exact ⟨_, u, c, hcy, rfl⟩
  obtain ⟨u0, c0, hc0, hc0l⟩ := Nat.find_spec hex
  have hg : ∀ (u : V) (c : G.Walk u u), c.IsCycle → Nat.find hex ≤ c.length :=
    fun u c hcy => Nat.find_min' hex ⟨u, c, hcy, rfl⟩
  obtain ⟨-, -, b7⟩ := girth_bound h3' hg u0
  have hg8 : 2 * Nat.find hex + 8 ≤ Fintype.card V := by
    by_cases h : 7 ≤ Nat.find hex
    · exact b7 h
    · omega
  obtain ⟨n₁, _, x₁, hx₁, hn₁, -⟩ := cycle_of_walk hc0
  set S := univ.image x₁ with hSdef
  have hScard : S.card = n₁ := by
    rw [hSdef, card_image_of_injective _ hx₁.inj, card_univ, ZMod.card]
  -- the graph after deleting the shortest cycle
  obtain ⟨C₂, C₃, hd⟩ := remove_cycle_two h3' S (by
      intro y hy
      rw [hSdef, mem_image] at hy
      obtain ⟨i, -, rfl⟩ := hy
      exact ⟨x₁ (i + 1), by simp [hSdef], x₁ (i - 1), by simp [hSdef], (cyc_ne hx₁ i).symm,
        hx₁.adj i, adj_prev hx₁ i⟩)
    (by rw [hScard, hn₁, hc0l]; exact hg8)
  obtain ⟨n₂, _, y₂, hy₂, hy₂S⟩ := C₂.exists_cycle
  obtain ⟨n₃, _, y₃, hy₃, hy₃S⟩ := C₃.exists_cycle
  refine ⟨n₁, n₂, n₃, inferInstance, inferInstance, inferInstance, x₁, fun i => (y₂ i).1,
    fun i => (y₃ i).1, hx₁, isCycle_val hy₂, isCycle_val hy₃, ?_, ?_, ?_⟩
  · intro i j h
    have h' : x₁ i = (y₂ j).1 := h
    exact (y₂ j).2 (by rw [← h', hSdef]; exact mem_image_of_mem _ (mem_univ i))
  · intro i j h
    have h' : x₁ i = (y₃ j).1 := h
    exact (y₃ j).2 (by rw [← h', hSdef]; exact mem_image_of_mem _ (mem_univ i))
  · intro i j h
    exact Finset.disjoint_left.mp hd (hy₂S i) (Subtype.ext h ▸ hy₃S j)

/-- Theorem 1: a 3-connected cubic graph with at least 20 vertices is a queens graph (adjacent ⟺ attacking, no three queens on a line). -/
theorem queens_of_large (hc : Cubic G) (h3 : ThreeConn G) (hn : 20 ≤ Fintype.card V) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧ (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) := by
  obtain ⟨n₁, n₂, n₃, _, _, _, x₁, x₂, x₃, hx₁, hx₂, hx₃, d12, d13, d23⟩ := three_cycles hc hn
  exact queens_of_disjoint_cycles hc h3 hx₁ hx₂ hx₃ d12 d13 d23

/-- Theorem 1 (colouring): a 3-connected cubic graph with at least 20 vertices has a proper colouring with property T. -/
theorem colT_of_large (hc : Cubic G) (h3 : ThreeConn G) (hn : 20 ≤ Fintype.card V) :
    ∃ col : V → V → ℕ, ProperCol G col ∧ PropT G col := by
  obtain ⟨n₁, n₂, n₃, _, _, _, x₁, x₂, x₃, hx₁, hx₂, hx₃, d12, d13, d23⟩ := three_cycles hc hn
  exact colT_of_disjoint_cycles hc h3 hx₁ hx₂ hx₃ d12 d13 d23

end Queens
