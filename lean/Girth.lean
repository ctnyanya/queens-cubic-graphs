import Mathlib
import ColorB
import Cyc
import Moore

/-!
# The length of a shortest cycle; degree sums after deleting vertices

* `girth_bound`: in a cubic graph a shortest cycle of length g satisfies g = 5 ⇒ N ≥ 10, g = 6 ⇒ N ≥ 12, g ≥ 7 ⇒ N ≥ 2g + 8.
* `degsum_remove`: after deleting a vertex set S (the induced subgraph on the rest), degree sum = old degree sum − 2·(degree sum of S) + (ordered adjacent pairs inside S).
-/

open Finset Classical

namespace Queens

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

/-- Degree sum = 2 × number of edges. -/
theorem degsum_eq (H : SimpleGraph W) : ∑ x, deg H x = 2 * H.edgeFinset.card := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl; intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, deg]; congr 1; ext y; simp

/-- Degree sum ≥ 2 × number of vertices ⇒ a cycle (for a nonempty vertex set). -/
theorem exists_walk_cycle [Nonempty W] (h : 2 * Fintype.card W ≤ ∑ x, deg H x) :
    ∃ (u : W) (c : H.Walk u u), c.IsCycle := by
  apply SimpleGraph.exists_isCycle_of_card_le
  rw [degsum_eq] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

theorem pow_bound : ∀ r, 4 ≤ r → 4 * r + 14 ≤ 3 * 2 ^ r
  | 4, _ => by norm_num
  | r + 5, _ => by
    have := pow_bound (r + 4) (by omega)
    rw [pow_succ]; omega

/-- A shortest cycle of a cubic graph is short. -/
theorem girth_bound (h3 : ∀ x, deg H x = 3) {g : ℕ}
    (hg : ∀ (u : W) (c : H.Walk u u), c.IsCycle → g ≤ c.length) (v : W) :
    (g = 5 → 10 ≤ Fintype.card W) ∧ (g = 6 → 12 ≤ Fintype.card W) ∧
    (7 ≤ g → 2 * g + 8 ≤ Fintype.card W) := by
  have heven : Even (Fintype.card W) := by
    have h := degsum_eq H
    simp only [h3, sum_const, card_univ, smul_eq_mul] at h
    rw [Nat.even_iff]; omega
  obtain ⟨k, hk⟩ := heven
  refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_⟩
  · have := (moore hg h3 v 2 (by norm_num)).1 (by omega); norm_num at this; omega
  · have := (moore hg h3 v 2 (by norm_num)).2 (by omega); norm_num at this; omega
  · set r := (g - 1) / 2 with hr
    have h1 := (moore hg h3 v r (by omega)).1 (by omega)
    by_cases hr4 : 4 ≤ r
    · have := pow_bound r hr4; omega
    · have hr3 : r = 3 := by omega
      by_cases hg7 : g = 7
      · rw [hr3] at h1; norm_num at h1; omega
      · have h2 := (moore hg h3 v r (by omega)).2 (by omega)
        rw [hr3] at h2; norm_num at h2; omega

/-- The degree sum after deleting a vertex set S. -/
theorem degsum_remove (S : Finset W) :
    ∑ x : {x // x ∉ S}, deg (H.induce {x | x ∉ S}) x + 2 * ∑ y ∈ S, deg H y =
      ∑ x, deg H x + ∑ y ∈ S, (S.filter (H.Adj y)).card := by
  have hdeg : ∀ x : {x // x ∉ S}, deg (H.induce {x | x ∉ S}) x =
      ((univ.filter (H.Adj x.1)).filter (· ∉ S)).card := by
    intro x
    unfold deg
    apply Finset.card_bij (fun y _ => y.1)
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨by simpa using hy, y.2⟩
    · intro y _ y' _ h; exact Subtype.ext h
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨⟨z, hz.2⟩, by simpa using hz.1, rfl⟩
  have hsub : ∑ x : {x // x ∉ S}, deg (H.induce {x | x ∉ S}) x =
      ∑ x ∈ univ.filter (· ∉ S), ((univ.filter (H.Adj x)).filter (· ∉ S)).card := by
    rw [Finset.sum_congr rfl (fun x _ => hdeg x)]
    exact (Finset.sum_subtype (univ.filter (· ∉ S)) (by simp)
      (fun x => ((univ.filter (H.Adj x)).filter (· ∉ S)).card)).symm
  rw [hsub]
  -- expand with indicator functions
  have e1 : ∀ x, deg H x = ((univ.filter (H.Adj x)).filter (· ∉ S)).card + (S.filter (H.Adj x)).card := by
    intro x
    unfold deg
    rw [← card_union_of_disjoint]
    · congr 1; ext y; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [disjoint_left]; intro y hy hy'; simp only [mem_filter] at hy hy'; exact hy.2 hy'.1
  have hall : ∑ x, deg H x = ∑ x ∈ univ.filter (· ∉ S), deg H x + ∑ y ∈ S, deg H y := by
    rw [← sum_filter_add_sum_filter_not univ (· ∉ S)]
    congr 1
    apply sum_congr (by ext; simp) (fun _ _ => rfl)
  have hout : ∑ x ∈ univ.filter (· ∉ S), deg H x =
      ∑ x ∈ univ.filter (· ∉ S), ((univ.filter (H.Adj x)).filter (· ∉ S)).card +
      ∑ x ∈ univ.filter (· ∉ S), (S.filter (H.Adj x)).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun x _ => e1 x)
  have hin : ∑ y ∈ S, deg H y = ∑ y ∈ S, ((univ.filter (H.Adj y)).filter (· ∉ S)).card +
      ∑ y ∈ S, (S.filter (H.Adj y)).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => e1 y)
  have hcross : ∑ x ∈ univ.filter (· ∉ S), (S.filter (H.Adj x)).card =
      ∑ y ∈ S, ((univ.filter (H.Adj y)).filter (· ∉ S)).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ.filter (· ∉ S)) (t := S) (r := H.Adj)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    apply sum_congr rfl; intro y _
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [H.adj_comm]; tauto
  omega

end Queens
