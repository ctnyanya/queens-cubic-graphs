import Mathlib
import ColorB

/-!
# A Kempe chain contains at most 2 vertices of degree 1

The Kempe graph keeps only the edges of colour a or b; every vertex has degree ≤ 2 in it. A connected component with m vertices has at least m − 1 edges,
so the degree sum = 2 × edges ≥ 2m − 2, while the degree sum ≤ 2m − (number of vertices of degree 1); hence at most 2 vertices of degree 1.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Kempe graph: the edges of colour a or b. -/
def kG (Q : SimpleGraph V) (col : V → V → ℕ) (a b : ℕ) : SimpleGraph V where
  Adj u v := Q.Adj u v ∧ (col u v = a ∨ col u v = b) ∧ (col v u = a ∨ col v u = b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => SimpleGraph.irrefl Q h.1⟩

variable {Q : SimpleGraph V} {col : V → V → ℕ}

theorem kdeg_le (hc : PCol Q col) (a b : ℕ) (v : V) : deg (kG Q col a b) v ≤ 2 := by
  unfold deg
  have hsub : ((univ.filter ((kG Q col a b).Adj v)).image (col v)) ⊆ {a, b} := by
    intro c hc'
    simp only [mem_image, mem_filter, mem_univ, true_and] at hc'
    obtain ⟨u, h, rfl⟩ := hc'
    rcases h.2.1 with h | h <;> simp [h]
  have hinj : Set.InjOn (col v) (univ.filter ((kG Q col a b).Adj v)) := by
    intro u hu u' hu' he
    by_contra hne
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    exact hc.proper v u u' hu.1 hu'.1 hne he
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans card_le_two

theorem kempe_leaves (hc : PCol Q col) (a b : ℕ) (z : V) :
    (univ.filter (fun v => (kG Q col a b).Reachable z v ∧ deg (kG Q col a b) v = 1)).card ≤ 2 := by
  set K := kG Q col a b with hK
  set T : Finset V := univ.filter (K.Reachable z) with hT
  have hsupp : (K.connectedComponentMk z).supp = (↑T : Set V) := by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      hT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hconn : (K.induce (↑T : Set V)).Connected := by
    rw [← hsupp]; exact (K.connectedComponentMk z).maximal_connected_induce_supp.1
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have hs := (K.induce (↑T : Set V)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : (↑T : Set V), (K.induce (↑T : Set V)).degree v = deg K v.1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, deg]
    apply Finset.card_bij (fun u _ => u.1)
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      simpa using hu
    · intro u _ u' _ h; exact Subtype.ext h
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      have hwT : w ∈ (↑T : Set V) := by
        have hv := v.2
        simp only [hT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
        exact hv.trans hw.reachable
      exact ⟨⟨w, hwT⟩, by rw [SimpleGraph.mem_neighborFinset]; simpa using hw, rfl⟩
  have hsum : ∑ v : (↑T : Set V), (K.induce (↑T : Set V)).degree v = ∑ v ∈ T, deg K v := by
    rw [Finset.sum_congr rfl (fun v _ => hdeg v)]
    exact Finset.sum_coe_sort T (deg K)
  have hcardT : Nat.card (↑T : Set V) = T.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardE : Nat.card (K.induce (↑T : Set V)).edgeSet =
      #(K.induce (↑T : Set V)).edgeFinset := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hleaf : univ.filter (fun v => K.Reachable z v ∧ deg K v = 1) = T.filter (fun v => deg K v = 1) := by
    rw [hT, filter_filter]
  rw [hleaf]
  have hpt : ∀ v ∈ T, deg K v + (if deg K v = 1 then 1 else 0) ≤ 2 := by
    intro v _
    have := kdeg_le hc a b v
    split_ifs <;> omega
  have hb := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul] at hb
  have hzT : z ∈ T := by simp [hT]
  have hTpos : 0 < T.card := card_pos.mpr ⟨z, hzT⟩
  rw [hcardT, hcardE] at h1
  rw [hsum] at hs
  simp only [Nat.cast_id] at hb
  omega

end Queens
