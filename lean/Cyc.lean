import Mathlib
import Main

/-!
# Representations of cycles and conversions; two different paths give a short cycle

* `CS H`: a cycle structure (a vertex set S with a successor permutation on S, adjacent, never going back). Easiest to transport when deleting vertices or smoothing degree-2 vertices.
* `cs_of_cycle`, `CS.exists_cycle`: conversions to and from `IsCycle` (cycles numbered by ZMod).
* `cycle_of_walk`: a Mathlib cycle walk ⇒ `IsCycle` of the same length.
* `short_cycle`: two different paths u → v ⇒ a cycle of length at most the sum of their lengths.
-/

open Finset Classical

namespace Queens

/-- Cycle structure. -/
structure CS {W : Type*} (H : SimpleGraph W) where
  S : Finset W
  succ : W → W
  mem : ∀ x ∈ S, succ x ∈ S
  inj : ∀ x ∈ S, ∀ y ∈ S, succ x = succ y → x = y
  adj : ∀ x ∈ S, H.Adj x (succ x)
  two : ∀ x ∈ S, succ (succ x) ≠ x
  ne : S.Nonempty

section conv

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- A ZMod-numbered cycle ⇒ a cycle structure (same vertex set). -/
theorem cs_of_cycle {n : ℕ} [NeZero n] {x : ZMod n → W} (hx : IsCycle H n x) :
    ∃ C : CS H, ∀ y, y ∈ C.S ↔ ∃ i, x i = y := by
  have two := two_ne_zero_zmod hx.three
  let succ : W → W := fun y => if h : ∃ i, x i = y then x (Classical.choose h + 1) else y
  have hs : ∀ i, succ (x i) = x (i + 1) := by
    intro i
    have h : ∃ j, x j = x i := ⟨i, rfl⟩
    simp only [succ, h, ↓reduceDIte]
    rw [hx.inj (Classical.choose_spec h)]
  refine ⟨⟨univ.image x, succ, ?_, ?_, ?_, ?_, ?_⟩, fun y => by simp⟩
  · intro y hy; simp only [mem_image, mem_univ, true_and] at hy ⊢
    obtain ⟨i, rfl⟩ := hy; exact ⟨i + 1, (hs i).symm⟩
  · intro y hy y' hy' he
    simp only [mem_image, mem_univ, true_and] at hy hy'
    obtain ⟨i, rfl⟩ := hy; obtain ⟨j, rfl⟩ := hy'
    rw [hs, hs] at he
    have := hx.inj he
    rw [show i = j by linear_combination this]
  · intro y hy; simp only [mem_image, mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy; rw [hs]; exact hx.adj i
  · intro y hy; simp only [mem_image, mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    rw [hs, hs]; intro he
    have := hx.inj he
    exact two (by linear_combination this)
  · exact ⟨x 0, by simp⟩

theorem iter_mem (C : CS H) {x : W} (hx : x ∈ C.S) : ∀ k, C.succ^[k] x ∈ C.S
  | 0 => hx
  | k + 1 => by rw [Function.iterate_succ_apply']; exact C.mem _ (iter_mem C hx k)

theorem iter_cancel (C : CS H) : ∀ k {a b : W}, a ∈ C.S → b ∈ C.S →
    C.succ^[k] a = C.succ^[k] b → a = b
  | 0, _, _, _, _, h => h
  | k + 1, a, b, ha, hb, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact iter_cancel C k ha hb (C.inj _ (iter_mem C ha k) _ (iter_mem C hb k) h)

/-- A cycle structure ⇒ a ZMod-numbered cycle (the successor orbit of a vertex). -/
theorem CS.exists_cycle (C : CS H) :
    ∃ (n : ℕ) (_ : NeZero n) (x : ZMod n → W), IsCycle H n x ∧ ∀ i, x i ∈ C.S := by
  obtain ⟨x0, hx0⟩ := C.ne
  set f := C.succ with hf
  have hper : ∃ m, 0 < m ∧ f^[m] x0 = x0 := by
    obtain ⟨k1, hk1, k2, hk2, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (C.S.card + 1)) (t := C.S) (f := fun k => f^[k] x0) (by simp)
      (fun k _ => iter_mem C hx0 k)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨k2 - k1, by omega, ?_⟩
      have : f^[k1] (f^[k2 - k1] x0) = f^[k1] x0 := by
        rw [← Function.iterate_add_apply, show k1 + (k2 - k1) = k2 by omega]; exact he.symm
      exact iter_cancel C k1 (iter_mem C hx0 _) hx0 this
    · refine ⟨k1 - k2, by omega, ?_⟩
      have : f^[k2] (f^[k1 - k2] x0) = f^[k2] x0 := by
        rw [← Function.iterate_add_apply, show k2 + (k1 - k2) = k1 by omega]; exact he
      exact iter_cancel C k2 (iter_mem C hx0 _) hx0 this
  set m := Nat.find hper with hm
  obtain ⟨hm0, hmx⟩ : 0 < m ∧ f^[m] x0 = x0 := Nat.find_spec hper
  have hmin : ∀ k, 0 < k → k < m → f^[k] x0 ≠ x0 := fun k hk hkm he =>
    Nat.find_min hper hkm ⟨hk, he⟩
  have hm3 : 3 ≤ m := by
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h
    · rw [h, Function.iterate_one] at hmx
      have := C.adj x0 hx0
      rw [← hf, hmx] at this
      exact absurd this (SimpleGraph.irrefl H)
    · rw [h, show f^[2] x0 = f (f x0) from rfl] at hmx
      exact absurd hmx (C.two x0 hx0)
    · exact h
  haveI : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have hmul : ∀ q, f^[m * q] x0 = x0 := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hmx, ih]
  have hmod : ∀ k, f^[k % m] x0 = f^[k] x0 := by
    intro k
    conv_rhs => rw [← Nat.mod_add_div k m, Function.iterate_add_apply, hmul]
  refine ⟨m, inferInstance, fun i => f^[i.val] x0, ⟨hm3, ?_, ?_⟩, fun i => iter_mem C hx0 _⟩
  · intro i j hij
    apply ZMod.val_injective
    by_contra hne
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    rcases lt_or_gt_of_ne hne with h | h
    · apply hmin (j.val - i.val) (by omega) (by omega)
      apply iter_cancel C i.val (iter_mem C hx0 _) hx0
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
      exact hij.symm
    · apply hmin (i.val - j.val) (by omega) (by omega)
      apply iter_cancel C j.val (iter_mem C hx0 _) hx0
      rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val by omega]
      exact hij
  · intro i
    show H.Adj (f^[i.val] x0) (f^[(i + 1).val] x0)
    rw [ZMod.val_add, ZMod.val_one, hmod, Function.iterate_succ_apply']
    exact C.adj _ (iter_mem C hx0 _)

/-- A Mathlib cycle walk ⇒ a ZMod-numbered cycle of the same length, all of whose vertices are on the walk. -/
theorem cycle_of_walk {u : W} {c : H.Walk u u} (hc : c.IsCycle) :
    ∃ (n : ℕ) (_ : NeZero n) (x : ZMod n → W), IsCycle H n x ∧ n = c.length ∧
      ∀ i, x i ∈ c.support := by
  have h3 := hc.isCircuit.three_le_length
  haveI : NeZero c.length := ⟨by omega⟩
  have : Fact (1 < c.length) := ⟨by omega⟩
  refine ⟨c.length, inferInstance, fun i => c.getVert i.val, ⟨h3, ?_, ?_⟩, rfl,
    fun i => c.getVert_mem_support _⟩
  · intro i j hij
    apply ZMod.val_injective
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  · intro i
    show H.Adj (c.getVert i.val) (c.getVert (i + 1).val)
    rw [ZMod.val_add, ZMod.val_one]
    have hi := ZMod.val_lt i
    by_cases h : i.val + 1 < c.length
    · rw [Nat.mod_eq_of_lt h]; exact c.adj_getVert_succ (by omega)
    · have he : i.val + 1 = c.length := by omega
      rw [he, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      have := c.adj_getVert_succ (show i.val < c.length by omega)
      rwa [he, SimpleGraph.Walk.getVert_length] at this

end conv

/-- Two different paths ⇒ a cycle of length at most the sum of their lengths. -/
theorem short_cycle {W : Type*} {H : SimpleGraph W} {a b : W} (p q : H.Walk a b) (hp : p.IsPath)
    (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ c.length ≤ p.length + q.length := by
  set K := SimpleGraph.fromEdgeSet {e | e ∈ p.edges ∨ e ∈ q.edges} with hK
  have hKle : K ≤ H := by
    intro x y hxy
    rw [hK, SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with h | h
    · exact p.adj_of_mem_edges h
    · exact q.adj_of_mem_edges h
  have hpK : ∀ e ∈ p.edges, e ∈ K.edgeSet := by
    intro e he
    rw [hK, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, H.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqK : ∀ e ∈ q.edges, e ∈ K.edgeSet := by
    intro e he
    rw [hK, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, H.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hnacyc : ¬ K.IsAcyclic := by
    intro hac
    apply hne
    have := (hac.subsingleton_path a b).elim ⟨p.transfer K hpK, hp.transfer hpK⟩
      ⟨q.transfer K hqK, hq.transfer hqK⟩
    have h2 : p.transfer K hpK = q.transfer K hqK := congrArg Subtype.val this
    have h3 := congrArg SimpleGraph.Walk.support h2
    rw [SimpleGraph.Walk.support_transfer, SimpleGraph.Walk.support_transfer] at h3
    exact SimpleGraph.Walk.ext_support h3
  obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnacyc
  refine ⟨u, c.mapLe hKle, hc.mapLe hKle, ?_⟩
  rw [SimpleGraph.Walk.length_mapLe, ← SimpleGraph.Walk.length_edges,
    ← SimpleGraph.Walk.length_edges p, ← SimpleGraph.Walk.length_edges q, ← List.length_append]
  have hnd := hc.isCircuit.isTrail.edges_nodup
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  intro e he
  rw [List.mem_toFinset] at he ⊢
  have := c.edges_subset_edgeSet he
  rw [hK, SimpleGraph.edgeSet_fromEdgeSet] at this
  rw [List.mem_append]; exact this.1

end Queens
