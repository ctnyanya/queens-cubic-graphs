import Mathlib
import ColorB
import Cyc

/-!
# Moore bound: a cubic graph without short cycles has many vertices

Layer the vertices by distance from v. If every cycle has length ≥ L, then on layers with 2k + 3 ≤ L every vertex has exactly one neighbour in the previous layer
and none in its own layer, so it has 2 "children" in the next layer (v has 3), and different vertices have different children.
Hence L ≥ 2r + 1 gives at least 3·2^r − 2 vertices; L ≥ 2r + 2 also gives a nonempty layer r + 1, so at least 3·2^r − 1 vertices.
-/

open Finset Classical

namespace Queens

section moore

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

theorem exists_short_path {v x : W} (h : H.Reachable v x) :
    ∃ p : H.Walk v x, p.IsPath ∧ p.length = H.dist v x := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  refine ⟨p.bypass, p.bypass_isPath, le_antisymm ?_ (SimpleGraph.dist_le _)⟩
  rw [← hp]; exact p.length_bypass_le_length

theorem on_short_path {v x : W} (p : H.Walk v x) (hp : p.length = H.dist v x) {a : W}
    (ha : a ∈ p.support) : H.dist v a ≤ H.dist v x ∧ (H.dist v a = H.dist v x → a = x) := by
  have hs := p.take_spec ha
  have hl := congrArg SimpleGraph.Walk.length hs
  rw [SimpleGraph.Walk.length_append] at hl
  have h1 := SimpleGraph.dist_le (p.takeUntil a ha)
  constructor
  · omega
  · intro he
    exact SimpleGraph.Walk.eq_of_length_eq_zero (p := p.dropUntil a ha) (by omega)

theorem ext_path {v y x : W} (hy : H.Reachable v y) (hyx : H.Adj y x)
    (hd : H.dist v y ≤ H.dist v x) :
    ∃ p : H.Walk v y, p.length = H.dist v y ∧ (p.concat hyx).IsPath := by
  obtain ⟨p, hp, hl⟩ := exists_short_path hy
  refine ⟨p, hl, hp.concat ?_ hyx⟩
  intro hx
  obtain ⟨h1, h2⟩ := on_short_path p hl hx
  exact hyx.ne (h2 (le_antisymm h1 hd)).symm

variable {L : ℕ} (hg : ∀ (u : W) (c : H.Walk u u), c.IsCycle → L ≤ c.length)
include hg

/-- Two different neighbours in the previous layer ⇒ a cycle of length ≤ 2(d+1). -/
theorem two_parents {v x y y' : W} (hy : H.Reachable v y) (hy' : H.Reachable v y')
    (h1 : H.Adj y x) (h2 : H.Adj y' x) (hd : H.dist v y = H.dist v y')
    (hdx : H.dist v y < H.dist v x) (hne : y ≠ y') : L ≤ 2 * (H.dist v y + 1) := by
  obtain ⟨p, hpl, hp⟩ := ext_path hy h1 hdx.le
  obtain ⟨p', hpl', hp'⟩ := ext_path hy' h2 (hd ▸ hdx).le
  have hne' : p.concat h1 ≠ p'.concat h2 := by
    intro he; obtain ⟨hv, -⟩ := SimpleGraph.Walk.concat_inj he; exact hne hv
  obtain ⟨u, c, hc, hcl⟩ := short_cycle _ _ hp hp' hne'
  have := hg u c hc
  rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_concat] at hcl
  omega

/-- A neighbour in the same layer ⇒ a cycle of length ≤ 2d+1. -/
theorem same_layer {v x z : W} (hx : H.Reachable v x) (hz : H.Reachable v z) (hzx : H.Adj z x)
    (hd : H.dist v z = H.dist v x) : L ≤ 2 * H.dist v x + 1 := by
  obtain ⟨q, hq, hql⟩ := exists_short_path hx
  obtain ⟨p, hpl, hp⟩ := ext_path hz hzx hd.le
  have hne : q ≠ p.concat hzx := by
    intro he
    have := congrArg SimpleGraph.Walk.length he
    rw [SimpleGraph.Walk.length_concat] at this; omega
  obtain ⟨u, c, hc, hcl⟩ := short_cycle _ _ hq hp hne
  have := hg u c hc
  rw [SimpleGraph.Walk.length_concat] at hcl
  omega

/-- The "children" of a vertex in the next layer. -/
noncomputable def kids (H : SimpleGraph W) (v x : W) : Finset W :=
  univ.filter (fun c => H.Adj x c ∧ H.dist v c = H.dist v x + 1)

omit hg in
theorem exists_parent {v x : W} (hx : H.Reachable v x) (hk : 1 ≤ H.dist v x) :
    ∃ y, H.Adj x y ∧ H.Reachable v y ∧ H.dist v y + 1 = H.dist v x := by
  obtain ⟨p, -, hpl⟩ := exists_short_path hx
  cases hr : p.reverse with
  | nil => exact absurd hk (by simp)
  | @cons _ y _ h q =>
    have hl := congrArg SimpleGraph.Walk.length hr
    simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hl
    have hyr : H.Reachable v y := hx.trans h.reachable
    have h1 := SimpleGraph.dist_le q.reverse
    rw [SimpleGraph.Walk.length_reverse] at h1
    have h2 : H.dist v x ≤ H.dist v y + 1 := by
      rcases (h.symm).diff_dist_adj (u := v) with e | e | e <;> omega
    exact ⟨y, h, hyr, by omega⟩

theorem kids_card (h3 : ∀ x, deg H x = 3) {v x : W} (hx : H.Reachable v x)
    (hL : 2 * H.dist v x + 2 ≤ L) :
    (if H.dist v x = 0 then 3 else 2) ≤ (kids H v x).card := by
  have hN : (univ.filter (H.Adj x)).card = 3 := h3 x
  have hk : ∀ y, H.Adj x y → H.dist v y = H.dist v x + 1 ∨ H.dist v y + 1 = H.dist v x := by
    intro y hy
    have hyr : H.Reachable v y := hx.trans hy.reachable
    rcases hy.diff_dist_adj (u := v) with e | e | e
    · exact absurd (same_layer hg hx hyr hy.symm e) (by omega)
    · exact Or.inl e
    · right
      rcases Nat.eq_zero_or_pos (H.dist v x) with h0 | h0
      · exfalso
        have hxv := (hx.dist_eq_zero_iff).mp h0
        have hyv := (hyr.dist_eq_zero_iff).mp (by omega)
        exact hy.ne (hxv.symm.trans hyv)
      · omega
  split_ifs with h0
  · rw [← hN]
    apply card_le_card
    intro y hy
    simp only [kids, mem_filter, mem_univ, true_and] at hy ⊢
    refine ⟨hy, ?_⟩
    rcases hk y hy with e | e
    · exact e
    · omega
  · obtain ⟨p0, hp0, hp0r, hp0d⟩ := exists_parent hx (by omega)
    have hsub : univ.filter (H.Adj x) ⊆ insert p0 (kids H v x) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rw [mem_insert]
      rcases hk y hy with e | e
      · right; simp only [kids, mem_filter, mem_univ, true_and]; exact ⟨hy, e⟩
      · left
        by_contra hne
        have := two_parents hg (hx.trans hy.reachable) hp0r hy.symm hp0.symm (by omega)
          (by omega) hne
        omega
    have := card_le_card hsub
    have := card_insert_le p0 (kids H v x)
    omega

/-- Layer counting. -/
theorem layer_step (h3 : ∀ x, deg H x = 3) (v : W) (k : ℕ) (hL : 2 * k + 3 ≤ L) :
    (if k = 0 then 3 else 2) * (univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k)).card ≤
      (univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k + 1)).card := by
  set Ly := univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k)
  have hsub : Ly.biUnion (kids H v) ⊆
      univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k + 1) := by
    intro c hc
    simp only [Ly, mem_biUnion, mem_filter, mem_univ, true_and, kids] at hc ⊢
    obtain ⟨x, ⟨hx, hxk⟩, hxc, hcd⟩ := hc
    exact ⟨hx.trans hxc.reachable, by omega⟩
  have hdisj : (Ly : Set W).PairwiseDisjoint (kids H v) := by
    intro x hx x' hx' hne
    simp only [Ly, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    simp only [kids, mem_filter, mem_univ, true_and] at hc hc'
    have := two_parents hg hx.1 hx'.1 hc.1 hc'.1 (by omega) (by omega) hne
    omega
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj] at h1
  have h2 : ∑ x ∈ Ly, (if k = 0 then 3 else 2) ≤ ∑ x ∈ Ly, (kids H v x).card := by
    apply sum_le_sum
    intro x hx
    simp only [Ly, mem_filter, mem_univ, true_and] at hx
    have := kids_card hg h3 hx.1 (by omega)
    rw [hx.2] at this; exact this
  rw [sum_const, smul_eq_mul, mul_comm] at h2
  omega

/-- Moore bound. -/
theorem moore (h3 : ∀ x, deg H x = 3) (v : W) (r : ℕ) (hr : 1 ≤ r) :
    (2 * r + 1 ≤ L → 3 * 2 ^ r ≤ Fintype.card W + 2) ∧
    (2 * r + 2 ≤ L → 3 * 2 ^ r ≤ Fintype.card W + 1) := by
  set a : ℕ → ℕ := fun k => (univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k)).card with ha
  have a0 : a 0 = 1 := by
    simp only [ha]; rw [Finset.card_eq_one]; refine ⟨v, ?_⟩
    ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hx, h0⟩; exact ((hx.dist_eq_zero_iff).mp h0).symm
    · rintro rfl; exact ⟨SimpleGraph.Reachable.refl _, SimpleGraph.dist_self⟩
  have hsum : ∀ m, ∑ k ∈ range m, a k ≤ Fintype.card W := by
    intro m
    have hd : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => univ.filter (fun x => H.Reachable v x ∧ H.dist v x = k)) := by
      intro k _ k' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_univ, true_and] at hx hx'
      exact hne (hx.2.symm.trans hx'.2)
    rw [← card_biUnion hd]; exact card_le_univ _
  have hgrow : ∀ j, j < r → 2 * r + 1 ≤ L → 3 * 2 ^ j ≤ a (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _ hL
      have h : (if (0 : ℕ) = 0 then 3 else 2) * a 0 ≤ a (0 + 1) := layer_step hg h3 v 0 (by omega)
      simp only [↓reduceIte, a0] at h
      simpa using h
    | succ j ih =>
      intro hj hL
      have h : (if j + 1 = 0 then 3 else 2) * a (j + 1) ≤ a (j + 1 + 1) :=
        layer_step hg h3 v (j + 1) (by omega)
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
      have := ih (by omega) hL
      rw [pow_succ]; omega
  have htot : 2 * r + 1 ≤ L → ∀ j, j ≤ r → 3 * 2 ^ j ≤ (∑ k ∈ range (j + 1), a k) + 2 := by
    intro hL j
    induction j with
    | zero => intro _; simp [a0]
    | succ j ih =>
      intro hj
      rw [sum_range_succ, pow_succ]
      have := hgrow j (by omega) hL
      have := ih (by omega)
      omega
  refine ⟨fun hL => (htot hL r le_rfl).trans (by have := hsum (r + 1); omega), fun hL => ?_⟩
  have h1 := htot (by omega) r le_rfl
  -- layer r + 1 is nonempty
  have hr1 : 1 ≤ a (r + 1) := by
    have hpos := hgrow (r - 1) (by omega) (by omega)
    rw [show r - 1 + 1 = r by omega] at hpos
    obtain ⟨x, hx⟩ : (univ.filter (fun x => H.Reachable v x ∧ H.dist v x = r)).Nonempty := by
      rw [← card_pos]; simp only [ha] at hpos; have := Nat.one_le_two_pow (n := r - 1); omega
    simp only [mem_filter, mem_univ, true_and] at hx
    have hk := kids_card hg h3 hx.1 (by omega)
    simp only [hx.2, show r ≠ 0 by omega, ↓reduceIte] at hk
    obtain ⟨c, hc⟩ : (kids H v x).Nonempty := by rw [← card_pos]; omega
    simp only [kids, mem_filter, mem_univ, true_and] at hc
    show 0 < (univ.filter (fun x => H.Reachable v x ∧ H.dist v x = r + 1)).card
    rw [card_pos]
    exact ⟨c, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hx.1.trans hc.1.reachable, by omega⟩⟩
  have := hsum (r + 2)
  rw [sum_range_succ] at this
  omega

end moore

end Queens
