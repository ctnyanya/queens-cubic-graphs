import Mathlib
import ColorB
import Cyc
import Girth

/-!
# Two disjoint cycles (second step of the three-cycle lemma, PROOF.md Section 5)

A graph of maximum degree ≤ 3 with degree sum ≥ 2·(number of vertices) + 8 (edges ≥ vertices + 4) has two disjoint cycles.
Induction on the number of vertices: delete a vertex of degree ≤ 1; for a vertex of degree 2 whose neighbours are adjacent, take that triangle, and the rest still has a cycle;
if the neighbours are not adjacent, smooth the vertex out (replace its two edges by one); finally, in the cubic case, delete a shortest cycle (length ≤ N/2); the rest still has a cycle.
-/

open Finset Classical

namespace Queens

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}

/-- Transport a cycle structure along an injection (only the consecutive pairs of the cycle need to stay adjacent). -/
theorem cs_map {W' : Type*} {H' : SimpleGraph W'} (f : W' ↪ W) (C : CS H')
    (hf : ∀ a ∈ C.S, H.Adj (f a) (f (C.succ a))) :
    ∃ C' : CS H, ∀ y, y ∈ C'.S ↔ ∃ a ∈ C.S, f a = y := by
  let succ : W → W := fun y => if h : ∃ a ∈ C.S, f a = y then f (C.succ (Classical.choose h)) else y
  have hs : ∀ a ∈ C.S, succ (f a) = f (C.succ a) := by
    intro a ha
    have h : ∃ a' ∈ C.S, f a' = f a := ⟨a, ha, rfl⟩
    simp only [succ, h, ↓reduceDIte]
    rw [f.injective (Classical.choose_spec h).2]
  refine ⟨⟨C.S.map f, succ, ?_, ?_, ?_, ?_, ?_⟩, fun y => by simp⟩
  · intro y hy; rw [mem_map] at hy ⊢; obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨C.succ a, C.mem a ha, (hs a ha).symm⟩
  · intro y hy y' hy' he
    rw [mem_map] at hy hy'; obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨a', ha', rfl⟩ := hy'
    rw [hs a ha, hs a' ha'] at he
    rw [C.inj a ha a' ha' (f.injective he)]
  · intro y hy; rw [mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy
    rw [hs a ha]; exact hf a ha
  · intro y hy; rw [mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy
    rw [hs a ha, hs _ (C.mem a ha)]
    intro he; exact C.two a ha (f.injective he)
  · obtain ⟨a, ha⟩ := C.ne; exact ⟨f a, mem_map_of_mem f ha⟩

/-- Triangle. -/
theorem cs_triangle {u v w : W} (huv : H.Adj u v) (hvw : H.Adj v w) (hwu : H.Adj w u) :
    ∃ T : CS H, T.S = {u, v, w} := by
  have d1 : u ≠ v := huv.ne
  have d2 : v ≠ w := hvw.ne
  have d3 : w ≠ u := hwu.ne
  let succ : W → W := fun x => if x = u then v else if x = v then w else if x = w then u else x
  have su : succ u = v := by simp [succ]
  have sv : succ v = w := by simp [succ, d1.symm]
  have sw : succ w = u := by simp [succ, d3, d2.symm]
  refine ⟨⟨{u, v, w}, succ, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [su, sv, sw]
  · intro x hx y hy he; simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [su, sv, sw] at he <;> first | rfl | (exfalso; tauto)
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [su]; exact huv
    · rw [sv]; exact hvw
    · rw [sw]; exact hwu
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [su, sv]; exact d3
    · rw [sv, sw]; exact d1
    · rw [sw, su]; exact d2
  · exact ⟨u, by simp⟩

/-- Degrees in an induced subgraph are at most the original degrees. -/
theorem deg_induce_le (s : Set W) (x : s) : deg (H.induce s) x ≤ deg H x.1 := by
  unfold deg
  rw [← card_map (Function.Embedding.subtype _)]
  apply card_le_card
  intro y hy
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hy ⊢
  obtain ⟨b, hb, rfl⟩ := hy
  simpa using hb

/-- Smooth out a vertex v of degree 2 whose neighbours u, w are not adjacent: delete v, add the edge uw. -/
def supp (H : SimpleGraph W) (v u w : W) (huw : u ≠ w) : SimpleGraph {x // x ≠ v} where
  Adj a b := H.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u)
  symm := ⟨fun a b h => by
    rcases h with h | h | h
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨h.2, h.1⟩), Or.inr (Or.inl ⟨h.2, h.1⟩)]⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact SimpleGraph.irrefl H h
    · exact huw (h1.symm.trans h2)
    · exact huw (h2.symm.trans h1)⟩

/-- Smoothing keeps the degrees. -/
theorem deg_supp {v u w : W} (huw : u ≠ w) (hu : H.Adj v u) (hw : H.Adj v w)
    (hnv : ∀ y, H.Adj v y → y = u ∨ y = w) (hnuw : ¬ H.Adj u w) (a : {x // x ≠ v}) :
    deg (supp H v u w huw) a = deg H a.1 := by
  have hmem : ∀ y, y ∈ (univ.filter ((supp H v u w huw).Adj a)).map (Function.Embedding.subtype _) ↔
      y ≠ v ∧ (H.Adj a.1 y ∨ (a.1 = u ∧ y = w) ∨ (a.1 = w ∧ y = u)) := by
    intro y
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
    · rintro ⟨hy, h⟩; exact ⟨⟨y, hy⟩, h, rfl⟩
  have hvu : u ≠ v := hu.ne.symm
  have hvw : w ≠ v := hw.ne.symm
  unfold deg
  rw [← card_map (Function.Embedding.subtype _)]
  have key : ∀ p q, (p = u ∧ q = w) ∨ (p = w ∧ q = u) → a.1 = p → ¬ H.Adj p q → q ≠ v →
      (univ.filter ((supp H v u w huw).Adj a)).map (Function.Embedding.subtype _) =
        insert q ((univ.filter (H.Adj a.1)).erase v) := by
    intro p q hpq hap hnpq hqv
    ext y; rw [hmem]; simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hy, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hy, h⟩
      · left; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact absurd (h1.symm.trans hap) huw
      · left; rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (hap.symm.trans h1) huw
        · exact h2
    · rintro (rfl | ⟨hy, h⟩)
      · refine ⟨hqv, Or.inr ?_⟩
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hap, rfl⟩
        · exact Or.inr ⟨hap, rfl⟩
      · exact ⟨hy, Or.inl h⟩
  have hcount : ∀ p q, (p = u ∧ q = w) ∨ (p = w ∧ q = u) → a.1 = p → ¬ H.Adj p q → q ≠ v →
      H.Adj p v → ((univ.filter ((supp H v u w huw).Adj a)).map
        (Function.Embedding.subtype _)).card = (univ.filter (H.Adj a.1)).card := by
    intro p q hpq hap hnpq hqv hpv
    rw [key p q hpq hap hnpq hqv, card_insert_of_notMem, card_erase_of_mem]
    · have : 0 < (univ.filter (H.Adj a.1)).card := card_pos.mpr ⟨v, by simp [hap, hpv]⟩
      omega
    · simp [hap, hpv]
    · simp only [mem_erase, mem_filter, mem_univ, true_and, not_and]
      intro _ h; exact hnpq (hap ▸ h)
  by_cases hau : a.1 = u
  · exact hcount u w (Or.inl ⟨rfl, rfl⟩) hau hnuw hvw hu.symm
  · by_cases haw : a.1 = w
    · exact hcount w u (Or.inr ⟨rfl, rfl⟩) haw (fun h => hnuw h.symm) hvu hw.symm
    · congr 1
      ext y; rw [hmem]; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨-, h | ⟨h1, -⟩ | ⟨h1, -⟩⟩
        · exact h
        · exact absurd h1 hau
        · exact absurd h1 haw
      · intro h
        refine ⟨?_, Or.inl h⟩
        rintro rfl
        rcases hnv _ h.symm with h' | h'
        · exact hau h'
        · exact haw h'

/-- Lift a cycle of the smoothed graph back: if it uses the new edge uw, put v back in. -/
theorem lift_supp {v u w : W} (huw : u ≠ w) (hu : H.Adj v u) (hw : H.Adj v w)
    (C : CS (supp H v u w huw)) :
    ∃ C' : CS H, (∀ y ∈ C'.S, y = v ∨ ∃ a ∈ C.S, a.1 = y) ∧ (v ∈ C'.S → ∃ a ∈ C.S, a.1 = u) := by
  by_cases hE : ∃ a ∈ C.S, (a.1 = u ∧ (C.succ a).1 = w) ∨ (a.1 = w ∧ (C.succ a).1 = u)
  swap
  · obtain ⟨C', hC'⟩ := cs_map (Function.Embedding.subtype _) C (fun a ha => by
      rcases C.adj a ha with h | h | h
      · exact h
      · exact absurd ⟨a, ha, Or.inl h⟩ hE
      · exact absurd ⟨a, ha, Or.inr h⟩ hE)
    refine ⟨C', fun y hy => Or.inr ((hC' y).mp hy), fun hv => ?_⟩
    obtain ⟨a, -, ha⟩ := (hC' v).mp hv; exact absurd ha a.2
  obtain ⟨a0, ha0, hE0⟩ := hE
  set p := a0.1 with hp
  set q := (C.succ a0).1 with hq
  have hpq : (p = u ∧ q = w) ∨ (p = w ∧ q = u) := hE0
  have hpv : H.Adj v p := by rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [hu, hw]
  have hqv : H.Adj v q := by rcases hpq with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; exacts [hw, hu]
  have hpq' : p ≠ q := by rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exacts [huw, huw.symm]
  have hpne : p ≠ v := a0.2
  have hqne : q ≠ v := (C.succ a0).2
  have hb0 := C.mem a0 ha0
  let succ : W → W := fun y => if y = v then q else if y = p then v else
    if h : y ≠ v then (C.succ ⟨y, h⟩).1 else y
  have sv : succ v = q := by simp [succ]
  have sp : succ p = v := by simp [succ, hpne]
  have so : ∀ a : {x // x ≠ v}, a.1 ≠ p → succ a.1 = (C.succ a).1 := by
    intro a ha; simp [succ, a.2, ha]
  -- cycle edges other than the new one are edges of the original graph
  have hadj : ∀ a ∈ C.S, a.1 ≠ p → H.Adj a.1 (C.succ a).1 := by
    intro a ha hap
    rcases C.adj a ha with h | h | h
    · exact h
    · exfalso
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hap (h.1.trans h1.symm)
      · have e1 : a = C.succ a0 := Subtype.ext (h.1.trans h2.symm)
        have e2 : C.succ a = a0 := Subtype.ext (h.2.trans h1.symm)
        rw [e1] at e2; exact C.two a0 ha0 e2
    · exfalso
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : a = C.succ a0 := Subtype.ext (h.1.trans h2.symm)
        have e2 : C.succ a = a0 := Subtype.ext (h.2.trans h1.symm)
        rw [e1] at e2; exact C.two a0 ha0 e2
      · exact hap (h.1.trans h1.symm)
  have hmemS : ∀ y, y ∈ insert v (C.S.map (Function.Embedding.subtype _)) ↔
      y = v ∨ ∃ a ∈ C.S, a.1 = y := by intro y; simp
  refine ⟨⟨insert v (C.S.map (Function.Embedding.subtype _)), succ, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [hmemS] at hy ⊢
    rcases hy with rfl | ⟨a, ha, rfl⟩
    · rw [sv]; exact Or.inr ⟨_, hb0, rfl⟩
    · by_cases hap : a.1 = p
      · rw [hap, sp]; exact Or.inl rfl
      · rw [so a hap]; exact Or.inr ⟨_, C.mem a ha, rfl⟩
  · intro y hy y' hy' he
    rw [hmemS] at hy hy'
    have hval : ∀ a ∈ C.S, a.1 ≠ p → succ a.1 ≠ v ∧ succ a.1 ≠ q := by
      intro a ha hap
      rw [so a hap]
      refine ⟨(C.succ a).2, fun h => hap ?_⟩
      have : C.succ a = C.succ a0 := Subtype.ext h
      rw [C.inj a ha a0 ha0 this]
    rcases hy with rfl | ⟨a, ha, rfl⟩ <;> rcases hy' with rfl | ⟨a', ha', rfl⟩
    · rfl
    · rw [sv] at he
      by_cases hap : a'.1 = p
      · rw [hap, sp] at he; exact absurd he hqne
      · exact absurd he.symm (hval a' ha' hap).2
    · rw [sv] at he
      by_cases hap : a.1 = p
      · rw [hap, sp] at he; exact absurd he.symm hqne
      · exact absurd he (hval a ha hap).2
    · by_cases hap : a.1 = p <;> by_cases hap' : a'.1 = p
      · rw [hap, hap']
      · rw [hap, sp] at he; exact absurd he.symm (hval a' ha' hap').1
      · rw [hap', sp] at he; exact absurd he (hval a ha hap).1
      · rw [so a hap, so a' hap'] at he
        rw [C.inj a ha a' ha' (Subtype.ext he)]
  · intro y hy
    rw [hmemS] at hy
    rcases hy with rfl | ⟨a, ha, rfl⟩
    · rw [sv]; exact hqv
    · by_cases hap : a.1 = p
      · rw [hap, sp]; exact hpv.symm
      · rw [so a hap]; exact hadj a ha hap
  · intro y hy
    rw [hmemS] at hy
    rcases hy with rfl | ⟨a, ha, rfl⟩
    · rw [sv, show q = (C.succ a0).1 from rfl, so _ (fun h => hpq' h.symm)]
      exact (C.succ (C.succ a0)).2
    · by_cases hap : a.1 = p
      · rw [hap, sp, sv]; exact hpq'.symm
      · rw [so a hap]
        by_cases hbp : (C.succ a).1 = p
        · rw [hbp, sp]; exact fun h => a.2 h.symm
        · rw [so _ hbp]
          intro he; exact C.two a ha (Subtype.ext he)
  · exact ⟨v, mem_insert_self _ _⟩
  · intro y hy; exact (hmemS y).mp hy
  · intro _
    rcases hpq with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨a0, ha0, h1⟩
    · exact ⟨C.succ a0, hb0, h2⟩

theorem card_compl_sub (S : Finset W) :
    Fintype.card {x // x ∉ S} = Fintype.card W - S.card := by
  rw [Fintype.card_subtype, ← card_compl]; congr 1; ext x; simp

/-- Two disjoint cycles of an induced subgraph give two in the original graph. -/
theorem map_two {s : Set W} {C₁ C₂ : CS (H.induce s)} (hd : Disjoint C₁.S C₂.S) :
    ∃ D₁ D₂ : CS H, Disjoint D₁.S D₂.S := by
  obtain ⟨D₁, h₁⟩ := cs_map (H := H) (Function.Embedding.subtype _) C₁ (fun a ha => C₁.adj a ha)
  obtain ⟨D₂, h₂⟩ := cs_map (H := H) (Function.Embedding.subtype _) C₂ (fun a ha => C₂.adj a ha)
  refine ⟨D₁, D₂, Finset.disjoint_left.mpr fun y hy hy' => ?_⟩
  obtain ⟨a, ha, rfl⟩ := (h₁ y).mp hy
  obtain ⟨a', ha', he⟩ := (h₂ _).mp hy'
  have : a' = a := Subtype.ext he
  subst this
  exact Finset.disjoint_left.mp hd ha ha'

/-- If the degree sum is still ≥ 2 × number of vertices after deleting S, there is a cycle avoiding S. -/
theorem cycle_avoiding (S : Finset W) (hlt : S.card < Fintype.card W)
    (h : 2 * (Fintype.card W - S.card) + 2 * ∑ y ∈ S, deg H y ≤
      ∑ x, deg H x + ∑ y ∈ S, (S.filter (H.Adj y)).card) :
    ∃ C : CS H, ∀ y ∈ C.S, y ∉ S := by
  have hds := degsum_remove (H := H) S
  have hc := card_compl_sub S
  have hne : Nonempty {x // x ∉ S} := by
    rw [← Fintype.card_pos_iff]; omega
  obtain ⟨u, c, hcyc⟩ := exists_walk_cycle (H := H.induce {x | x ∉ S}) (by
    show 2 * Fintype.card {x // x ∉ S} ≤ ∑ x : {x // x ∉ S}, deg (H.induce {x | x ∉ S}) x
    omega)
  obtain ⟨n, _, x, hx, -, -⟩ := cycle_of_walk hcyc
  obtain ⟨C, -⟩ := cs_of_cycle hx
  obtain ⟨D, hD⟩ := cs_map (H := H) (Function.Embedding.subtype _) C (fun a ha => C.adj a ha)
  refine ⟨D, fun y hy => ?_⟩
  obtain ⟨a, -, rfl⟩ := (hD y).mp hy
  exact a.2

universe u

/-- Two disjoint cycles: maximum degree ≤ 3, degree sum ≥ 2 × number of vertices + 8. -/
theorem two_cycles_aux : ∀ (m : ℕ) (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    Fintype.card W = m → (∀ x, deg H x ≤ 3) → 2 * Fintype.card W + 8 ≤ ∑ x, deg H x →
    ∃ C₁ C₂ : CS H, Disjoint C₁.S C₂.S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W _ _ H hm h3 hD
  have hNpos : 0 < Fintype.card W := by
    by_contra h0
    have : ∑ x, deg H x = 0 := by
      rw [Finset.sum_eq_zero]; intro x _; exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) h0
    omega
  by_cases h1 : ∃ v, deg H v ≤ 1
  · -- delete a vertex of degree ≤ 1
    obtain ⟨v, hv⟩ := h1
    have hds := degsum_remove (H := H) {v}
    have hc := card_compl_sub (W := W) {v}
    simp only [sum_singleton, card_singleton] at hds hc
    have h0 : ({v} : Finset W).filter (H.Adj v) = ∅ := by
      ext y; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
      rintro rfl; exact SimpleGraph.irrefl H
    rw [h0, card_empty, add_zero] at hds
    obtain ⟨C₁, C₂, hd⟩ := ih (Fintype.card W - 1) (by omega) {x // x ∉ ({v} : Finset W)}
      (H.induce {x | x ∉ ({v} : Finset W)}) hc
      (fun x => by convert (deg_induce_le {x | x ∉ ({v} : Finset W)} x).trans (h3 _)) (by omega)
    exact map_two hd
  push Not at h1
  by_cases h2 : ∃ v, deg H v = 2
  · obtain ⟨v, hv⟩ := h2
    obtain ⟨u, w, huw, hN⟩ := Finset.card_eq_two.mp hv
    have hu : H.Adj v u := by
      have : u ∈ univ.filter (H.Adj v) := by rw [hN]; simp
      simpa using this
    have hw : H.Adj v w := by
      have : w ∈ univ.filter (H.Adj v) := by rw [hN]; simp
      simpa using this
    have hnv : ∀ y, H.Adj v y → y = u ∨ y = w := by
      intro y hy
      have : y ∈ univ.filter (H.Adj v) := by simpa using hy
      rw [hN] at this; simpa using this
    by_cases huw' : H.Adj u w
    · -- triangle
      obtain ⟨T, hT⟩ := cs_triangle hu.symm hw huw'.symm
      have hvu : v ≠ u := hu.ne
      have hvw : v ≠ w := hw.ne
      have hS3 : ({u, v, w} : Finset W).card = 3 := card_eq_three.mpr ⟨u, v, w, hvu.symm, huw, hvw, rfl⟩
      have hin : ∀ y ∈ ({u, v, w} : Finset W), 2 ≤ (({u, v, w} : Finset W).filter (H.Adj y)).card := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · refine le_trans (by rw [card_pair hvw]) (card_le_card (s := {v, w}) ?_)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hu.symm, huw']
        · refine le_trans (by rw [card_pair huw]) (card_le_card (s := {u, w}) ?_)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hu, hw]
        · refine le_trans (by rw [card_pair hvu.symm]) (card_le_card (s := {u, v}) ?_)
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [hw.symm, huw'.symm]
      have hA := sum_le_sum hin
      have hB : ∑ y ∈ ({u, v, w} : Finset W), deg H y ≤ ∑ y ∈ ({u, v, w} : Finset W), 3 :=
        sum_le_sum (fun y _ => h3 y)
      simp only [sum_const, hS3, smul_eq_mul] at hA hB
      have hBv : ∑ y ∈ ({u, v, w} : Finset W), deg H y ≤ 8 := by
        rw [sum_insert (by simp [hvu.symm, huw]), sum_insert (by simp [hvw]), sum_singleton, hv]
        have := h3 u; have := h3 w; omega
      obtain ⟨C, hC⟩ := cycle_avoiding (H := H) {u, v, w} (by
        rw [hS3]; by_contra hle; push Not at hle
        have : ∑ x, deg H x ≤ ∑ x : W, 3 := sum_le_sum (fun x _ => h3 x)
        simp only [sum_const, card_univ, smul_eq_mul] at this; omega) (by rw [hS3]; omega)
      refine ⟨T, C, Finset.disjoint_left.mpr fun y hy hy' => hC y hy' (hT ▸ hy)⟩
    · -- smooth out v
      have hdeg' := deg_supp huw hu hw hnv huw'
      have hsum : ∑ a : {x // x ≠ v}, deg (supp H v u w huw) a + 2 = ∑ x, deg H x := by
        rw [Finset.sum_congr rfl (fun a _ => hdeg' a)]
        rw [← Finset.sum_subtype (univ.erase v) (fun x => by simp) (deg H), ← hv,
          sum_erase_add _ _ (mem_univ v)]
      have hc : Fintype.card {x // x ≠ v} = Fintype.card W - 1 := by
        rw [Fintype.card_subtype, Finset.filter_ne' univ v, card_erase_of_mem (mem_univ v), card_univ]
      obtain ⟨C₁, C₂, hd⟩ := ih (Fintype.card W - 1) (by omega) {x // x ≠ v} (supp H v u w huw) hc
        (fun a => (hdeg' a).trans_le (h3 _)) (by omega)
      obtain ⟨D₁, hD₁, hv₁⟩ := lift_supp huw hu hw C₁
      obtain ⟨D₂, hD₂, hv₂⟩ := lift_supp huw hu hw C₂
      refine ⟨D₁, D₂, Finset.disjoint_left.mpr fun y hy hy' => ?_⟩
      rcases hD₁ y hy with rfl | ⟨a, ha, rfl⟩ <;> rcases hD₂ _ hy' with h | ⟨a', ha', he⟩
      · obtain ⟨a, ha, hau⟩ := hv₁ hy
        obtain ⟨a', ha', hau'⟩ := hv₂ hy'
        have : a = a' := Subtype.ext (hau.trans hau'.symm)
        subst this; exact Finset.disjoint_left.mp hd ha ha'
      · exact a'.2 he
      · exact a.2 h
      · have : a' = a := Subtype.ext he
        subst this; exact Finset.disjoint_left.mp hd ha ha'
  · -- cubic
    push Not at h2
    have h3' : ∀ x, deg H x = 3 := by
      intro x; have := h3 x; have := h1 x; have := h2 x; omega
    have hsum3 : ∑ x, deg H x = 3 * Fintype.card W := by
      simp [h3', sum_const, card_univ, mul_comm]
    have hN8 : 8 ≤ Fintype.card W := by omega
    have hne : Nonempty W := Fintype.card_pos_iff.mp hNpos
    have hex : ∃ g, ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ c.length = g := by
      obtain ⟨u, c, hc⟩ := exists_walk_cycle (H := H) (by omega)
      exact ⟨_, u, c, hc, rfl⟩
    obtain ⟨u0, c0, hc0, hc0l⟩ := Nat.find_spec hex
    have hg : ∀ (u : W) (c : H.Walk u u), c.IsCycle → Nat.find hex ≤ c.length :=
      fun u c hc => Nat.find_min' hex ⟨u, c, hc, rfl⟩
    have hg3 := hc0.isCircuit.three_le_length
    obtain ⟨b5, b6, b7⟩ := girth_bound h3' hg u0
    have h2g : 2 * Nat.find hex ≤ Fintype.card W := by
      rw [hc0l] at hg3
      rcases (show Nat.find hex ≤ 4 ∨ Nat.find hex = 5 ∨ Nat.find hex = 6 ∨ 7 ≤ Nat.find hex
        by omega) with h | h | h | h
      · omega
      · have := b5 h; omega
      · have := b6 h; omega
      · have := b7 h; omega
    obtain ⟨n, _, x, hx, hn, -⟩ := cycle_of_walk hc0
    obtain ⟨C, hC⟩ := cs_of_cycle hx
    set S := univ.image x with hSdef
    have hScard : S.card = n := by
      rw [hSdef, card_image_of_injective _ hx.inj, card_univ, ZMod.card]
    have hin : ∑ y ∈ S, 2 ≤ ∑ y ∈ S, (S.filter (H.Adj y)).card := by
      apply sum_le_sum
      intro y hy
      rw [hSdef, mem_image] at hy
      obtain ⟨i, -, rfl⟩ := hy
      refine le_trans (by rw [card_pair (cyc_ne hx i).symm]) (card_le_card (s := {x (i + 1), x (i - 1)}) ?_)
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [hSdef, hx.adj i]
      · simp [hSdef, adj_prev hx i]
    have hdS : ∑ y ∈ S, deg H y = 3 * S.card := by simp [h3', mul_comm]
    simp only [sum_const, smul_eq_mul] at hin
    obtain ⟨D, hD'⟩ := cycle_avoiding (H := H) S (by rw [hScard]; omega) (by
      rw [hdS, hScard]; rw [hScard] at hin; rw [← hc0l, ← hn] at h2g; omega)
    refine ⟨C, D, Finset.disjoint_left.mpr fun y hy hy' => hD' y hy' ?_⟩
    rw [hSdef, mem_image]
    obtain ⟨i, rfl⟩ := (hC y).mp hy
    exact ⟨i, mem_univ _, rfl⟩

theorem two_cycles {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (h3 : ∀ x, deg H x ≤ 3) (hD : 2 * Fintype.card W + 8 ≤ ∑ x, deg H x) :
    ∃ C₁ C₂ : CS H, Disjoint C₁.S C₂.S :=
  two_cycles_aux _ W H rfl h3 hD

/-- Deleting a "cycle-like" vertex set S (every vertex has two neighbours in S) from a cubic graph with 2|S| + 8 ≤ N leaves a graph with two disjoint cycles. -/
theorem remove_cycle_two (h3 : ∀ x, deg H x = 3) (S : Finset W)
    (hS : ∀ y ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ H.Adj y a ∧ H.Adj y b)
    (hg : 2 * S.card + 8 ≤ Fintype.card W) :
    ∃ C₁ C₂ : CS (H.induce {x | x ∉ S}), Disjoint C₁.S C₂.S := by
  have hds := degsum_remove (H := H) S
  have hcard := card_compl_sub S
  have hin : ∑ y ∈ S, 2 ≤ ∑ y ∈ S, (S.filter (H.Adj y)).card := by
    apply sum_le_sum
    intro y hy
    obtain ⟨a, ha, b, hb, hab, h1, h2⟩ := hS y hy
    refine le_trans (by rw [card_pair hab]) (card_le_card (s := {a, b}) ?_)
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [ha, h1]
    · simp [hb, h2]
  have hdS : ∑ y ∈ S, deg H y = 3 * S.card := by simp [h3, mul_comm]
  have hsum3 : ∑ x, deg H x = 3 * Fintype.card W := by simp [h3, mul_comm]
  simp only [sum_const, smul_eq_mul] at hin
  exact two_cycles (W := {x // x ∉ S}) (H.induce {x | x ∉ S})
    (fun x => by convert (deg_induce_le {x | x ∉ S} x).trans (le_of_eq (h3 _)))
    (by
      show 2 * Fintype.card {x // x ∉ S} + 8 ≤ ∑ x : {x // x ∉ S}, deg (H.induce {x | x ∉ S}) x
      omega)

end Queens
