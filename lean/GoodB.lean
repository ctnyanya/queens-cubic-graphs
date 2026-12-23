import Mathlib
import Core
import ColorB
import KempeB

/-!
# The core of Lemma B: a colouring with the most good cycles makes all three cycles good

Three pairwise disjoint vertex sets Lv 0, Lv 1, Lv 2 (the vertices of the cycles), each with at least 3 vertices, each vertex having exactly one neighbour q z in Q.
Cycle t is good if the colours of these third edges include an axis colour and a diagonal colour. If cycle t is not good in a colouring with the most good cycles,
swap colours along the Kempe chain of the partner pair (1↔3, 2↔4) from each vertex z of t: cycle t becomes good, and unless the other end of the chain is the only member
of its class in another good cycle, the number of good cycles grows. There are at most 2 such critical vertices, and different z give different ones, contradicting |Lv t| ≥ 3.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Partner colour: 1 ↔ 3, 2 ↔ 4 (one axis, one diagonal). -/
def pt (c : ℕ) : ℕ := if c ≤ 2 then c + 2 else c - 2

theorem pt_facts : ∀ c ∈ [1,2,3,4], pt c ∈ [1,2,3,4] ∧ pt c ≠ c ∧ isA (pt c) = !isA c := by
  decide

theorem pt_disj : ∀ c ∈ [1,2,3,4], ∀ c' ∈ [1,2,3,4], isA c = isA c' → c ≠ c' →
    c' ≠ pt c ∧ pt c' ≠ c ∧ pt c' ≠ pt c := by decide

theorem mem4' {c : ℕ} (h : c ∈ ({1,2,3,4} : Finset ℕ)) : c ∈ [1,2,3,4] := by simpa using h

/-- Leaf data: three pairwise disjoint vertex sets, each with at least 3 vertices, every vertex having exactly one neighbour q z. -/
structure LeafData (Q : SimpleGraph V) (Lv : Fin 3 → Finset V) (q : V → V) : Prop where
  disj : ∀ s t, s ≠ t → Disjoint (Lv s) (Lv t)
  card3 : ∀ t, 3 ≤ (Lv t).card
  adj : ∀ t, ∀ z ∈ Lv t, Q.Adj z (q z)
  uniq : ∀ t, ∀ z ∈ Lv t, ∀ y, Q.Adj z y → y = q z

/-- Cycle t is good: its third edges have colours of both classes. -/
def Good (Lv : Fin 3 → Finset V) (q : V → V) (col : V → V → ℕ) (t : Fin 3) : Prop :=
  (∃ z ∈ Lv t, isA (col z (q z)) = true) ∧ (∃ z ∈ Lv t, isA (col z (q z)) = false)

variable {Q : SimpleGraph V} {Lv : Fin 3 → Finset V} {q : V → V} {col : V → V → ℕ}

/-- A leaf in a Kempe chain: its only edge is in the Kempe graph, so its Kempe degree is 1. -/
theorem leaf_kadj (hD : LeafData Q Lv q) (hc : PCol Q col) {a b : ℕ} {z v : V} {s t : Fin 3}
    (hz : z ∈ Lv t) (h0 : col z (q z) = a) (hv : v ∈ Lv s) (hS : (kG Q col a b).Reachable z v) :
    (kG Q col a b).Adj v (q v) := by
  by_cases hvz : v = z
  · subst hvz
    exact ⟨hD.adj t v hz, Or.inl h0, Or.inl (by rw [← hc.symm]; exact h0)⟩
  · obtain ⟨p⟩ := hS.symm
    cases p with
    | nil => exact absurd rfl hvz
    | cons h _ =>
      have := hD.uniq s v hv _ h.1
      rw [← this]; exact h

theorem leaf_kdeg (hD : LeafData Q Lv q) {a b : ℕ} {v : V} {s : Fin 3} (hv : v ∈ Lv s)
    (h : (kG Q col a b).Adj v (q v)) : deg (kG Q col a b) v = 1 := by
  unfold deg
  rw [Finset.card_eq_one]
  refine ⟨q v, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hy; exact hD.uniq s v hv y hy.1
  · rintro rfl; exact h

/-- A Kempe chain contains at most 2 leaves. -/
theorem leaves_in_chain (hD : LeafData Q Lv q) (hc : PCol Q col) {a b : ℕ} {z : V} {t : Fin 3}
    (hz : z ∈ Lv t) (h0 : col z (q z) = a) :
    ((univ.biUnion Lv).filter ((kG Q col a b).Reachable z)).card ≤ 2 := by
  refine (card_le_card ?_).trans (kempe_leaves hc a b z)
  intro v hv
  simp only [mem_filter, mem_biUnion, mem_univ, true_and] at hv ⊢
  obtain ⟨⟨s, hvs⟩, hS⟩ := hv
  exact ⟨hS, leaf_kdeg hD hvs (leaf_kadj hD hc hz h0 hvs hS)⟩

theorem no_three (hD : LeafData Q Lv q) (hc : PCol Q col) {a b : ℕ} {z : V} {t : Fin 3}
    (hz : z ∈ Lv t) (h0 : col z (q z) = a) {v1 v2 v3 : V} {s1 s2 s3 : Fin 3}
    (h1 : v1 ∈ Lv s1) (h2 : v2 ∈ Lv s2) (h3 : v3 ∈ Lv s3) (d12 : v1 ≠ v2) (d13 : v1 ≠ v3)
    (d23 : v2 ≠ v3) (r1 : (kG Q col a b).Reachable z v1) (r2 : (kG Q col a b).Reachable z v2)
    (r3 : (kG Q col a b).Reachable z v3) : False := by
  have hsub : ({v1, v2, v3} : Finset V) ⊆ (univ.biUnion Lv).filter ((kG Q col a b).Reachable z) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    rcases hv with rfl | rfl | rfl
    exacts [⟨⟨s1, h1⟩, r1⟩, ⟨⟨s2, h2⟩, r2⟩, ⟨⟨s3, h3⟩, r3⟩]
  have := card_le_card hsub
  rw [card_eq_three.mpr ⟨v1, v2, v3, d12, d13, d23, rfl⟩] at this
  have := leaves_in_chain hD hc (b := b) hz h0
  omega

/-- Colours of leaves after a swap: unchanged outside the chain; inside, the partner colours are exchanged (the class flips). -/
theorem swap_leaf_off {a b : ℕ} {S : V → Prop} {v : V} (hv : ¬ S v) :
    kswap col a b S v (q v) = col v (q v) := kswap_off hv

theorem swap_leaf_on (hD : LeafData Q Lv q) (hc : PCol Q col) {a : ℕ} {z v : V} {s t : Fin 3}
    (hz : z ∈ Lv t) (h0 : col z (q z) = a) (hv : v ∈ Lv s)
    (hS : (kG Q col a (pt a)).Reachable z v) :
    isA (kswap col a (pt a) ((kG Q col a (pt a)).Reachable z) v (q v)) = !isA (col v (q v)) := by
  have ha : a ∈ [1,2,3,4] := h0 ▸ mem4' (hc.range _ _ (hD.adj t z hz))
  obtain ⟨hpa, hne, hcls⟩ := pt_facts a ha
  have hk := leaf_kadj hD hc hz h0 hv hS
  have hq : (kG Q col a (pt a)).Reachable z (q v) := hS.trans hk.reachable
  have : kswap col a (pt a) ((kG Q col a (pt a)).Reachable z) v (q v) = sw a (pt a) (col v (q v)) := by
    simp [kswap, hS, hq]
  rw [this]
  rcases hk.2.1 with h | h
  · rw [h]; simp [sw, hcls]
  · rw [h]; simp only [sw, hne, ↓reduceIte]
    rw [hcls]; simp

/-- The core of Lemma B: there is a proper colouring in which all three cycles are good. -/
theorem exists_good (hD : LeafData Q Lv q) (hex : ∃ col, PCol Q col) :
    ∃ col, PCol Q col ∧ ∀ t, Good Lv q col t := by
  have hle3 : ∀ col : V → V → ℕ, (univ.filter (Good Lv q col)).card ≤ 3 :=
    fun col => (card_le_univ _).trans (by simp)
  obtain ⟨c0, hc0⟩ := hex
  obtain ⟨col, hc, hcv⟩ := Nat.findGreatest_spec (P := fun k => ∃ col, PCol Q col ∧
    (univ.filter (Good Lv q col)).card = k) (hle3 c0) ⟨c0, hc0, rfl⟩
  have hmax : ∀ col', PCol Q col' → (univ.filter (Good Lv q col')).card ≤
      (univ.filter (Good Lv q col)).card := by
    intro col' hc'
    rw [hcv]; exact Nat.le_findGreatest (hle3 col') ⟨col', hc', rfl⟩
  refine ⟨col, hc, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨t, ht⟩ := hall
  have hne : (Lv t).Nonempty := card_pos.mp (by have := hD.card3 t; omega)
  obtain ⟨z0, hz0⟩ := hne
  -- the third edges of cycle t are all in one class
  have hsame : ∀ z ∈ Lv t, isA (col z (q z)) = isA (col z0 (q z0)) := by
    intro z hz
    by_contra hb
    apply ht
    cases hβ : isA (col z0 (q z0)) <;> cases hz' : isA (col z (q z))
    · exact absurd (hz'.trans hβ.symm) hb
    · exact ⟨⟨z, hz, hz'⟩, ⟨z0, hz0, hβ⟩⟩
    · exact ⟨⟨z0, hz0, hβ⟩, ⟨z, hz, hz'⟩⟩
    · exact absurd (hz'.trans hβ.symm) hb
  -- critical vertices
  let critIn : Fin 3 → V → Prop := fun s v => v ∈ Lv s ∧ Good Lv q col s ∧
    ∀ v' ∈ Lv s, v' ≠ v → isA (col v' (q v')) ≠ isA (col v (q v))
  have hcl : ∀ (z : V) (a : ℕ), ∀ u v, (kG Q col a (pt a)).Reachable z u → Q.Adj u v →
      (col u v = a ∨ col u v = pt a) → (kG Q col a (pt a)).Reachable z v := by
    intro z a u v hu huv he
    exact hu.trans (SimpleGraph.Adj.reachable ⟨huv, he, by rw [hc.symm]; exact he⟩)
  have key : ∀ z ∈ Lv t, ∃ s v, critIn s v ∧ (kG Q col (col z (q z)) (pt (col z (q z)))).Reachable z v := by
    intro z hz
    by_contra hno
    push Not at hno
    set a := col z (q z) with ha_def
    set S := (kG Q col a (pt a)).Reachable z with hS_def
    have ha : a ∈ [1,2,3,4] := mem4' (hc.range _ _ (hD.adj t z hz))
    obtain ⟨hpa, hpne, -⟩ := pt_facts a ha
    have hc' := kswap_pcol hc hpne.symm (by simpa using ha) (by simpa using hpa) (hcl z a)
    have hm := hmax _ hc'
    -- cycle t becomes good after the swap
    have hzz : ∃ z'' ∈ Lv t, ¬ S z'' := by
      by_contra hn
      push Not at hn
      have hsub : Lv t ⊆ (univ.biUnion Lv).filter ((kG Q col a (pt a)).Reachable z) := by
        intro v hv
        simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨⟨t, hv⟩, hn v hv⟩
      have h1 := card_le_card hsub
      have h2 := leaves_in_chain hD hc (b := pt a) hz ha_def.symm
      have := hD.card3 t
      omega
    obtain ⟨z'', hz'', hzS⟩ := hzz
    have gt : Good Lv q (kswap col a (pt a) S) t := by
      have e1 := swap_leaf_on hD hc hz ha_def.symm hz (SimpleGraph.Reachable.refl z)
      have e2 : kswap col a (pt a) S z'' (q z'') = col z'' (q z'') := swap_leaf_off hzS
      have e3 := hsame z'' hz''
      have e4 := hsame z hz
      cases hβ : isA (col z0 (q z0))
      · refine ⟨⟨z, hz, ?_⟩, ⟨z'', hz'', ?_⟩⟩
        · rw [e1, e4, hβ]; rfl
        · rw [e2, e3, hβ]
      · refine ⟨⟨z'', hz'', ?_⟩, ⟨z, hz, ?_⟩⟩
        · rw [e2, e3, hβ]
        · rw [e1, e4, hβ]; rfl
    have gs : ∀ s, Good Lv q col s → Good Lv q (kswap col a (pt a) S) s := by
      intro s hgs
      have hst : s ≠ t := by rintro rfl; exact ht hgs
      have hzs : ∀ v ∈ Lv s, v ≠ z := by
        intro v hv hvz; subst hvz
        exact Finset.disjoint_left.mp (hD.disj s t hst) hv hz
      obtain ⟨⟨w1, hw1, e1⟩, ⟨w2, hw2, e2⟩⟩ := hgs
      have h12 : w1 ≠ w2 := by rintro rfl; rw [e1] at e2; exact absurd e2 (by decide)
      have hzSz : S z := SimpleGraph.Reachable.refl z
      -- not critical ⇒ another vertex of the same class
      have other : ∀ w ∈ Lv s, S w → ∃ w' ∈ Lv s, w' ≠ w ∧ isA (col w' (q w')) = isA (col w (q w)) := by
        intro w hw hSw
        have hnc := hno s w
        by_contra hn
        push Not at hn
        exact hnc ⟨hw, ⟨⟨w1, hw1, e1⟩, ⟨w2, hw2, e2⟩⟩, fun v' hv' hne' => hn v' hv' hne'⟩ hSw
      by_cases h1 : S w1
      · by_cases h2 : S w2
        · exact (no_three hD hc hz ha_def.symm hz hw1 hw2 (hzs w1 hw1).symm (hzs w2 hw2).symm h12
            hzSz h1 h2).elim
        · obtain ⟨w', hw', hne', he'⟩ := other w1 hw1 h1
          have hS' : ¬ S w' := fun hS' => no_three hD hc hz ha_def.symm hz hw1 hw' (hzs w1 hw1).symm
            (hzs w' hw').symm hne'.symm hzSz h1 hS'
          refine ⟨⟨w', hw', ?_⟩, ⟨w2, hw2, ?_⟩⟩
          · rw [swap_leaf_off hS', he', e1]
          · rw [swap_leaf_off h2, e2]
      · by_cases h2 : S w2
        · obtain ⟨w', hw', hne', he'⟩ := other w2 hw2 h2
          have hS' : ¬ S w' := fun hS' => no_three hD hc hz ha_def.symm hz hw2 hw' (hzs w2 hw2).symm
            (hzs w' hw').symm hne'.symm hzSz h2 hS'
          refine ⟨⟨w1, hw1, ?_⟩, ⟨w', hw', ?_⟩⟩
          · rw [swap_leaf_off h1, e1]
          · rw [swap_leaf_off hS', he', e2]
        · exact ⟨⟨w1, hw1, by rw [swap_leaf_off h1, e1]⟩, ⟨w2, hw2, by rw [swap_leaf_off h2, e2]⟩⟩
    have hsub : insert t (univ.filter (Good Lv q col)) ⊆
        univ.filter (Good Lv q (kswap col a (pt a) ((kG Q col a (pt a)).Reachable z))) := by
      intro s hs
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hs ⊢
      rcases hs with rfl | hs
      · exact gt
      · exact gs s hs
    have htn : t ∉ univ.filter (Good Lv q col) := by simpa using ht
    have := card_le_card hsub
    rw [card_insert_of_notMem htn] at this
    omega
  -- at most 2 critical vertices
  have hcrit1 : ∀ s, ((Lv s).filter (critIn s)).card ≤ 1 := by
    intro s
    rw [Finset.card_le_one]
    intro v hv v' hv'
    simp only [mem_filter] at hv hv'
    by_contra hvv
    obtain ⟨v'', hv'', hnot⟩ : ∃ v'' ∈ Lv s, v'' ∉ ({v, v'} : Finset V) := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      have := hD.card3 s
      have := card_le_two (a := v) (b := v')
      omega
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have a1 := hv.2.2.2 v' hv'.1 (Ne.symm hvv)
    have a2 := hv.2.2.2 v'' hv'' hnot.1
    have a3 := hv'.2.2.2 v'' hv'' hnot.2
    cases h1 : isA (col v (q v)) <;> cases h2 : isA (col v' (q v')) <;>
      cases h3 : isA (col v'' (q v'')) <;> simp_all
  set C := univ.filter (fun v => ∃ s, critIn s v) with hC
  have hCcard : C.card ≤ 2 := by
    have hsub : C ⊆ (univ.erase t).biUnion (fun s => (Lv s).filter (critIn s)) := by
      intro v hv
      simp only [hC, mem_filter, mem_univ, true_and] at hv
      obtain ⟨s, hs⟩ := hv
      have hst : s ≠ t := by rintro rfl; exact ht hs.2.1
      simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter]
      exact ⟨s, hst, hs.1, hs⟩
    have := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ s ∈ univ.erase t, ((Lv s).filter (critIn s)).card ≤ ∑ s ∈ univ.erase t, 1 :=
      sum_le_sum (fun s _ => hcrit1 s)
    have h3 : (univ.erase t).card = 2 := by rw [card_erase_of_mem (mem_univ t)]; simp
    simp only [sum_const, smul_eq_mul, mul_one, h3] at h2
    omega
  -- injectivity
  have hf : ∀ z, ∃ v, z ∈ Lv t → (∃ s, critIn s v) ∧
      (kG Q col (col z (q z)) (pt (col z (q z)))).Reachable z v := by
    intro z
    by_cases hz : z ∈ Lv t
    · obtain ⟨s, v, h1, h2⟩ := key z hz
      exact ⟨v, fun _ => ⟨⟨s, h1⟩, h2⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose f hf using hf
  have hmaps : ∀ z ∈ Lv t, f z ∈ C := by
    intro z hz; simp only [hC, mem_filter, mem_univ, true_and]; exact (hf z hz).1
  have hinj : Set.InjOn f (Lv t) := by
    intro z1 hz1 z2 hz2 he
    by_contra hne
    obtain ⟨⟨s, hcs⟩, hr1⟩ := hf z1 hz1
    obtain ⟨-, hr2⟩ := hf z2 hz2
    rw [← he] at hr2
    set v := f z1
    have hst : s ≠ t := by rintro rfl; exact ht hcs.2.1
    have hvz : ∀ z ∈ Lv t, v ≠ z := by
      intro z hz hvz
      exact Finset.disjoint_left.mp (hD.disj s t hst) hcs.1 (hvz ▸ hz)
    have hk1 := leaf_kadj hD hc hz1 rfl hcs.1 hr1
    have hk2 := leaf_kadj hD hc hz2 rfl hcs.1 hr2
    by_cases ha : col z1 (q z1) = col z2 (q z2)
    · rw [← ha] at hr2
      exact no_three hD hc hz1 rfl hz1 hz2 hcs.1 hne (hvz z1 hz1).symm (hvz z2 hz2).symm
        (SimpleGraph.Reachable.refl _) (hr1.trans hr2.symm) hr1
    · have hA1 := mem4' (hc.range _ _ (hD.adj t z1 hz1))
      have hA2 := mem4' (hc.range _ _ (hD.adj t z2 hz2))
      have hcls := (hsame z1 hz1).trans (hsame z2 hz2).symm
      obtain ⟨d1, d2, d3⟩ := pt_disj _ hA1 _ hA2 hcls ha
      rcases hk1.2.1 with e1 | e1 <;> rcases hk2.2.1 with e2 | e2 <;> rw [e1] at e2
      · exact ha e2
      · exact d2 e2.symm
      · exact d1 e2.symm
      · exact d3 e2.symm
  have := card_le_card_of_injOn f hmaps hinj
  have := hD.card3 t
  omega

end Queens
