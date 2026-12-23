import Mathlib

/-!
# Tools for Lemma B: existence of a proper 4-edge-colouring, and Kempe swaps

* `exists_pcol`: a graph of maximum degree ≤ 3 in which every vertex can reach a vertex of degree ≤ 2 has a proper 4-edge-colouring
  (delete an edge at a vertex of degree ≤ 2, colour the rest by induction, put the edge back: at most 3 colours are taken).
* `kswap_pcol`: swapping colours a and b on a vertex set closed under {a, b}-edges keeps the colouring proper.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A proper 4-edge-colouring of the graph Q (colours 1..4). -/
structure PCol (Q : SimpleGraph V) (col : V → V → ℕ) : Prop where
  symm : ∀ a b, col a b = col b a
  range : ∀ a b, Q.Adj a b → col a b ∈ ({1,2,3,4} : Finset ℕ)
  proper : ∀ a y z, Q.Adj a y → Q.Adj a z → y ≠ z → col a y ≠ col a z

/-- Degree. -/
noncomputable def deg (Q : SimpleGraph V) (x : V) : ℕ := (univ.filter (Q.Adj x)).card

/-- The number of ordered adjacent pairs (twice the number of edges). -/
noncomputable def npairs (Q : SimpleGraph V) : ℕ :=
  (univ.filter (fun p : V × V => Q.Adj p.1 p.2)).card

theorem deg_eq_zero {Q : SimpleGraph V} {y : V} (hy : deg Q y = 0) (z : V) : ¬ Q.Adj y z := by
  intro h
  have : z ∈ univ.filter (Q.Adj y) := Finset.mem_filter.mpr ⟨mem_univ _, h⟩
  rw [deg, Finset.card_eq_zero] at hy
  rw [hy] at this; simp at this

/-- Delete the edge yw. -/
def delE (Q : SimpleGraph V) (y w : V) : SimpleGraph V where
  Adj a b := Q.Adj a b ∧ ¬ ((a = y ∧ b = w) ∨ (a = w ∧ b = y))
  symm := ⟨fun a b h => ⟨h.1.symm, fun h' => h.2 (by tauto)⟩⟩
  loopless := ⟨fun a h => SimpleGraph.irrefl Q h.1⟩

theorem eq_of_reach_deg_zero {Q : SimpleGraph V} {x y : V} (h : Q.Reachable x y)
    (hy : deg Q y = 0) : x = y := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => rfl
  | cons h' _ => exact absurd h' (deg_eq_zero hy _)

/-- Along a walk, either the deleted edge is never used, or we stop at the first of its ends that we reach. -/
theorem reach_split {Q : SimpleGraph V} (y w : V) {x t : V} (p : Q.Walk x t) :
    ∃ c, (delE Q y w).Reachable x c ∧ (c = t ∨ c = y ∨ c = w) := by
  induction p with
  | nil => exact ⟨_, SimpleGraph.Reachable.refl _, Or.inl rfl⟩
  | @cons a b t' h p ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    by_cases hs : (a = y ∧ b = w) ∨ (a = w ∧ b = y)
    · rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨a, SimpleGraph.Reachable.refl _, Or.inr (Or.inl h1)⟩
      · exact ⟨a, SimpleGraph.Reachable.refl _, Or.inr (Or.inr h1)⟩
    · refine ⟨c, ?_, hc'⟩
      have hadj : (delE Q y w).Adj a b := ⟨h, hs⟩
      exact hadj.reachable.trans hc

theorem exists_pcol_aux : ∀ (m : ℕ) (Q : SimpleGraph V), npairs Q = m → (∀ x, deg Q x ≤ 3) →
    (∀ x, ∃ y, Q.Reachable x y ∧ deg Q y ≤ 2) → ∃ col, PCol Q col := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Q hm h3 hr
  by_cases hE : ∃ a b, Q.Adj a b
  swap
  · push Not at hE
    exact ⟨fun _ _ => 1, fun _ _ => rfl, fun a b h => absurd h (hE a b),
      fun a y _ h => absurd h (hE a y)⟩
  obtain ⟨x0, y0, h0⟩ := hE
  obtain ⟨y, hxy, hy⟩ := hr x0
  have hy1 : deg Q y ≠ 0 := by
    intro hz
    have := eq_of_reach_deg_zero hxy hz
    subst this
    exact deg_eq_zero hz y0 h0
  obtain ⟨w, hw⟩ : ∃ w, Q.Adj y w := by
    by_contra hn
    push Not at hn
    apply hy1
    rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _; exact hn z
  have hyw : y ≠ w := Q.ne_of_adj hw
  set Q' := delE Q y w with hQ'
  have adj' : ∀ a b, Q'.Adj a b ↔ Q.Adj a b ∧ ¬ ((a = y ∧ b = w) ∨ (a = w ∧ b = y)) :=
    fun a b => Iff.rfl
  have hle : ∀ x, deg Q' x ≤ deg Q x := fun x => card_le_card (fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact ((adj' x z).mp hz).1)
  have hdy : deg Q' y + 1 = deg Q y := by
    have : univ.filter (Q'.Adj y) = (univ.filter (Q.Adj y)).erase w := by
      ext z
      rw [mem_filter, mem_erase, mem_filter, adj']
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨fun h => h2 (Or.inl ⟨rfl, h⟩), mem_univ _, h1⟩
      · rintro ⟨h1, -, h2⟩; refine ⟨mem_univ _, h2, ?_⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩); exact h1 h; exact hyw h
    rw [deg, deg, this, card_erase_of_mem (by simpa using hw)]
    have : 0 < (univ.filter (Q.Adj y)).card := card_pos.mpr ⟨w, by simpa using hw⟩
    omega
  have hdw : deg Q' w + 1 = deg Q w := by
    have : univ.filter (Q'.Adj w) = (univ.filter (Q.Adj w)).erase y := by
      ext z
      rw [mem_filter, mem_erase, mem_filter, adj']
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨fun h => h2 (Or.inr ⟨rfl, h⟩), mem_univ _, h1⟩
      · rintro ⟨h1, -, h2⟩; refine ⟨mem_univ _, h2, ?_⟩
        rintro (⟨h, -⟩ | ⟨-, h⟩); exact hyw h.symm; exact h1 h
    rw [deg, deg, this, card_erase_of_mem (by simpa using hw.symm)]
    have : 0 < (univ.filter (Q.Adj w)).card := card_pos.mpr ⟨y, by simpa using hw.symm⟩
    omega
  have hlt : npairs Q' < npairs Q := by
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(y, w), by simpa using hw, ?_⟩
      simp [adj']
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ((adj' _ _).mp hp).1
  have h3' : ∀ x, deg Q' x ≤ 3 := fun x => (hle x).trans (h3 x)
  have hr' : ∀ x, ∃ c, Q'.Reachable x c ∧ deg Q' c ≤ 2 := by
    intro x
    obtain ⟨y', hxy', hy'⟩ := hr x
    obtain ⟨p⟩ := hxy'
    obtain ⟨c, hc, hc'⟩ := reach_split y w p
    refine ⟨c, hc, ?_⟩
    rcases hc' with rfl | rfl | rfl
    · exact (hle _).trans hy'
    · omega
    · have := h3 c; omega
  obtain ⟨col', hcol'⟩ := ih _ (hm ▸ hlt) Q' rfl h3' hr'
  set F : Finset ℕ := (univ.filter (Q'.Adj y)).image (col' y) ∪
    (univ.filter (Q'.Adj w)).image (col' w) with hF
  have hFc : F.card ≤ 3 := by
    have a1 : ((univ.filter (Q'.Adj y)).image (col' y)).card ≤ deg Q' y := card_image_le
    have a2 : ((univ.filter (Q'.Adj w)).image (col' w)).card ≤ deg Q' w := card_image_le
    have a3 : F.card ≤ ((univ.filter (Q'.Adj y)).image (col' y)).card +
        ((univ.filter (Q'.Adj w)).image (col' w)).card := card_union_le _ _
    have := h3 w
    omega
  obtain ⟨c0, hc0, hc0F⟩ : ∃ c0 ∈ ({1,2,3,4} : Finset ℕ), c0 ∉ F := by
    by_contra hn
    push Not at hn
    have := card_le_card (show ({1,2,3,4} : Finset ℕ) ⊆ F from fun c hc => hn c hc)
    have h4 : ({1,2,3,4} : Finset ℕ).card = 4 := rfl
    omega
  have inF : ∀ a z, (a = y ∨ a = w) → Q'.Adj a z → col' a z ∈ F := by
    rintro a z (rfl | rfl) h
    · exact mem_union_left _ (mem_image_of_mem _ (by simpa using h))
    · exact mem_union_right _ (mem_image_of_mem _ (by simpa using h))
  refine ⟨fun a b => if (a = y ∧ b = w) ∨ (a = w ∧ b = y) then c0 else col' a b, ?_, ?_, ?_⟩
  · intro a b
    by_cases h1 : (a = y ∧ b = w) ∨ (a = w ∧ b = y)
    · have h2 : (b = y ∧ a = w) ∨ (b = w ∧ a = y) := by tauto
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ((b = y ∧ a = w) ∨ (b = w ∧ a = y)) := by tauto
      simp only [h1, h2, ↓reduceIte]; exact hcol'.symm a b
  · intro a b hab
    by_cases h1 : (a = y ∧ b = w) ∨ (a = w ∧ b = y)
    · simp only [h1, ↓reduceIte]; exact hc0
    · simp only [h1, ↓reduceIte]; exact hcol'.range a b ((adj' a b).mpr ⟨hab, h1⟩)
  · intro a y1 z1 h1 h2 hne
    by_cases c1 : (a = y ∧ y1 = w) ∨ (a = w ∧ y1 = y)
    · by_cases c2 : (a = y ∧ z1 = w) ∨ (a = w ∧ z1 = y)
      · exfalso; apply hne
        rcases c1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases c2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · rw [hb, hb']
        · exact absurd (ha.symm.trans ha') hyw
        · exact absurd (ha'.symm.trans ha) hyw
        · rw [hb, hb']
      · simp only [c1, c2, ↓reduceIte]
        have hz : Q'.Adj a z1 := (adj' a z1).mpr ⟨h2, c2⟩
        have ha : a = y ∨ a = w := by rcases c1 with ⟨h, -⟩ | ⟨h, -⟩; exact Or.inl h; exact Or.inr h
        intro he; exact hc0F (he ▸ inF a z1 ha hz)
    · by_cases c2 : (a = y ∧ z1 = w) ∨ (a = w ∧ z1 = y)
      · simp only [c1, c2, ↓reduceIte]
        have hz : Q'.Adj a y1 := (adj' a y1).mpr ⟨h1, c1⟩
        have ha : a = y ∨ a = w := by rcases c2 with ⟨h, -⟩ | ⟨h, -⟩; exact Or.inl h; exact Or.inr h
        intro he; exact hc0F (he ▸ inF a y1 ha hz)
      · simp only [c1, c2, ↓reduceIte]
        exact hcol'.proper a y1 z1 ((adj' a y1).mpr ⟨h1, c1⟩) ((adj' a z1).mpr ⟨h2, c2⟩) hne

theorem exists_pcol (Q : SimpleGraph V) (h3 : ∀ x, deg Q x ≤ 3)
    (hr : ∀ x, ∃ y, Q.Reachable x y ∧ deg Q y ≤ 2) : ∃ col, PCol Q col :=
  exists_pcol_aux _ Q rfl h3 hr

/-! ## Kempe swaps -/

/-- Swap the colours a and b. -/
def sw (a b c : ℕ) : ℕ := if c = a then b else if c = b then a else c

theorem sw_inj {a b : ℕ} (hab : a ≠ b) {c d : ℕ} (h : sw a b c = sw a b d) : c = d := by
  unfold sw at h; split_ifs at h <;> omega

theorem sw_mem {a b c : ℕ} (ha : a ∈ ({1,2,3,4} : Finset ℕ)) (hb : b ∈ ({1,2,3,4} : Finset ℕ))
    (hc : c ∈ ({1,2,3,4} : Finset ℕ)) : sw a b c ∈ ({1,2,3,4} : Finset ℕ) := by
  unfold sw; split_ifs <;> assumption

theorem sw_eq {a b c : ℕ} (h1 : c ≠ a) (h2 : c ≠ b) : sw a b c = c := by simp [sw, h1, h2]

/-- Swap the colours a and b inside the vertex set S. -/
noncomputable def kswap (col : V → V → ℕ) (a b : ℕ) (S : V → Prop) : V → V → ℕ :=
  fun p y => if S p ∧ S y then sw a b (col p y) else col p y

theorem kswap_at {Q : SimpleGraph V} {col : V → V → ℕ} {a b : ℕ} {S : V → Prop}
    (hS : ∀ u v, S u → Q.Adj u v → (col u v = a ∨ col u v = b) → S v) {p y : V} (hp : S p)
    (hy : Q.Adj p y) : kswap col a b S p y = sw a b (col p y) := by
  unfold kswap
  by_cases h : S y
  · simp [hp, h]
  · have h1 : col p y ≠ a := fun e => h (hS p y hp hy (Or.inl e))
    have h2 : col p y ≠ b := fun e => h (hS p y hp hy (Or.inr e))
    simp [h, sw_eq h1 h2]

theorem kswap_off {col : V → V → ℕ} {a b : ℕ} {S : V → Prop} {p y : V} (hp : ¬ S p) :
    kswap col a b S p y = col p y := by
  simp [kswap, hp]

theorem kswap_pcol {Q : SimpleGraph V} {col : V → V → ℕ} (hc : PCol Q col) {a b : ℕ} (hab : a ≠ b)
    (ha : a ∈ ({1,2,3,4} : Finset ℕ)) (hb : b ∈ ({1,2,3,4} : Finset ℕ)) {S : V → Prop}
    (hS : ∀ u v, S u → Q.Adj u v → (col u v = a ∨ col u v = b) → S v) :
    PCol Q (kswap col a b S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p y; unfold kswap
    by_cases h : S p ∧ S y
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hc.symm]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), hc.symm]
  · intro p y h
    unfold kswap
    split_ifs
    · exact sw_mem ha hb (hc.range p y h)
    · exact hc.range p y h
  · intro p y z hy hz hyz
    by_cases hp : S p
    · rw [kswap_at hS hp hy, kswap_at hS hp hz]
      exact fun e => hc.proper p y z hy hz hyz (sw_inj hab e)
    · rw [kswap_off hp, kswap_off hp]; exact hc.proper p y z hy hz hyz

end Queens
