import Mathlib
import ColorB
import GlueBase

/-!
# Graph theory for the induction

All graphs live on one vertex set V; the "support" is the set of vertices with an edge.
* `CubS`: every vertex has degree 0 or 3; `ConS`: the support is connected (stated with cuts: a vertex set with no edges leaving it either contains no support vertex
  or contains the whole support).
* `cutS G A`: the ordered pairs from A to outside A (the cut edges).
* Cubic, connected, and every proper subset has a cut of at least 3 edges ⇒ removing any two vertices leaves it connected (`cut3_closed`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The support: vertices with an edge. -/
noncomputable def spt (G : SimpleGraph V) : Finset V := univ.filter (fun x => ∃ y, G.Adj x y)

/-- Every vertex has degree 0 or 3. -/
def CubS (G : SimpleGraph V) : Prop := ∀ x, deg G x = 0 ∨ deg G x = 3

/-- No edge leaves B. -/
def Closed (G : SimpleGraph V) (B : Finset V) : Prop := ∀ x y, x ∈ B → y ∉ B → ¬ G.Adj x y

/-- The support is connected. -/
def ConS (G : SimpleGraph V) : Prop :=
  ∀ B : Finset V, Closed G B → (∀ x ∈ B, x ∉ spt G) ∨ spt G ⊆ B

/-- No triangle. -/
def TriFree {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

/-- The exceptional cases: K₄ (4 vertices) or K₃,₃ (6 vertices, no triangle). -/
def Bad (G : SimpleGraph V) : Prop := (spt G).card = 4 ∨ ((spt G).card = 6 ∧ TriFree G)

/-- The cut edges (ordered pairs from inside A to outside A). -/
noncomputable def cutS (G : SimpleGraph V) (A : Finset V) : Finset (V × V) :=
  univ.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2)

/-- A "side": a nonempty proper subset of the support. -/
def Side (G : SimpleGraph V) (A : Finset V) : Prop :=
  A ⊆ spt G ∧ A.Nonempty ∧ (spt G \ A).Nonempty

section basic
variable {G : SimpleGraph V}

theorem mem_spt {x : V} : x ∈ spt G ↔ ∃ y, G.Adj x y := by simp [spt]

theorem spt_of_adj {x y : V} (h : G.Adj x y) : x ∈ spt G := mem_spt.mpr ⟨y, h⟩

theorem spt_of_adj' {x y : V} (h : G.Adj x y) : y ∈ spt G := mem_spt.mpr ⟨x, h.symm⟩

theorem mem_nbr {x y : V} : y ∈ univ.filter (G.Adj x) ↔ G.Adj x y := by simp

theorem deg_le_of {x : V} {s : Finset V} (h : ∀ z, G.Adj x z → z ∈ s) : deg G x ≤ s.card :=
  card_le_card (fun z hz => h z (mem_nbr.mp hz))

theorem deg_eq_of {x : V} {s : Finset V} (h : ∀ z, G.Adj x z ↔ z ∈ s) : deg G x = s.card := by
  unfold deg; congr 1; ext z; rw [mem_nbr, h]

theorem le_deg_of {x : V} {s : Finset V} (h : ∀ z ∈ s, G.Adj x z) : s.card ≤ deg G x :=
  card_le_card (fun z hz => mem_nbr.mpr (h z hz))

theorem deg3 (hc : CubS G) {x : V} (hx : x ∈ spt G) : deg G x = 3 := by
  rcases hc x with h | h
  · obtain ⟨y, hy⟩ := mem_spt.mp hx
    exact absurd hy (deg_eq_zero h y)
  · exact h

/-- A vertex of degree 3 has exactly three distinct neighbours. -/
theorem nbr3' {x : V} (h : deg G x = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ z, G.Adj x z ↔ (z = a ∨ z = b ∨ z = c) := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp h
  refine ⟨a, b, c, hab, hac, hbc, fun z => ?_⟩
  rw [← mem_nbr, he]; simp

/-- Degree 3 and three known distinct neighbours ⇒ no other neighbours. -/
theorem nbr_of3 {x a b c : V} (h : deg G x = 3) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c := by
  intro z hz
  have hs : ({a, b, c} : Finset V) ⊆ univ.filter (G.Adj x) := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simpa
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have heq := eq_of_subset_of_card_le hs (by rw [hcard]; exact h.le)
  have : z ∈ ({a, b, c} : Finset V) := by rw [heq]; exact mem_nbr.mpr hz
  simpa using this

/-- Connected: a set with no edges leaving it that contains one support vertex contains the whole support. -/
theorem cons_all (hc : ConS G) {B : Finset V} (hB : Closed G B) {x : V} (hx : x ∈ B)
    (hxs : x ∈ spt G) : spt G ⊆ B := by
  rcases hc B hB with h | h
  · exact absurd hxs (h x hx)
  · exact h

theorem mem_cutS {A : Finset V} {p : V × V} :
    p ∈ cutS G A ↔ p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2 := by simp [cutS]

/-- An empty cut ⇒ not a side (connectivity). -/
theorem cut_pos (hc : ConS G) {A : Finset V} (hA : Side G A) : 0 < (cutS G A).card := by
  rw [Nat.pos_iff_ne_zero, Ne, card_eq_zero]
  intro h0
  have hcl : Closed G A := fun x y hx hy hxy => by
    have : (x, y) ∈ cutS G A := mem_cutS.mpr ⟨hx, hy, hxy⟩
    rw [h0] at this; simp at this
  obtain ⟨a, ha⟩ := hA.2.1
  obtain ⟨b, hb⟩ := hA.2.2
  rw [mem_sdiff] at hb
  exact hb.2 (cons_all hc hcl ha (hA.1 ha) hb.1)

end basic

section cut3
variable {G : SimpleGraph V}

theorem cut_le_two (A : Finset V) (s t : Finset V) (u v : V)
    (h : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x ∈ s ∧ y = u) ∨ (x ∈ t ∧ y = v)) :
    (cutS G A).card ≤ s.card + t.card := by
  calc (cutS G A).card ≤ (s ×ˢ {u} ∪ t ×ˢ {v}).card := by
        apply card_le_card
        intro p hp
        rw [mem_cutS] at hp
        rcases h p.1 p.2 hp.1 hp.2.1 hp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_union_left _ (mem_product.mpr ⟨h1, by simp [h2]⟩)
        · exact mem_union_right _ (mem_product.mpr ⟨h1, by simp [h2]⟩)
    _ ≤ (s ×ˢ {u}).card + (t ×ˢ {v}).card := card_union_le _ _
    _ = s.card + t.card := by simp

/-- Cubic, connected, every side has a cut of at least 3 edges ⇒ after removing u and v, every set closed under adjacency (within the rest)
    is empty or contains all of the rest. -/
theorem cut3_closed (hc : CubS G) (h3 : ∀ A, Side G A → 3 ≤ (cutS G A).card) (u v : V)
    (C : Finset V) (hCs : C ⊆ spt G) (huC : u ∉ C) (hvC : v ∉ C)
    (hcl : ∀ x y, x ∈ C → G.Adj x y → y ∈ C ∨ y = u ∨ y = v) :
    C = ∅ ∨ ∀ x ∈ spt G, x ≠ u → x ≠ v → x ∈ C := by
  by_contra hne
  push Not at hne
  obtain ⟨hC0, y0, hy0s, hy0u, hy0v, hy0C⟩ := hne
  obtain ⟨c0, hc0⟩ := hC0
  set D : Finset V := (spt G).filter (fun x => x ∉ C ∧ x ≠ u ∧ x ≠ v) with hD
  have memD : ∀ x, x ∈ D ↔ x ∈ spt G ∧ x ∉ C ∧ x ≠ u ∧ x ≠ v := by intro x; simp [hD]
  have hy0D : y0 ∈ D := (memD y0).mpr ⟨hy0s, hy0C, hy0u, hy0v⟩
  have hdisj : ∀ x, x ∈ C → x ∉ D := fun x hx h => ((memD x).mp h).2.1 hx
  have hclD : ∀ x y, x ∈ D → G.Adj x y → y ∈ D ∨ y = u ∨ y = v := by
    intro x y hx hxy
    obtain ⟨_, hxC, hxu, hxv⟩ := (memD x).mp hx
    by_cases hyC : y ∈ C
    · rcases hcl y x hyC hxy.symm with h | h | h
      · exact absurd h hxC
      · exact absurd h hxu
      · exact absurd h hxv
    · by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · by_cases hyv : y = v
        · exact Or.inr (Or.inr hyv)
        · exact Or.inl ((memD y).mpr ⟨spt_of_adj' hxy, hyC, hyu, hyv⟩)
  have sideC : Side G C := ⟨hCs, ⟨c0, hc0⟩, ⟨y0, mem_sdiff.mpr ⟨hy0s, hy0C⟩⟩⟩
  have sideD : Side G D := ⟨fun x hx => ((memD x).mp hx).1, ⟨y0, hy0D⟩,
    ⟨c0, mem_sdiff.mpr ⟨hCs hc0, hdisj c0 hc0⟩⟩⟩
  have cC := h3 C sideC
  have cD := h3 D sideD
  set aU := (C.filter (G.Adj u)).card
  set aV := (C.filter (G.Adj v)).card
  set bU := (D.filter (G.Adj u)).card
  set bV := (D.filter (G.Adj v)).card
  have kC : (cutS G C).card ≤ aU + aV := cut_le_two C _ _ u v (fun x y hx hy hxy => by
    rcases hcl x y hx hxy with h | h | h
    · exact absurd h hy
    · subst h; exact Or.inl ⟨mem_filter.mpr ⟨hx, hxy.symm⟩, rfl⟩
    · subst h; exact Or.inr ⟨mem_filter.mpr ⟨hx, hxy.symm⟩, rfl⟩)
  have kD : (cutS G D).card ≤ bU + bV := cut_le_two D _ _ u v (fun x y hx hy hxy => by
    rcases hclD x y hx hxy with h | h | h
    · exact absurd h hy
    · subst h; exact Or.inl ⟨mem_filter.mpr ⟨hx, hxy.symm⟩, rfl⟩
    · subst h; exact Or.inr ⟨mem_filter.mpr ⟨hx, hxy.symm⟩, rfl⟩)
  -- the degree of a vertex: its neighbours in C, in D and (possibly) the other vertex are disjoint
  have degb : ∀ w w', w' ∉ C → w' ∉ D →
      (C.filter (G.Adj w)).card + (D.filter (G.Adj w)).card + (if G.Adj w w' then 1 else 0) ≤ 3 := by
    intro w w' h1 h2
    have hd : deg G w ≤ 3 := by rcases hc w with h | h <;> omega
    have hsub : C.filter (G.Adj w) ∪ D.filter (G.Adj w) ∪
        (if G.Adj w w' then {w'} else ∅) ⊆ univ.filter (G.Adj w) := by
      intro z hz
      simp only [mem_union, mem_filter] at hz
      rcases hz with (h | h) | h
      · exact mem_nbr.mpr h.2
      · exact mem_nbr.mpr h.2
      · split_ifs at h with hh
        · rw [mem_singleton.mp h]; exact mem_nbr.mpr hh
        · simp at h
    have := card_le_card hsub
    rw [card_union_of_disjoint, card_union_of_disjoint] at this
    · split_ifs at this ⊢ with hh <;> simp at this ⊢ <;> unfold deg at hd <;> omega
    · rw [disjoint_left]; intro z hz hz'
      exact hdisj z (mem_filter.mp hz).1 (mem_filter.mp hz').1
    · rw [disjoint_left]; intro z hz hz'
      split_ifs at hz' with hh
      · rw [mem_singleton.mp hz'] at hz
        simp only [mem_union, mem_filter] at hz
        rcases hz with h | h
        · exact h1 h.1
        · exact h2 h.1
      · simp at hz'
  by_cases huv : u = v
  · subst huv
    have := degb u u huC (fun h => ((memD u).mp h).2.2.1 rfl)
    omega
  · have hvD : v ∉ D := fun h => ((memD v).mp h).2.2.2 rfl
    have huD : u ∉ D := fun h => ((memD u).mp h).2.2.1 rfl
    have du := degb u v hvC hvD
    have dv := degb v u huC huD
    have hsym : (if G.Adj u v then 1 else 0) = (if G.Adj v u then 1 else 0) := by
      by_cases h : G.Adj u v
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    -- add u (or v) to C
    have ins : ∀ w w', w ≠ w' → w ∉ C → w' ∉ C → w ∉ D → w' ∉ D →
        (∀ x y, x ∈ C → G.Adj x y → y ∈ C ∨ y = w ∨ y = w') →
        (∀ x, x ∈ spt G → x ∉ C → x ≠ w → x ≠ w' → x ∈ D) →
        0 < (C.filter (G.Adj w)).card →
        3 ≤ (C.filter (G.Adj w')).card + (D.filter (G.Adj w)).card + (if G.Adj w w' then 1 else 0) := by
      intro w w' hww hwC hw'C hwD hw'D hclw hDw hpos
      have hside : Side G (insert w C) := by
        refine ⟨fun z hz => ?_, ⟨w, mem_insert_self _ _⟩, ⟨y0, mem_sdiff.mpr ⟨hy0s, ?_⟩⟩⟩
        · rcases mem_insert.mp hz with h | h
          · obtain ⟨z', hz'⟩ := card_pos.mp hpos
            rw [h]; exact spt_of_adj (mem_filter.mp hz').2
          · exact hCs h
        · rw [mem_insert]; rintro (h | h)
          · exact hwD (h ▸ hy0D)
          · exact hy0C h
      have := h3 _ hside
      have hk : (cutS G (insert w C)).card ≤ (C.filter (G.Adj w')).card +
          ((D.filter (G.Adj w)).card + (if G.Adj w w' then 1 else 0)) := by
        calc (cutS G (insert w C)).card
            ≤ ((C.filter (G.Adj w')) ×ˢ {w'} ∪ ({w} ×ˢ (D.filter (G.Adj w)) ∪
                (if G.Adj w w' then {(w, w')} else ∅ : Finset (V × V)))).card := by
              apply card_le_card
              intro p hp
              rw [mem_cutS] at hp
              obtain ⟨h1, h2, h3'⟩ := hp
              rw [mem_insert] at h1 h2
              push Not at h2
              rcases h1 with h1 | h1
              · rw [h1] at h3'
                by_cases hw' : p.2 = w'
                · apply mem_union_right; apply mem_union_right
                  rw [if_pos (hw' ▸ h3')]; simp [Prod.ext_iff, h1, hw']
                · apply mem_union_right; apply mem_union_left
                  simp only [mem_product, mem_singleton, mem_filter]
                  refine ⟨h1, hDw p.2 (spt_of_adj' h3') h2.2 h2.1 hw', h3'⟩
              · rcases hclw p.1 p.2 h1 h3' with h | h | h
                · exact absurd h h2.2
                · exact absurd h h2.1
                · apply mem_union_left
                  simp only [mem_product, mem_singleton, mem_filter]
                  exact ⟨⟨h1, h ▸ h3'.symm⟩, h⟩
          _ ≤ ((C.filter (G.Adj w')) ×ˢ {w'}).card + (({w} ×ˢ (D.filter (G.Adj w))).card +
                ((if G.Adj w w' then {(w, w')} else ∅ : Finset (V × V))).card) := by
              refine (card_union_le _ _).trans ?_
              exact Nat.add_le_add_left (card_union_le _ _) _
          _ = _ := by
              congr 1; simp only [card_product, card_singleton, one_mul, mul_one]
              split_ifs <;> simp
      omega
    by_cases hau : 2 ≤ aU
    · have := ins u v huv huC hvC huD hvD hcl
        (fun x h1 h2 h3 h4 => (memD x).mpr ⟨h1, h2, h3, h4⟩) (by omega)
      rw [← hsym] at dv
      omega
    · have hcl' : ∀ x y, x ∈ C → G.Adj x y → y ∈ C ∨ y = v ∨ y = u := fun x y hx hxy => by
        rcases hcl x y hx hxy with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have := ins v u (Ne.symm huv) hvC huC hvD huD hcl'
        (fun x h1 h2 h3 h4 => (memD x).mpr ⟨h1, h2, h4, h3⟩) (by omega)
      rw [hsym] at du
      omega

end cut3

end Queens
