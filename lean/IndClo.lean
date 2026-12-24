import Mathlib
import ColorB
import GlueBase
import GlueCut
import GlueSub
import GlueSide
import IndBase
import IndGraph

/-!
# A side of a 2-edge cut and its closure

`Cut2 G A a₁ b₁ a₂ b₂`: the edges leaving A are exactly a₁b₁ and a₂b₂ (a₁ ≠ a₂; b₁ may equal b₂,
which is the case of a bridge side with its interface removed). If a₁ and a₂ are not adjacent, the closure `clo` = the edges inside A plus a₁a₂:
its support is A, it is cubic and connected (`spt_clo`, `cubs_clo`, `cons_clo`).
`sideV`: the edges inside A plus a new vertex v joined to a₁ and a₂ (the closure with v inserted into a₁a₂).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Cut2 (G : SimpleGraph V) (A : Finset V) (a₁ b₁ a₂ b₂ : V) : Prop where
  a1 : a₁ ∈ A
  a2 : a₂ ∈ A
  b1 : b₁ ∉ A
  b2 : b₂ ∉ A
  e1 : G.Adj a₁ b₁
  e2 : G.Adj a₂ b₂
  ne : a₁ ≠ a₂
  cut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂)

/-- The closure. -/
def clo (G : SimpleGraph V) (A : Finset V) (a₁ a₂ : V) (h : a₁ ≠ a₂) : SimpleGraph V :=
  addE (restr G A) a₁ a₂ h

theorem clo_adj {G : SimpleGraph V} {A : Finset V} {a₁ a₂ : V} {h : a₁ ≠ a₂} {x y : V} :
    (clo G A a₁ a₂ h).Adj x y ↔ (G.Adj x y ∧ x ∈ A ∧ y ∈ A) ∨ (x = a₁ ∧ y = a₂) ∨ (x = a₂ ∧ y = a₁) :=
  Iff.rfl

/-- The edges inside A plus a new vertex v joined to a₁ and a₂. -/
def sideV (G : SimpleGraph V) (A : Finset V) (a₁ a₂ v : V) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ x ∈ A ∧ y ∈ A) ∨ (x = v ∧ y ≠ v ∧ (y = a₁ ∨ y = a₂)) ∨
    (y = v ∧ x ≠ v ∧ (x = a₁ ∨ x = a₂))
  symm := ⟨fun x y h => by
    rcases h with h | h | h
    · exact Or.inl ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h
    · exact SimpleGraph.irrefl G h.1
    · exact h.2.1 h.1
    · exact h.2.1 h.1⟩

theorem sideV_adj {G : SimpleGraph V} {A : Finset V} {a₁ a₂ v x y : V} :
    (sideV G A a₁ a₂ v).Adj x y ↔ (G.Adj x y ∧ x ∈ A ∧ y ∈ A) ∨
      (x = v ∧ y ≠ v ∧ (y = a₁ ∨ y = a₂)) ∨ (y = v ∧ x ≠ v ∧ (x = a₁ ∨ x = a₂)) := Iff.rfl

theorem restr_adj {G : SimpleGraph V} {A : Finset V} {x y : V} :
    (restr G A).Adj x y ↔ G.Adj x y ∧ x ∈ A ∧ y ∈ A := Iff.rfl

section cut2
variable {G : SimpleGraph V} {A : Finset V} {a₁ b₁ a₂ b₂ : V}

/-- A non-interface vertex has all its neighbours inside A. -/
theorem Cut2.inner (h : Cut2 G A a₁ b₁ a₂ b₂) {x y : V} (hx : x ∈ A) (h1 : x ≠ a₁) (h2 : x ≠ a₂)
    (hxy : G.Adj x y) : y ∈ A := by
  by_contra hy
  rcases h.cut x y hx hy hxy with ⟨e, _⟩ | ⟨e, _⟩
  · exact h1 e
  · exact h2 e

/-- a₁ has only one neighbour outside A, namely b₁. -/
theorem Cut2.out1 (h : Cut2 G A a₁ b₁ a₂ b₂) {y : V} (hy : y ∉ A) (hxy : G.Adj a₁ y) : y = b₁ := by
  rcases h.cut a₁ y h.a1 hy hxy with ⟨_, e⟩ | ⟨e, _⟩
  · exact e
  · exact absurd e h.ne

theorem Cut2.out2 (h : Cut2 G A a₁ b₁ a₂ b₂) {y : V} (hy : y ∉ A) (hxy : G.Adj a₂ y) : y = b₂ := by
  rcases h.cut a₂ y h.a2 hy hxy with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e.symm h.ne
  · exact e

theorem Cut2.swap (h : Cut2 G A a₁ b₁ a₂ b₂) : Cut2 G A a₂ b₂ a₁ b₁ :=
  ⟨h.a2, h.a1, h.b2, h.b1, h.e2, h.e1, h.ne.symm, fun x y hx hy hxy => (h.cut x y hx hy hxy).symm⟩

/-- An interface has degree 2 inside A: degree = number of neighbours inside A + 1. -/
theorem Cut2.deg1 (h : Cut2 G A a₁ b₁ a₂ b₂) :
    deg G a₁ = ((univ.filter (G.Adj a₁)).erase b₁).card + 1 := by
  rw [card_erase_of_mem (mem_nbr.mpr h.e1)]
  have : 0 < deg G a₁ := card_pos.mpr ⟨b₁, mem_nbr.mpr h.e1⟩
  unfold deg at this ⊢; omega

theorem Cut2.adjA1 (h : Cut2 G A a₁ b₁ a₂ b₂) {z : V} : (G.Adj a₁ z ∧ z ∈ A) ↔
    z ∈ (univ.filter (G.Adj a₁)).erase b₁ := by
  rw [mem_erase, mem_nbr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h.b1 (e ▸ h2), h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    by_contra hz
    exact h1 (h.out1 hz h2)

variable (hc : CubS G) (hcon : ConS G) (hAs : A ⊆ spt G)

include hc hAs in
theorem cubs_clo (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂) : CubS (clo G A a₁ a₂ h.ne) := by
  intro x
  by_cases hx : x ∈ A
  · right
    by_cases h1 : x = a₁
    · subst h1
      have hd := deg3 hc (hAs h.a1)
      rw [deg_eq_of (s := insert a₂ ((univ.filter (G.Adj x)).erase b₁)) (fun z => ?_)]
      · rw [card_insert_of_notMem (fun hm => hn (mem_nbr.mp (mem_of_mem_erase hm)))]
        have := h.deg1; omega
      · rw [clo_adj, mem_insert, ← h.adjA1]
        constructor
        · rintro (⟨h1, -, h2⟩ | ⟨-, h2⟩ | ⟨h2, -⟩)
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl h2
          · exact absurd h2 h.ne
        · rintro (h2 | ⟨h1, h2⟩)
          · exact Or.inr (Or.inl ⟨rfl, h2⟩)
          · exact Or.inl ⟨h1, hx, h2⟩
    · by_cases h2 : x = a₂
      · subst h2
        have h' := h.swap
        have hd := deg3 hc (hAs h.a2)
        rw [deg_eq_of (s := insert a₁ ((univ.filter (G.Adj x)).erase b₂)) (fun z => ?_)]
        · rw [card_insert_of_notMem (fun hm => hn (mem_nbr.mp (mem_of_mem_erase hm)).symm)]
          have := h'.deg1; omega
        · rw [clo_adj, mem_insert, ← h'.adjA1]
          constructor
          · rintro (⟨h1, -, h2⟩ | ⟨h2, -⟩ | ⟨-, h2⟩)
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd h2.symm h.ne
            · exact Or.inl h2
          · rintro (h2 | ⟨h1, h2⟩)
            · exact Or.inr (Or.inr ⟨rfl, h2⟩)
            · exact Or.inl ⟨h1, hx, h2⟩
      · rw [← deg3 hc (hAs hx)]
        unfold deg; congr 1; ext z
        simp only [mem_filter, mem_univ, true_and, clo_adj]
        constructor
        · rintro (⟨h3, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
          · exact h3
          · exact absurd e h1
          · exact absurd e h2
        · intro hz; exact Or.inl ⟨hz, hx, h.inner hx h1 h2 hz⟩
  · left
    rw [deg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_nbr, clo_adj] at hz
    rcases hz with ⟨-, h1, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact hx h1
    · exact hx (e ▸ h.a1)
    · exact hx (e ▸ h.a2)

include hc hAs in
theorem spt_clo (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂) : spt (clo G A a₁ a₂ h.ne) = A := by
  ext x
  rw [mem_spt]
  constructor
  · rintro ⟨y, hy⟩
    rcases clo_adj.mp hy with ⟨-, h1, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact h1
    · exact e ▸ h.a1
    · exact e ▸ h.a2
  · intro hx
    rcases cubs_clo hc hAs h hn x with h0 | h3
    · exfalso
      by_cases h1 : x = a₁
      · exact deg_eq_zero h0 a₂ (clo_adj.mpr (Or.inr (Or.inl ⟨h1, rfl⟩)))
      · by_cases h2 : x = a₂
        · exact deg_eq_zero h0 a₁ (clo_adj.mpr (Or.inr (Or.inr ⟨h2, rfl⟩)))
        · obtain ⟨y, hy⟩ := mem_spt.mp (hAs hx)
          exact deg_eq_zero h0 y (clo_adj.mpr (Or.inl ⟨hy, hx, h.inner hx h1 h2 hy⟩))
    · have hpos : 0 < deg (clo G A a₁ a₂ h.ne) x := by rw [h3]; omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact ⟨y, mem_nbr.mp hy⟩

include hc hcon hAs in
theorem cons_clo (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂) : ConS (clo G A a₁ a₂ h.ne) := by
  intro B hB
  rw [spt_clo hc hAs h hn]
  have hb1 : b₁ ∈ spt G := spt_of_adj' h.e1
  by_cases ha1 : a₁ ∈ B
  · have ha2 : a₂ ∈ B := by
      by_contra ha2; exact hB a₁ a₂ ha1 ha2 (clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    right
    intro x hx
    by_contra hxB
    have hR : Closed G (A \ B) := by
      intro p q hp hq hpq
      rw [mem_sdiff] at hp hq
      by_cases hqA : q ∈ A
      · have hqB : q ∈ B := by by_contra hh; exact hq ⟨hqA, hh⟩
        exact hB q p hqB hp.2 (clo_adj.mpr (Or.inl ⟨hpq.symm, hqA, hp.1⟩))
      · rcases h.cut p q hp.1 hqA hpq with ⟨e, -⟩ | ⟨e, -⟩
        · exact hp.2 (e ▸ ha1)
        · exact hp.2 (e ▸ ha2)
    have := cons_all hcon hR (mem_sdiff.mpr ⟨hx, hxB⟩) (hAs hx) hb1
    exact h.b1 (mem_sdiff.mp this).1
  · have ha2 : a₂ ∉ B := by
      intro ha2; exact hB a₂ a₁ ha2 ha1 (clo_adj.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    left
    intro x hx hxA
    have hR : Closed G (B ∩ A) := by
      intro p q hp hq hpq
      rw [mem_inter] at hp hq
      by_cases hqA : q ∈ A
      · have hqB : q ∉ B := fun hh => hq ⟨hh, hqA⟩
        exact hB p q hp.1 hqB (clo_adj.mpr (Or.inl ⟨hpq, hp.2, hqA⟩))
      · rcases h.cut p q hp.2 hqA hpq with ⟨e, -⟩ | ⟨e, -⟩
        · exact ha1 (e ▸ hp.1)
        · exact ha2 (e ▸ hp.1)
    have := cons_all hcon hR (mem_inter.mpr ⟨hx, hxA⟩) (hAs hxA) hb1
    exact h.b1 (mem_inter.mp this).2

end cut2

end Queens
