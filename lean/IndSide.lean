import Mathlib
import ColorB
import GlueBase
import GlueCut
import GlueSub
import GlueSide
import IndBase
import IndGraph
import IndClo

/-!
# (H) and the three-point property for a side

* `exists_free`: a vertex of degree ≤ 3 has a free colour.
* `side_good`: the closure satisfies (H) ⇒ `sideV` (the closure with v inserted into a₁a₂) satisfies (H) (L1).
* `side_p3`: `sideV` satisfies (H) ⇒ the side satisfies (H) and has the three-point property for (col a₁ v, col v a₂) (L1′).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A free colour. -/
def Free (H : SimpleGraph V) (col : V → V → ℕ) (x : V) (c : ℕ) : Prop := ∀ y, H.Adj x y → col x y ≠ c

theorem exists_free {H : SimpleGraph V} (col : V → V → ℕ) {x : V} (hd : deg H x ≤ 3) :
    ∃ m ∈ ({1,2,3,4} : Finset ℕ), Free H col x m := by
  have hc : ((univ.filter (H.Adj x)).image (col x)).card ≤ 3 := card_image_le.trans hd
  have : (({1,2,3,4} : Finset ℕ) \ (univ.filter (H.Adj x)).image (col x)).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    intro hs
    have := card_le_card hs
    simp at this; omega
  obtain ⟨m, hm⟩ := this
  rw [mem_sdiff] at hm
  refine ⟨m, hm.1, fun y hy e => hm.2 ?_⟩
  exact mem_image.mpr ⟨y, mem_nbr.mpr hy, e⟩

theorem free_mono {H H' : SimpleGraph V} {col : V → V → ℕ} {x : V} {c : ℕ}
    (hle : ∀ a b, H'.Adj a b → H.Adj a b) (h : Free H col x c) : Free H' col x c :=
  fun y hy => h y (hle _ _ hy)

/-- Change the colour on the pair {p, q} to c. -/
def upd (col : V → V → ℕ) (p q : V) (c : ℕ) (x y : V) : ℕ :=
  if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then c else col x y

theorem upd_symm {col : V → V → ℕ} (hs : ∀ x y, col x y = col y x) (p q : V) (c : ℕ) :
    ∀ x y, upd col p q c x y = upd col p q c y x := by
  intro x y; unfold upd
  by_cases h : (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  · rw [if_pos h, if_pos (by tauto)]
  · rw [if_neg h, if_neg (by tauto), hs]

theorem upd_pq (col : V → V → ℕ) (p q : V) (c : ℕ) : upd col p q c p q = c := by simp [upd]
theorem upd_qp (col : V → V → ℕ) (p q : V) (c : ℕ) : upd col p q c q p = c := by simp [upd]
theorem upd_off {col : V → V → ℕ} {p q : V} {c : ℕ} {x y : V}
    (h : ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) : upd col p q c x y = col x y := by
  simp [upd, h]

section side
variable {G : SimpleGraph V} {A : Finset V} {a₁ b₁ a₂ b₂ v : V}

/-- L1: the closure satisfies (H) ⇒ sideV satisfies (H), with a proper colouring. -/
theorem side_good (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂) (hv : v ∉ A)
    {col₀ : V → V → ℕ} (hp : ProperCol (clo G A a₁ a₂ h.ne) col₀) (hH : HH (clo G A a₁ a₂ h.ne) col₀)
    (hd : deg (clo G A a₁ a₂ h.ne) a₂ ≤ 3) :
    ∃ col, ProperCol (sideV G A a₁ a₂ v) col ∧ HH (sideV G A a₁ a₂ v) col := by
  obtain ⟨m, hmC, hmF⟩ := exists_free col₀ hd
  have hv1 : v ≠ a₁ := fun e => hv (e ▸ h.a1)
  have hv2 : v ≠ a₂ := fun e => hv (e ▸ h.a2)
  have hadj12 : (clo G A a₁ a₂ h.ne).Adj a₁ a₂ := clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  set k := col₀ a₁ a₂ with hk
  have hkm : k ≠ m := fun e => hmF a₁ hadj12.symm (by rw [hp.symm]; exact e)
  set col := upd (upd col₀ a₁ v k) v a₂ m with hcol
  have hcs : ∀ x y, col x y = col y x := upd_symm (upd_symm hp.symm _ _ _) _ _ _
  have c1 : col a₁ v = k := by
    rw [hcol, upd_off (by rintro (⟨e, -⟩ | ⟨e, -⟩); exact hv1 e.symm; exact h.ne e), upd_pq]
  have c1' : col v a₁ = k := by rw [hcs]; exact c1
  have c2 : col v a₂ = m := by rw [hcol, upd_pq]
  have c2' : col a₂ v = m := by rw [hcs]; exact c2
  have coff : ∀ x y, x ≠ v → y ≠ v → col x y = col₀ x y := by
    intro x y hx hy
    rw [hcol, upd_off (by tauto), upd_off (by tauto)]
  have hnclo : ∀ z, ¬ (clo G A a₁ a₂ h.ne).Adj v z := by
    intro z hz
    rcases clo_adj.mp hz with ⟨-, h1, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact hv h1
    · exact hv1 e
    · exact hv2 e
  have hcloA : ∀ x y, (clo G A a₁ a₂ h.ne).Adj x y → x ≠ v ∧ y ≠ v := fun x y hxy =>
    ⟨fun e => hnclo y (e ▸ hxy), fun e => hnclo x (e ▸ hxy.symm)⟩
  have hHs := glue_subdiv (G := sideV G A a₁ a₂ v) (col := col) hp hcs hadj12 hnclo
    (fun x y => by
      rw [sideV_adj]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨e1, e2, e3 | e3⟩ | ⟨e1, e2, e3 | e3⟩)
        · left
          refine ⟨clo_adj.mpr (Or.inl ⟨h1, h2, h3⟩), ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hn h1
          · exact hn h1.symm
        · exact Or.inr (Or.inr (Or.inl ⟨e1, e3⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e3⟩)))
        · exact Or.inr (Or.inl ⟨e3, e1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e3, e1⟩)))
      · rintro (⟨h1, h2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩)
        · rcases clo_adj.mp h1 with h3 | h3 | h3
          · exact Or.inl h3
          · exact absurd (Or.inl h3) h2
          · exact absurd (Or.inr h3) h2
        · exact Or.inr (Or.inr ⟨e2, e1 ▸ hv1.symm, Or.inl e1⟩)
        · exact Or.inr (Or.inl ⟨e1, e2 ▸ hv1.symm, Or.inl e2⟩)
        · exact Or.inr (Or.inl ⟨e1, e2 ▸ hv2.symm, Or.inr e2⟩)
        · exact Or.inr (Or.inr ⟨e2, e1 ▸ hv2.symm, Or.inr e1⟩))
    (fun x y hxy _ => coff x y (hcloA x y hxy).1 (hcloA x y hxy).2)
    c1 (by rw [c2]; exact hmC) (fun z hz => by rw [c2]; exact hmF z hz) hH
  refine ⟨col, ⟨hcs, fun x y hxy => ?_, fun x y z hy hz hyz => ?_⟩, hHs⟩
  · rcases sideV_adj.mp hxy with ⟨h1, h2, h3⟩ | ⟨e1, e2, e3 | e3⟩ | ⟨e1, e2, e3 | e3⟩
    · rw [coff x y (fun e => hv (e ▸ h2)) (fun e => hv (e ▸ h3))]
      exact hp.range x y (clo_adj.mpr (Or.inl ⟨h1, h2, h3⟩))
    · rw [e1, e3, c1']; exact hp.range _ _ hadj12
    · rw [e1, e3, c2]; exact hmC
    · rw [e1, e3, c1]; exact hp.range _ _ hadj12
    · rw [e1, e3, c2']; exact hmC
  · by_cases hxv : x = v
    · subst hxv
      have side2 : ∀ w, (sideV G A a₁ a₂ x).Adj x w → w = a₁ ∨ w = a₂ := fun w hw => by
        rcases sideV_adj.mp hw with ⟨-, h2, -⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
        · exact absurd h2 hv
        · exact e
        · exact absurd rfl e
      rcases side2 y hy with rfl | rfl <;> rcases side2 z hz with rfl | rfl
      · exact absurd rfl hyz
      · rw [c1', c2]; exact hkm
      · rw [c2, c1']; exact hkm.symm
      · exact absurd rfl hyz
    · have edge : ∀ w, (sideV G A a₁ a₂ v).Adj x w →
          (w = v ∧ (x = a₁ ∨ x = a₂)) ∨ (G.Adj x w ∧ x ∈ A ∧ w ∈ A) := fun w hw => by
        rcases sideV_adj.mp hw with h1 | ⟨e, -⟩ | ⟨e1, -, e2⟩
        · exact Or.inr h1
        · exact absurd e hxv
        · exact Or.inl ⟨e1, e2⟩
      have restr_ne : ∀ w, G.Adj x w → x ∈ A → w ∈ A → w ≠ v := fun w _ _ hw e => hv (e ▸ hw)
      have side_v : ∀ w, G.Adj x w → x ∈ A → w ∈ A → (x = a₁ → col x w ≠ k) ∧
          (x = a₂ → col x w ≠ m) := by
        intro w h1 h2 h3
        rw [coff x w hxv (restr_ne w h1 h2 h3)]
        refine ⟨fun e => ?_, fun e => ?_⟩
        · subst e
          exact hp.proper x w a₂ (clo_adj.mpr (Or.inl ⟨h1, h2, h3⟩)) hadj12
            (fun e => hn (e ▸ h1))
        · subst e
          exact hmF w (clo_adj.mpr (Or.inl ⟨h1, h2, h3⟩))
      rcases edge y hy with ⟨rfl, hx⟩ | ⟨y1, y2, y3⟩ <;>
        rcases edge z hz with ⟨rfl, hx'⟩ | ⟨z1, z2, z3⟩
      · exact absurd rfl hyz
      · rcases hx with rfl | rfl
        · rw [c1]; exact ((side_v z z1 z2 z3).1 rfl).symm
        · rw [c2']; exact ((side_v z z1 z2 z3).2 rfl).symm
      · rcases hx' with rfl | rfl
        · rw [c1]; exact (side_v y y1 y2 y3).1 rfl
        · rw [c2']; exact (side_v y y1 y2 y3).2 rfl
      · rw [coff x y hxv (restr_ne y y1 y2 y3), coff x z hxv (restr_ne z z1 z2 z3)]
        exact hp.proper x y z (clo_adj.mpr (Or.inl ⟨y1, y2, y3⟩))
          (clo_adj.mpr (Or.inl ⟨z1, z2, z3⟩)) hyz

/-- L1′: sideV satisfies (H) ⇒ the side satisfies (H) and has the three-point property for (col a₁ v, col v a₂). -/
theorem side_p3 (h : Cut2 G A a₁ b₁ a₂ b₂) (hv : v ∉ A) {col : V → V → ℕ}
    (hp : ProperCol (sideV G A a₁ a₂ v) col) (hH : HH (sideV G A a₁ a₂ v) col) :
    HH (restr G A) col ∧ P3 (restr G A) col a₁ a₂ (col a₁ v) (col v a₂) := by
  have hv1 : v ≠ a₁ := fun e => hv (e ▸ h.a1)
  have hv2 : v ≠ a₂ := fun e => hv (e ▸ h.a2)
  exact glue_side hp.symm h.ne (sideV_adj.mpr (Or.inr (Or.inl ⟨rfl, hv1.symm, Or.inl rfl⟩)))
    (sideV_adj.mpr (Or.inr (Or.inl ⟨rfl, hv2.symm, Or.inr rfl⟩)))
    (fun z hz => by
      rcases sideV_adj.mp hz with ⟨-, h2, -⟩ | ⟨-, -, e⟩ | ⟨-, e, -⟩
      · exact absurd h2 hv
      · exact e
      · exact absurd rfl e)
    (fun x y => by
      rw [restr_adj, sideV_adj]
      constructor
      · intro h1
        exact ⟨Or.inl h1, fun e => hv (e ▸ h1.2.1), fun e => hv (e ▸ h1.2.2)⟩
      · rintro ⟨h1 | ⟨e, -⟩ | ⟨e, -⟩, hx, hy⟩
        · exact h1
        · exact absurd e hx
        · exact absurd e hy)
    hH

/-- At an interface of the side, the colour of the edge to v is free. -/
theorem free_of_sideV (hv : v ∉ A) {col : V → V → ℕ} (hp : ProperCol (sideV G A a₁ a₂ v) col)
    {x : V} (hx : x = a₁ ∨ x = a₂) : Free (restr G A) col x (col x v) := by
  intro y hy
  have hxv : x ≠ v := fun e => hv (e ▸ hy.2.1)
  exact hp.proper x y v (sideV_adj.mpr (Or.inl hy)) (sideV_adj.mpr (Or.inr (Or.inr ⟨rfl, hxv, hx⟩)))
    (fun e => hv (e ▸ hy.2.2))

end side

end Queens
