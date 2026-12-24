import Mathlib
import GlueBase
import GlueCut
import IndBase
import IndGraph
import IndClo
import IndSide
import IndBad
import IndAsm
import IndBridge
import IndLadder
import D4

/-!
# Induction step 4: no bridge, but a 2-edge cut

Take a 2-edge cut {a₁b₁, a₂b₂} with a smallest side A. No bridges ⇒ a₁ ≠ a₂, b₁ ≠ b₂; minimality and no triangle with distinct outer neighbours
⇒ a₁ and a₂ are not adjacent. The other side B:
* (4c) b₁ and b₂ adjacent: B is a ladder side (`ladder`), side A gets (P3) from its closure (by induction or a certificate); use L4;
* (4a) b₁ and b₂ not adjacent and neither closure exceptional: induction + L3;
* (4b) one closure exceptional: the exceptional side gets (P3) from a certificate (with the type matched), the other side gets its free colours from its closure; use L4.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A side with the three-point property. -/
def P3Side (G : SimpleGraph V) (X : Finset V) (x₁ x₂ : V) (k₁ k₂ : ℕ) : Prop :=
  ∃ col, ProperCol (restr G X) col ∧ HH (restr G X) col ∧ P3 (restr G X) col x₁ x₂ k₁ k₂ ∧
    Free (restr G X) col x₁ k₁ ∧ Free (restr G X) col x₂ k₂

/-- A side with prescribed free colours at its interfaces. -/
def FreeSide (G : SimpleGraph V) (Y : Finset V) (y₁ y₂ : V) (k₁ k₂ : ℕ) : Prop :=
  ∃ col, ProperCol (restr G Y) col ∧ HH (restr G Y) col ∧ Free (restr G Y) col y₁ k₁ ∧
    Free (restr G Y) col y₂ k₂

section sides
variable {G : SimpleGraph V} {X : Finset V} {x₁ y₁ x₂ y₂ v : V}

theorem p3side_of_sideV (h : Cut2 G X x₁ y₁ x₂ y₂) (hv : v ∉ X) {col : V → V → ℕ}
    (hp : ProperCol (sideV G X x₁ x₂ v) col) (hH : HH (sideV G X x₁ x₂ v) col) :
    P3Side G X x₁ x₂ (col x₁ v) (col v x₂) ∧ col x₁ v ≠ col v x₂ ∧
      col x₁ v ∈ ({1,2,3,4} : Finset ℕ) ∧ col v x₂ ∈ ({1,2,3,4} : Finset ℕ) := by
  have hv1 : v ≠ x₁ := fun e => hv (e ▸ h.a1)
  have hv2 : v ≠ x₂ := fun e => hv (e ▸ h.a2)
  have e1 : (sideV G X x₁ x₂ v).Adj x₁ v := sideV_adj.mpr (Or.inr (Or.inr ⟨rfl, hv1.symm, Or.inl rfl⟩))
  have e2 : (sideV G X x₁ x₂ v).Adj v x₂ := sideV_adj.mpr (Or.inr (Or.inl ⟨rfl, hv2.symm, Or.inr rfl⟩))
  obtain ⟨hH', hP⟩ := side_p3 h hv hp hH
  have hle : ∀ a b, (restr G X).Adj a b → (sideV G X x₁ x₂ v).Adj a b := fun a b h => Or.inl h
  refine ⟨⟨col, proper_sub hle hp, hH', hP, free_of_sideV hv hp (Or.inl rfl), ?_⟩, ?_,
    hp.range _ _ e1, hp.range _ _ e2⟩
  · rw [hp.symm v x₂]; exact free_of_sideV hv hp (Or.inr rfl)
  · rw [hp.symm x₁ v]; exact hp.proper v x₁ x₂ e1.symm e2 h.ne

theorem p3side_perm {k₁ k₂ : ℕ} (hP : P3Side G X x₁ x₂ k₁ k₂) {σ : ℕ → ℕ} (hσ : D4 σ)
    (hk1 : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (hk2 : k₂ ∈ ({1,2,3,4} : Finset ℕ)) :
    P3Side G X x₁ x₂ (σ k₁) (σ k₂) := by
  obtain ⟨col, hp, hH, hP3, hf1, hf2⟩ := hP
  exact ⟨_, hσ.proper hp, hσ.hh hp hH, hσ.p3 hp hk1 hk2 hP3, free_perm hσ hp hk1 hf1,
    free_perm hσ hp hk2 hf2⟩

/-- The closure satisfies (H) ⇒ this side has free colours (k, m), where k is the colour of the closure edge. -/
theorem freeside_of_clo (h : Cut2 G X x₁ y₁ x₂ y₂) (hn : ¬ G.Adj x₁ x₂) {col : V → V → ℕ}
    (hp : ProperCol (clo G X x₁ x₂ h.ne) col) (hH : HH (clo G X x₁ x₂ h.ne) col)
    (hd : deg (clo G X x₁ x₂ h.ne) x₂ ≤ 3) :
    ∃ m, FreeSide G X x₁ x₂ (col x₁ x₂) m ∧ col x₁ x₂ ≠ m ∧
      col x₁ x₂ ∈ ({1,2,3,4} : Finset ℕ) ∧ m ∈ ({1,2,3,4} : Finset ℕ) := by
  obtain ⟨m, hmC, hmF⟩ := exists_free col hd
  have hcl : (clo G X x₁ x₂ h.ne).Adj x₁ x₂ := clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hle : ∀ a b, (restr G X).Adj a b → (clo G X x₁ x₂ h.ne).Adj a b := fun a b h => Or.inl h
  refine ⟨m, ⟨col, proper_sub hle hp, hh_of_closure hp.symm h.ne (S := restr G X)
    (fun h' => hn h'.1) hH, fun y hy => hp.proper x₁ y x₂ (Or.inl hy) hcl (fun e => hn (e ▸ hy.1)),
    free_mono hle hmF⟩, fun e => hmF x₁ hcl.symm (by rw [hp.symm]; exact e), hp.range _ _ hcl, hmC⟩

/-- Assembling L4 (both sides given as sets in the support). -/
theorem asm_L4' (h : Cut2 G X x₁ y₁ x₂ y₂) (hy : y₁ ≠ y₂) {Y : Finset V}
    (hY : ∀ a b, (restr G Y).Adj a b ↔ (restr G Xᶜ).Adj a b) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
    (hk1 : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (hk2 : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    (hX : P3Side G X x₁ x₂ k₁ k₂) (hYs : FreeSide G Y y₁ y₂ k₁ k₂) :
    ∃ col, ProperCol G col ∧ HH G col := by
  obtain ⟨colX, hpX, hHX, hP, hf1, hf2⟩ := hX
  obtain ⟨colY, hpY, hHY, hg1, hg2⟩ := hYs
  exact asm_L4 h hy hk hk1 hk2 hpX hHX hP hf1 hf2 (proper_iff hY hpY) (hh_iff hpY.symm hY hHY)
    (free_iff hY hg1) (free_iff hY hg2)

end sides

theorem restr_compl_sdiff {G : SimpleGraph V} {A : Finset V} (x y : V) :
    (restr G A).Adj x y ↔ (restr G (spt G \ A)ᶜ).Adj x y := by
  simp only [restr_adj, mem_compl, mem_sdiff, not_and, not_not]
  constructor
  · rintro ⟨h, hx, hy⟩; exact ⟨h, fun _ => hx, fun _ => hy⟩
  · rintro ⟨h, hx, hy⟩; exact ⟨h, hx (spt_of_adj h), hy (spt_of_adj' h)⟩

section case
variable {G : SimpleGraph V} {n : ℕ}

/-- Induction step 4: no bridge, a 2-edge cut. -/
theorem case_cut2
    (IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col)
    (hc : CubS G) (hcon : ConS G) (hn : (spt G).card = n) (h19 : 19 ≤ n)
    (hnogt : ∀ t₁ t₂ t₃ x₁ x₂ x₃, Tri G t₁ t₂ t₃ x₁ x₂ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → False)
    (hnob : ∀ A, Side G A → (cutS G A).card ≠ 1)
    {A₀ : Finset V} (hA₀ : Side G A₀) (h2₀ : (cutS G A₀).card = 2) :
    ∃ col, ProperCol G col ∧ HH G col := by
  -- a 2-edge cut with a smallest side
  obtain ⟨A, hAF, hmin⟩ := ((univ : Finset (Finset V)).filter
    (fun A => Side G A ∧ (cutS G A).card = 2)).exists_min_image card
    ⟨A₀, by simp [hA₀, h2₀]⟩
  simp only [mem_filter, mem_univ, true_and] at hAF hmin
  obtain ⟨hA, h2⟩ := hAF
  obtain ⟨p₁, p₂, hp12, hcut⟩ := card_eq_two.mp h2
  have hp1 : p₁ ∈ cutS G A := by rw [hcut]; simp
  have hp2 : p₂ ∈ cutS G A := by rw [hcut]; simp
  rw [mem_cutS] at hp1 hp2
  obtain ⟨a₁, b₁⟩ := p₁
  obtain ⟨a₂, b₂⟩ := p₂
  simp only at hp1 hp2
  have cutA : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → (x = a₁ ∧ y = b₁) ∨ (x = a₂ ∧ y = b₂) := by
    intro x y hx hy hxy
    have : (x, y) ∈ cutS G A := mem_cutS.mpr ⟨hx, hy, hxy⟩
    rw [hcut, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact Or.inl (Prod.ext_iff.mp e)
    · exact Or.inr (Prod.ext_iff.mp e)
  have hAs := hA.1
  set B := spt G \ A with hBdef
  have hBs : B ⊆ spt G := sdiff_subset
  have memB : ∀ x, x ∈ B ↔ x ∈ spt G ∧ x ∉ A := fun x => mem_sdiff
  have hb1B : b₁ ∈ B := (memB b₁).mpr ⟨spt_of_adj' hp1.2.2, hp1.2.1⟩
  have hb2B : b₂ ∈ B := (memB b₂).mpr ⟨spt_of_adj' hp2.2.2, hp2.2.1⟩
  have ha1B : a₁ ∉ B := fun h => ((memB a₁).mp h).2 hp1.1
  have ha2B : a₂ ∉ B := fun h => ((memB a₂).mp h).2 hp2.1
  have cutB : ∀ x y, x ∈ B → y ∉ B → G.Adj x y → (x = b₁ ∧ y = a₁) ∨ (x = b₂ ∧ y = a₂) := by
    intro x y hx hy hxy
    have hyA : y ∈ A := by
      by_contra hh; exact hy ((memB y).mpr ⟨spt_of_adj' hxy, hh⟩)
    rcases cutA y x hyA ((memB x).mp hx).2 hxy.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e2, e1⟩
    · exact Or.inr ⟨e2, e1⟩
  -- a₁ ≠ a₂, b₁ ≠ b₂ (otherwise there is a bridge)
  have ha12 : a₁ ≠ a₂ := by
    intro e
    subst e
    have hb12 : b₁ ≠ b₂ := fun e' => hp12 (by rw [e'])
    obtain ⟨r, hr, hrb1, hrb2, -⟩ := third_nbr (deg3 hc (hAs hp1.1)) hp1.2.2 hp2.2.2 hb12
    have hrA : r ∈ A := by
      by_contra hh
      rcases cutA a₁ r hp1.1 hh hr with ⟨-, e⟩ | ⟨-, e⟩
      · exact hrb1 e
      · exact hrb2 e
    obtain ⟨R, hR, hR1⟩ := bridge_of_two hcon hAs hp1.1 hp1.2.2 hp2.2.2 hb12 hp1.2.1 hp2.2.1
      (fun x y hx hy hxy => by rcases cutA x y hx hy hxy with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e) hc
      ⟨r, mem_erase.mpr ⟨(G.ne_of_adj hr).symm, hrA⟩⟩
    exact hnob R hR hR1
  have hb12 : b₁ ≠ b₂ := by
    intro e
    subst e
    obtain ⟨r, hr, hra1, hra2, -⟩ := third_nbr (deg3 hc (spt_of_adj' hp1.2.2)) hp1.2.2.symm
      hp2.2.2.symm ha12
    have hrB : r ∈ B := by
      refine (memB r).mpr ⟨spt_of_adj' hr, fun hh => ?_⟩
      rcases cutA r b₁ hh hp1.2.1 hr.symm with ⟨e, -⟩ | ⟨e, -⟩
      · exact hra1 e
      · exact hra2 e
    obtain ⟨R, hR, hR1⟩ := bridge_of_two hcon hBs hb1B hp1.2.2.symm hp2.2.2.symm ha12 ha1B ha2B
      (fun x y hx hy hxy => by rcases cutB x y hx hy hxy with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e) hc
      ⟨r, mem_erase.mpr ⟨(G.ne_of_adj hr).symm, hrB⟩⟩
    exact hnob R hR hR1
  have hAc : Cut2 G A a₁ b₁ a₂ b₂ :=
    ⟨hp1.1, hp2.1, hp1.2.1, hp2.2.1, hp1.2.2, hp2.2.2, ha12, cutA⟩
  have hBc : Cut2 G B b₁ a₁ b₂ a₂ :=
    ⟨hb1B, hb2B, ha1B, ha2B, hp1.2.2.symm, hp2.2.2.symm, hb12, cutB⟩
  -- a₁ and a₂ not adjacent (otherwise a triangle with distinct outer neighbours, or a smaller 2-edge cut)
  have hna : ¬ G.Adj a₁ a₂ := by
    intro hadj
    obtain ⟨r₁, hr1, hr1b, hr1a, hN1⟩ := third_nbr (deg3 hc (hAs hp1.1)) hp1.2.2 hadj
      (fun e => hp1.2.1 (e ▸ hp2.1))
    obtain ⟨r₂, hr2, hr2b, hr2a, hN2⟩ := third_nbr (deg3 hc (hAs hp2.1)) hp2.2.2 hadj.symm
      (fun e => hp2.2.1 (e ▸ hp1.1))
    have hr1A : r₁ ∈ A := by
      by_contra hh
      rcases cutA a₁ r₁ hp1.1 hh hr1 with ⟨-, e⟩ | ⟨e, -⟩
      · exact hr1b e
      · exact ha12 e
    have hr2A : r₂ ∈ A := by
      by_contra hh
      rcases cutA a₂ r₂ hp2.1 hh hr2 with ⟨e, -⟩ | ⟨-, e⟩
      · exact ha12 e.symm
      · exact hr2b e
    by_cases hr : r₁ = r₂
    · subst hr
      have hza1 : r₁ ≠ a₁ := (G.ne_of_adj hr1).symm
      obtain ⟨z'', hzz, hz1, hz2, hNz⟩ := third_nbr (deg3 hc (hAs hr1A)) hr1.symm hr2.symm ha12
      have hz''A : z'' ∈ A := hAc.inner hr1A hza1 hr1a hzz
      exact hnogt a₁ a₂ r₁ b₁ b₂ z''
        ⟨hadj, hr2, hr1.symm, hp1.2.2, hp2.2.2, hzz,
          fun w hw => by rcases hN1 w hw with e | e | e <;> tauto,
          fun w hw => by rcases hN2 w hw with e | e | e <;> tauto,
          fun w hw => hNz w hw,
          ⟨fun e => hp1.2.1 (e ▸ hp2.1), fun e => hp1.2.1 (e ▸ hr1A)⟩,
          ⟨fun e => hp2.2.1 (e ▸ hr1A), fun e => hp2.2.1 (e ▸ hp1.1)⟩, ⟨hz1, hz2⟩⟩
        hb12 (fun e => hp1.2.1 (e ▸ hz''A)) (fun e => hp2.2.1 (e ▸ hz''A))
    · set A' := (A.erase a₁).erase a₂ with hA'
      have memA' : ∀ x, x ∈ A' ↔ x ∈ A ∧ x ≠ a₁ ∧ x ≠ a₂ := by
        intro x; simp only [hA', mem_erase]; tauto
      have hr1A' : r₁ ∈ A' := (memA' r₁).mpr ⟨hr1A, (G.ne_of_adj hr1).symm, hr1a⟩
      have hr2A' : r₂ ∈ A' := (memA' r₂).mpr ⟨hr2A, hr2a, (G.ne_of_adj hr2).symm⟩
      have hcutA' : cutS G A' = {(r₁, a₁), (r₂, a₂)} := by
        ext ⟨x, y⟩
        simp only [mem_cutS, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, hy, hxy⟩
          obtain ⟨hxA, hx1, hx2⟩ := (memA' x).mp hx
          by_cases hyA : y ∈ A
          · by_cases hy1 : y = a₁
            · subst hy1
              rcases hN1 x hxy.symm with e | e | e
              · exact absurd (e ▸ hxA) hp1.2.1
              · exact absurd e hx2
              · exact Or.inl ⟨e, rfl⟩
            · have hy2 : y = a₂ := by
                by_contra hh; exact hy ((memA' y).mpr ⟨hyA, hy1, hh⟩)
              subst hy2
              rcases hN2 x hxy.symm with e | e | e
              · exact absurd (e ▸ hxA) hp2.2.1
              · exact absurd e hx1
              · exact Or.inr ⟨e, rfl⟩
          · rcases cutA x y hxA hyA hxy with ⟨e, -⟩ | ⟨e, -⟩
            · exact absurd e hx1
            · exact absurd e hx2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hr1A', fun h => ((memA' _).mp h).2.1 rfl, hr1.symm⟩
          · exact ⟨hr2A', fun h => ((memA' _).mp h).2.2 rfl, hr2.symm⟩
      have hside : Side G A' := ⟨fun x hx => hAs ((memA' x).mp hx).1, ⟨r₁, hr1A'⟩,
        ⟨a₁, mem_sdiff.mpr ⟨hAs hp1.1, fun h => ((memA' a₁).mp h).2.1 rfl⟩⟩⟩
      have hc2 : (cutS G A').card = 2 := by
        rw [hcutA', card_pair]
        intro e; exact ha12 (Prod.ext_iff.mp e).2
      have := hmin A' ⟨hside, hc2⟩
      have hlt : A'.card < A.card := by
        rw [hA', card_erase_of_mem (mem_erase.mpr ⟨ha12.symm, hp2.1⟩), card_erase_of_mem hp1.1]
        have : 0 < A.card := card_pos.mpr ⟨a₁, hp1.1⟩
        omega
      omega
  -- sizes
  have hcardB : B.card = n - A.card := by rw [hBdef, card_sdiff_of_subset hAs, hn]
  have hAn : A.card < n := by
    rw [← hn]; exact card_lt_card ⟨hAs, fun hh => hp1.2.1 (hh (spt_of_adj' hp1.2.2))⟩
  have hBn : B.card < n := by
    rw [← hn]; exact card_lt_card ⟨hBs, fun hh => ha1B (hh (hAs hp1.1))⟩
  have hBside : Side G B := ⟨hBs, ⟨b₁, hb1B⟩, ⟨a₁, mem_sdiff.mpr ⟨hAs hp1.1, ha1B⟩⟩⟩
  -- if the closure is not exceptional, it has (H) by induction
  have cloA_IH : ¬ Bad (clo G A a₁ a₂ hAc.ne) → ∃ col, ProperCol (clo G A a₁ a₂ hAc.ne) col ∧
      HH (clo G A a₁ a₂ hAc.ne) col := fun hb =>
    IH _ (by rw [spt_clo hc hAs hAc hna]; exact hAn) (cubs_clo hc hAs hAc hna)
      (cons_clo hc hcon hAs hAc hna) hb
  have dA : deg (clo G A a₁ a₂ hAc.ne) a₂ ≤ 3 := by
    rcases cubs_clo hc hAs hAc hna a₂ with h | h <;> omega
  -- side A (P3)
  have p3A : ∀ τ : Prop, ∃ k₁ k₂, P3Side G A a₁ a₂ k₁ k₂ ∧ k₁ ≠ k₂ ∧
      k₁ ∈ ({1,2,3,4} : Finset ℕ) ∧ k₂ ∈ ({1,2,3,4} : Finset ℕ) ∧
      (Bad (clo G A a₁ a₂ hAc.ne) → ((k₁ ≤ 2 ↔ k₂ ≤ 2) ↔ τ)) := by
    intro τ
    by_cases hbad : Bad (clo G A a₁ a₂ hAc.ne)
    · obtain ⟨col, hp, hH, ht⟩ := side_bad hc hAs hAc hna hp1.2.1 hbad τ
      obtain ⟨hP, hk, hk1, hk2⟩ := p3side_of_sideV hAc hp1.2.1 hp hH
      exact ⟨_, _, hP, hk, hk1, hk2, fun _ => ht⟩
    · obtain ⟨c0, hp0, hH0⟩ := cloA_IH hbad
      obtain ⟨col, hp, hH⟩ := side_good hAc hna hp1.2.1 hp0 hH0 dA
      obtain ⟨hP, hk, hk1, hk2⟩ := p3side_of_sideV hAc hp1.2.1 hp hH
      exact ⟨_, _, hP, hk, hk1, hk2, fun h => absurd h hbad⟩
  by_cases hbb : G.Adj b₁ b₂
  · -- (4c) ladder side
    obtain ⟨k₁, k₂, hP, hk, hk1, hk2, -⟩ := p3A True
    obtain ⟨colB, hpB, hHB, hf1, hf2⟩ := ladder IH hc hcon hn hnob _ B b₁ a₁ b₂ a₂ rfl hBs hBc hbb
      k₁ k₂ hk1 hk2 hk
    exact asm_L4' hAc hb12 restr_sdiff_compl hk hk1 hk2 hP ⟨colB, hpB, hHB, hf1, hf2⟩
  -- b₁ and b₂ not adjacent
  have cloB_IH : ¬ Bad (clo G B b₁ b₂ hBc.ne) → ∃ col, ProperCol (clo G B b₁ b₂ hBc.ne) col ∧
      HH (clo G B b₁ b₂ hBc.ne) col := fun hb =>
    IH _ (by rw [spt_clo hc hBs hBc hbb]; exact hBn) (cubs_clo hc hBs hBc hbb)
      (cons_clo hc hcon hBs hBc hbb) hb
  have dB : deg (clo G B b₁ b₂ hBc.ne) b₂ ≤ 3 := by
    rcases cubs_clo hc hBs hBc hbb b₂ with h | h <;> omega
  have hcardA : (spt (clo G A a₁ a₂ hAc.ne)).card = A.card := by rw [spt_clo hc hAs hAc hna]
  have hcardB' : (spt (clo G B b₁ b₂ hBc.ne)).card = B.card := by rw [spt_clo hc hBs hBc hbb]
  by_cases hbadA : Bad (clo G A a₁ a₂ hAc.ne) <;> by_cases hbadB : Bad (clo G B b₁ b₂ hBc.ne)
  · -- both sides exceptional: too few vertices
    exfalso
    have h1 : A.card ≤ 6 := by unfold Bad at hbadA; rw [hcardA] at hbadA; omega
    have h2 : B.card ≤ 6 := by unfold Bad at hbadB; rw [hcardB'] at hbadB; omega
    omega
  · -- (4b) A exceptional
    obtain ⟨c0, hp0, hH0⟩ := cloB_IH hbadB
    obtain ⟨m, hF, hkm, hkC, hmC⟩ := freeside_of_clo hBc hbb hp0 hH0 dB
    obtain ⟨f₁, f₂, hP, hf, hf1, hf2, ht⟩ := p3A ((c0 b₁ b₂ ≤ 2) ↔ (m ≤ 2))
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := pair_trans hf1 hf2 hkC hmC hf hkm (ht hbadA)
    have hP' := p3side_perm hP hσ hf1 hf2
    rw [hσ1, hσ2] at hP'
    exact asm_L4' hAc hb12 restr_sdiff_compl hkm hkC hmC hP' hF
  · -- (4b) B exceptional
    obtain ⟨c0, hp0, hH0⟩ := cloA_IH hbadA
    obtain ⟨m, hF, hkm, hkC, hmC⟩ := freeside_of_clo hAc hna hp0 hH0 dA
    obtain ⟨col, hp, hH, ht⟩ := side_bad hc hBs hBc hbb ha1B hbadB ((c0 a₁ a₂ ≤ 2) ↔ (m ≤ 2))
    obtain ⟨hP, hf, hf1, hf2⟩ := p3side_of_sideV hBc ha1B hp hH
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := pair_trans hf1 hf2 hkC hmC hf hkm ht
    have hP' := p3side_perm hP hσ hf1 hf2
    rw [hσ1, hσ2] at hP'
    exact asm_L4' hBc ha12 restr_compl_sdiff hkm hkC hmC hP' hF
  · -- (4a) both sides fine: L3
    obtain ⟨cA, hpA, hHA⟩ := cloA_IH hbadA
    obtain ⟨cB, hpB, hHB⟩ := cloB_IH hbadB
    have hkA := hpA.range _ _ (clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)) : (clo G A a₁ a₂ hAc.ne).Adj a₁ a₂)
    have hkB := hpB.range _ _ (clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)) : (clo G B b₁ b₂ hBc.ne).Adj b₁ b₂)
    obtain ⟨σ, hσ, hσ1⟩ := col_trans hkB hkA
    have hiff : ∀ x y, (clo G B b₁ b₂ hBc.ne).Adj x y ↔ (addE (restr G Aᶜ) b₁ b₂ hb12).Adj x y := by
      intro x y
      rw [clo_adj]
      show _ ↔ (restr G Aᶜ).Adj x y ∨ (x = b₁ ∧ y = b₂) ∨ (x = b₂ ∧ y = b₁)
      rw [← restr_sdiff_compl, restr_adj]
    exact asm_L3 hAc hb12 hna hbb hpA hHA rfl (proper_iff hiff (hσ.proper hpB))
      (hh_iff (hσ.proper hpB).symm hiff (hσ.hh hpB hHB)) hσ1

end case

end Queens
