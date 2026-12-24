import Mathlib
import GlueBase
import GlueCut
import IndBase
import IndGraph
import IndClo
import IndSide
import IndBad
import IndTri
import IndAsm
import D4

/-!
# Induction step 3: bridges

* `perm_free`: use D₄ to change a free colour into any prescribed colour.
* `bridge_side`: a side of a bridge has a colouring satisfying (H) (induction on the size of the side). If the other two neighbours of the interface a are not adjacent,
  the side is a closure with one edge subdivided (the closure has (H) by induction or by a certificate); if they are adjacent (there is no triangle with distinct outer neighbours), a lies in a diamond,
  whose other end is another bridge; use L2 with the smaller side.
* `case_bridge`: a graph with a bridge has (H).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Use D₄ to change the free colour f into c. -/
theorem perm_free {H : SimpleGraph V} {col : V → V → ℕ} {x : V} {f c : ℕ}
    (hp : ProperCol H col) (hH : HH H col) (hf : Free H col x f)
    (hfC : f ∈ ({1,2,3,4} : Finset ℕ)) (hcC : c ∈ ({1,2,3,4} : Finset ℕ)) :
    ∃ col', ProperCol H col' ∧ HH H col' ∧ Free H col' x c := by
  obtain ⟨σ, hσ, hσf⟩ := col_trans hfC hcC
  refine ⟨_, hσ.proper hp, hσ.hh hp hH, fun y hy e => ?_⟩
  rw [← hσf] at e
  exact hf y hy (hσ.inj (hp.range x y hy) hfC e)

/-- A side of a bridge. -/
structure Cut1 (G : SimpleGraph V) (A : Finset V) (a b : V) : Prop where
  ha : a ∈ A
  hb : b ∉ A
  e : G.Adj a b
  cut : ∀ x y, x ∈ A → y ∉ A → G.Adj x y → x = a ∧ y = b

theorem deg_restr_le {G : SimpleGraph V} (A : Finset V) (x : V) : deg (restr G A) x ≤ deg G x :=
  card_le_card (fun y hy => mem_nbr.mpr (mem_nbr.mp hy).1)

/-- A vertex of degree 3 has exactly one neighbour besides two known ones. -/
theorem third_nbr {G : SimpleGraph V} {x p q : V} (h3 : deg G x = 3) (hp : G.Adj x p) (hq : G.Adj x q)
    (hpq : p ≠ q) : ∃ r, G.Adj x r ∧ r ≠ p ∧ r ≠ q ∧ ∀ z, G.Adj x z → z = p ∨ z = q ∨ z = r := by
  have h1 : (((univ.filter (G.Adj x)).erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, mem_nbr.mpr hq⟩),
      card_erase_of_mem (mem_nbr.mpr hp)]
    unfold deg at h3; omega
  obtain ⟨r, hr⟩ := card_eq_one.mp h1
  have hm : r ∈ ((univ.filter (G.Adj x)).erase p).erase q := by rw [hr]; simp
  simp only [mem_erase, mem_nbr] at hm
  refine ⟨r, hm.2.2, hm.2.1, hm.1, fun z hz => ?_⟩
  by_cases h1 : z = p
  · exact Or.inl h1
  by_cases h2 : z = q
  · exact Or.inr (Or.inl h2)
  have : z ∈ ((univ.filter (G.Adj x)).erase p).erase q := by simp [h1, h2, hz]
  rw [hr] at this
  exact Or.inr (Or.inr (mem_singleton.mp this))

theorem restr_restr_sub {G : SimpleGraph V} {A D : Finset V} (hD : D ⊆ A) (x y : V) :
    (restr G D).Adj x y ↔ (restr (restr G A) D).Adj x y := by
  simp only [restr_adj]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, hD h2, hD h3⟩, h2, h3⟩
  · rintro ⟨⟨h1, -, -⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩

theorem restr_restr_compl {G : SimpleGraph V} {A D : Finset V} (x y : V) :
    (restr G (A \ D)).Adj x y ↔ (restr (restr G A) Dᶜ).Adj x y := by
  simp only [restr_adj, mem_sdiff, mem_compl]
  tauto

/-- A vertex of degree 3 has exactly two neighbours besides a known one. -/
theorem two_others {G : SimpleGraph V} {x b : V} (h3 : deg G x = 3) (hb : G.Adj x b) :
    ∃ p q, p ≠ q ∧ G.Adj x p ∧ G.Adj x q ∧ p ≠ b ∧ q ≠ b ∧
      ∀ z, G.Adj x z → z = b ∨ z = p ∨ z = q := by
  have h2 : ((univ.filter (G.Adj x)).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_nbr.mpr hb)]; unfold deg at h3; omega
  obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp h2
  have hp : p ∈ (univ.filter (G.Adj x)).erase b := by rw [he]; simp
  have hq : q ∈ (univ.filter (G.Adj x)).erase b := by rw [he]; simp
  simp only [mem_erase, mem_nbr] at hp hq
  refine ⟨p, q, hpq, hp.2, hq.2, hp.1, hq.1, fun z hz => ?_⟩
  by_cases h : z = b
  · exact Or.inl h
  have : z ∈ (univ.filter (G.Adj x)).erase b := by simp [h, hz]
  rw [he] at this; simp at this; tauto

section br
variable {G : SimpleGraph V} {n : ℕ}

/-- A side of a bridge has a colouring satisfying (H). -/
theorem bridge_side
    (IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col)
    (hc : CubS G) (hcon : ConS G) (hn : (spt G).card = n)
    (hnogt : ∀ t₁ t₂ t₃ x₁ x₂ x₃, Tri G t₁ t₂ t₃ x₁ x₂ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → False) :
    ∀ m (A : Finset V) (a b : V), A.card = m → A ⊆ spt G → Cut1 G A a b →
      ∃ col, ProperCol (restr G A) col ∧ HH (restr G A) col := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro A a b hm hAs h1
  have hbs : b ∈ spt G := spt_of_adj' h1.e
  have hAn : A.card < n := by
    rw [← hn]; apply card_lt_card; exact ⟨hAs, fun hh => h1.hb (hh hbs)⟩
  have inA : ∀ x y, x ∈ A → x ≠ a → G.Adj x y → y ∈ A := fun x y hx hxa hxy => by
    by_contra hy; exact hxa (h1.cut x y hx hy hxy).1
  -- the other two neighbours of a
  obtain ⟨a₁, a₂, h12, haa1, haa2, ha1b, ha2b, hNa⟩ := two_others (deg3 hc (hAs h1.ha)) h1.e
  have ha1A : a₁ ∈ A := by
    by_contra h; exact ha1b (h1.cut a a₁ h1.ha h haa1).2
  have ha2A : a₂ ∈ A := by
    by_contra h; exact ha2b (h1.cut a a₂ h1.ha h haa2).2
  have ha1a : a₁ ≠ a := (G.ne_of_adj haa1).symm
  have ha2a : a₂ ≠ a := (G.ne_of_adj haa2).symm
  set X := A.erase a with hXdef
  have hXs : X ⊆ spt G := fun x hx => hAs (mem_of_mem_erase hx)
  have haX : a ∉ X := notMem_erase a A
  have hX : Cut2 G X a₁ a a₂ a := by
    refine ⟨mem_erase.mpr ⟨ha1a, ha1A⟩, mem_erase.mpr ⟨ha2a, ha2A⟩, haX, haX, haa1.symm, haa2.symm,
      h12, fun x y hx hy hxy => ?_⟩
    rw [mem_erase] at hx
    by_cases hya : y = a
    · subst hya
      rcases hNa x hxy.symm with e | e | e
      · exact absurd (e ▸ hx.2) h1.hb
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨e, rfl⟩
    · have hyA : y ∉ A := fun hh => hy (mem_erase.mpr ⟨hya, hh⟩)
      exact absurd (h1.cut x y hx.2 hyA hxy).1 hx.1
  have hXn : X.card < n := by
    rw [hXdef, card_erase_of_mem h1.ha]; omega
  have hiff : ∀ x y, (sideV G X a₁ a₂ a).Adj x y ↔ (restr G A).Adj x y := by
    intro x y
    rw [sideV_adj, restr_adj]
    constructor
    · rintro (⟨h, hx, hy⟩ | ⟨rfl, -, e | e⟩ | ⟨rfl, -, e | e⟩)
      · exact ⟨h, mem_of_mem_erase hx, mem_of_mem_erase hy⟩
      · subst e; exact ⟨haa1, h1.ha, ha1A⟩
      · subst e; exact ⟨haa2, h1.ha, ha2A⟩
      · subst e; exact ⟨haa1.symm, ha1A, h1.ha⟩
      · subst e; exact ⟨haa2.symm, ha2A, h1.ha⟩
    · rintro ⟨h, hx, hy⟩
      by_cases hxa : x = a
      · subst hxa
        right; left
        refine ⟨rfl, (G.ne_of_adj h).symm, ?_⟩
        rcases hNa y h with e | e | e
        · exact absurd (e ▸ hy) h1.hb
        · exact Or.inl e
        · exact Or.inr e
      by_cases hya : y = a
      · subst hya
        right; right
        refine ⟨rfl, G.ne_of_adj h, ?_⟩
        rcases hNa x h.symm with e | e | e
        · exact absurd (e ▸ hx) h1.hb
        · exact Or.inl e
        · exact Or.inr e
      · exact Or.inl ⟨h, mem_erase.mpr ⟨hxa, hx⟩, mem_erase.mpr ⟨hya, hy⟩⟩
  by_cases hn12 : G.Adj a₁ a₂
  · -- triangle a a₁ a₂: it lies in a diamond
    obtain ⟨r₁, hr1, hr1a, hr1a2, hN1⟩ := third_nbr (deg3 hc (hAs ha1A)) haa1.symm hn12 ha2a.symm
    obtain ⟨r₂, hr2, hr2a, hr2a1, hN2⟩ := third_nbr (deg3 hc (hAs ha2A)) haa2.symm hn12.symm ha1a.symm
    have hr1A := inA a₁ r₁ ha1A ha1a hr1
    have hr2A := inA a₂ r₂ ha2A ha2a hr2
    have hTri : Tri G a a₁ a₂ b r₁ r₂ := ⟨haa1, hn12, haa2.symm, h1.e, hr1, hr2,
      fun z hz => by rcases hNa z hz with e | e | e <;> tauto,
      fun z hz => by rcases hN1 z hz with e | e | e <;> tauto,
      fun z hz => hN2 z hz,
      ⟨ha1b.symm, ha2b.symm⟩, ⟨hr1a2, hr1a⟩, ⟨hr2a, hr2a1⟩⟩
    have hbr1 : b ≠ r₁ := fun e => h1.hb (e ▸ hr1A)
    have hbr2 : b ≠ r₂ := fun e => h1.hb (e ▸ hr2A)
    have hr12 : r₁ = r₂ := by
      by_contra hne; exact hnogt _ _ _ _ _ _ hTri hbr1 hbr2 hne
    subst hr12
    set z := r₁ with hz
    have hza : z ≠ a := hr1a
    have hza1 : z ≠ a₁ := (G.ne_of_adj hr1).symm
    have hza2 : z ≠ a₂ := hr1a2
    obtain ⟨z'', hzz, hz''1, hz''2, hNz⟩ := third_nbr (deg3 hc (hAs hr1A)) hr1.symm hr2.symm h12
    have hz''a : z'' ≠ a := by
      intro e; subst e
      rcases hNa z hzz.symm with e | e | e
      · exact h1.hb (e ▸ hr1A)
      · exact hza1 e
      · exact hza2 e
    have hz''A : z'' ∈ A := inA z z'' hr1A hza hzz
    have hz''z : z'' ≠ z := (G.ne_of_adj hzz).symm
    set D : Finset V := {a, a₁, a₂, z} with hDdef
    have memD : ∀ x, x ∈ D ↔ x = a ∨ x = a₁ ∨ x = a₂ ∨ x = z := by intro x; simp [hDdef]
    have hDA : D ⊆ A := by
      intro x hx
      rcases (memD x).mp hx with rfl | rfl | rfl | rfl
      exacts [h1.ha, ha1A, ha2A, hr1A]
    have hz''D : z'' ∉ D := by
      rw [memD]; push Not; exact ⟨hz''a, hz''1, hz''2, hz''z⟩
    have hbD : b ∉ D := fun hh => h1.hb (hDA hh)
    -- the smaller bridge side
    set A' := A \ D with hA'
    have hA'c : A'.card < m := by
      rw [← hm, hA']
      exact card_lt_card ⟨sdiff_subset, fun hh => (mem_sdiff.mp (hh h1.ha)).2 ((memD a).mpr (Or.inl rfl))⟩
    have h1' : Cut1 G A' z'' z := by
      refine ⟨mem_sdiff.mpr ⟨hz''A, hz''D⟩, fun hh => (mem_sdiff.mp hh).2 ((memD z).mpr (by tauto)),
        hzz.symm, fun x y hx hy hxy => ?_⟩
      rw [mem_sdiff] at hx
      have hxa : x ≠ a := fun e => hx.2 ((memD x).mpr (Or.inl e))
      have hyA : y ∈ A := inA x y hx.1 hxa hxy
      have hyD : y ∈ D := by
        by_contra hh; exact hy (mem_sdiff.mpr ⟨hyA, hh⟩)
      rcases (memD y).mp hyD with rfl | rfl | rfl | rfl
      · rcases hNa x hxy.symm with e | e | e
        · exact absurd (e ▸ hx.1) h1.hb
        · exact absurd ((memD x).mpr (Or.inr (Or.inl e))) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inr (Or.inl e)))) hx.2
      · rcases hN1 x hxy.symm with e | e | e
        · exact absurd ((memD x).mpr (Or.inl e)) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inr (Or.inl e)))) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inr (Or.inr e)))) hx.2
      · rcases hN2 x hxy.symm with e | e | e
        · exact absurd ((memD x).mpr (Or.inl e)) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inl e))) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inr (Or.inr e)))) hx.2
      · rcases hNz x hxy.symm with e | e | e
        · exact absurd ((memD x).mpr (Or.inr (Or.inl e))) hx.2
        · exact absurd ((memD x).mpr (Or.inr (Or.inr (Or.inl e)))) hx.2
        · exact ⟨e, rfl⟩
    obtain ⟨colA', hpA', hHA'⟩ := ihm _ hA'c A' z'' z rfl
      (fun x hx => hAs (mem_sdiff.mp hx).1) h1'
    -- the diamond
    have hDc : Cut2 G D a b z z'' := by
      refine ⟨(memD a).mpr (Or.inl rfl), (memD z).mpr (by tauto), hbD, hz''D, h1.e, hzz, hza.symm,
        fun x y hx hy hxy => ?_⟩
      rcases (memD x).mp hx with rfl | rfl | rfl | rfl
      · rcases hNa y hxy with e | e | e
        · exact Or.inl ⟨rfl, e⟩
        · exact absurd ((memD y).mpr (Or.inr (Or.inl e))) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inr (Or.inl e)))) hy
      · rcases hN1 y hxy with e | e | e
        · exact absurd ((memD y).mpr (Or.inl e)) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inr (Or.inl e)))) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inr (Or.inr e)))) hy
      · rcases hN2 y hxy with e | e | e
        · exact absurd ((memD y).mpr (Or.inl e)) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inl e))) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inr (Or.inr e)))) hy
      · rcases hNz y hxy with e | e | e
        · exact absurd ((memD y).mpr (Or.inr (Or.inl e))) hy
        · exact absurd ((memD y).mpr (Or.inr (Or.inr (Or.inl e)))) hy
        · exact Or.inr ⟨rfl, e⟩
    have hnaz : ¬ G.Adj a z := fun hh => by
      rcases hNa z hh with e | e | e
      · exact h1.hb (e ▸ hr1A)
      · exact hza1 e
      · exact hza2 e
    have hD4 : D.card = 4 := by
      rw [hDdef, card_insert_of_notMem (by simp [ha1a.symm, ha2a.symm, hza.symm]),
        card_insert_of_notMem (by simp [h12, hza1.symm]), card_pair hza2.symm]
    obtain ⟨colD, hpD, hHD, -⟩ := side_bad4 hDc hnaz hbD hD4 True
    have hle : ∀ x y, (restr G D).Adj x y → (sideV G D a z b).Adj x y := fun x y h => Or.inl h
    have hpD' : ProperCol (restr G D) colD := proper_sub hle hpD
    have hHD' : HH (restr G D) colD := hh_sub hpD.symm hle hHD
    have hfz : Free (restr G D) colD z (colD z b) := free_of_sideV hbD hpD (Or.inr rfl)
    have hzD : z ∈ D := (memD z).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hcC : colD z b ∈ ({1,2,3,4} : Finset ℕ) :=
      hpD.range z b (sideV_adj.mpr (Or.inr (Or.inr ⟨rfl, ne_of_mem_of_not_mem hzD hbD, Or.inr rfl⟩)))
    obtain ⟨g, hgC, hgF⟩ := exists_free colA' (H := restr G A') (x := z'')
      ((deg_restr_le A' z'').trans (by rw [deg3 hc (hAs hz''A)]))
    obtain ⟨colA'', hpA'', hHA'', hfA''⟩ := perm_free hpA' hHA' hgF hgC hcC
    exact asm_L2 (G := restr G A) (X := D) ((memD z).mpr (by tauto)) hz''D
      ⟨hzz, hr1A, hz''A⟩
      (fun x y hx hy hxy => by
        rcases hDc.cut x y hx hy hxy.1 with ⟨-, rfl⟩ | h
        · exact absurd hxy.2.2 h1.hb
        · exact h)
      hcC (proper_iff (restr_restr_sub hDA) hpD') (hh_iff hpD'.symm (restr_restr_sub hDA) hHD')
      (free_iff (restr_restr_sub hDA) hfz)
      (proper_iff restr_restr_compl hpA'') (hh_iff hpA''.symm restr_restr_compl hHA'')
      (free_iff restr_restr_compl hfA'')
  · -- a₁ and a₂ not adjacent: the side is a closure with one edge subdivided
    have hcC := cubs_clo hc hXs hX hn12
    have hS : ∃ col, ProperCol (sideV G X a₁ a₂ a) col ∧ HH (sideV G X a₁ a₂ a) col := by
      by_cases hbad : Bad (clo G X a₁ a₂ hX.ne)
      · obtain ⟨col, hp, hH, -⟩ := side_bad hc hXs hX hn12 haX hbad True
        exact ⟨col, hp, hH⟩
      · obtain ⟨col₀, hp₀, hH₀⟩ := IH _ (by rw [spt_clo hc hXs hX hn12]; exact hXn) hcC
          (cons_clo hc hcon hXs hX hn12) hbad
        exact side_good hX hn12 haX hp₀ hH₀ (by rcases hcC a₂ with h | h <;> omega)
    obtain ⟨col, hp, hH⟩ := hS
    exact ⟨col, proper_iff hiff hp, hh_iff hp.symm hiff hH⟩

/-- The complement of A in the support and the complement of A have the same inner edges. -/
theorem restr_sdiff_compl {G : SimpleGraph V} {A : Finset V} (x y : V) :
    (restr G (spt G \ A)).Adj x y ↔ (restr G Aᶜ).Adj x y := by
  simp only [restr_adj, mem_sdiff, mem_compl]
  constructor
  · rintro ⟨h, ⟨-, hx⟩, ⟨-, hy⟩⟩; exact ⟨h, hx, hy⟩
  · rintro ⟨h, hx, hy⟩; exact ⟨h, ⟨spt_of_adj h, hx⟩, ⟨spt_of_adj' h, hy⟩⟩

/-- A cut with one edge: extract that edge. -/
theorem cut_one {G : SimpleGraph V} {A : Finset V} (h1 : (cutS G A).card = 1) :
    ∃ a b, Cut1 G A a b := by
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  have hpm : p ∈ cutS G A := by rw [hp]; simp
  rw [mem_cutS] at hpm
  refine ⟨p.1, p.2, hpm.1, hpm.2.1, hpm.2.2, fun x y hx hy hxy => ?_⟩
  have : (x, y) ∈ cutS G A := mem_cutS.mpr ⟨hx, hy, hxy⟩
  rw [hp, mem_singleton] at this
  rw [← this]; exact ⟨rfl, rfl⟩

/-- The other side of a bridge. -/
theorem Cut1.other {G : SimpleGraph V} {A : Finset V} {a b : V} (h : Cut1 G A a b) :
    Cut1 G (spt G \ A) b a := by
  refine ⟨mem_sdiff.mpr ⟨spt_of_adj' h.e, h.hb⟩, fun hh => (mem_sdiff.mp hh).2 h.ha, h.e.symm,
    fun x y hx hy hxy => ?_⟩
  have hyA : y ∈ A := by
    by_contra hh; exact hy (mem_sdiff.mpr ⟨spt_of_adj' hxy, hh⟩)
  obtain ⟨e1, e2⟩ := h.cut y x hyA (mem_sdiff.mp hx).2 hxy.symm
  exact ⟨e2, e1⟩

/-- Induction step 3: a bridge. -/
theorem case_bridge
    (IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col)
    (hc : CubS G) (hcon : ConS G) (hn : (spt G).card = n)
    (hnogt : ∀ t₁ t₂ t₃ x₁ x₂ x₃, Tri G t₁ t₂ t₃ x₁ x₂ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → False)
    {A : Finset V} (hA : Side G A) (h1 : (cutS G A).card = 1) :
    ∃ col, ProperCol G col ∧ HH G col := by
  obtain ⟨a, b, hab⟩ := cut_one h1
  have hB := hab.other
  obtain ⟨colA, hpA, hHA⟩ := bridge_side IH hc hcon hn hnogt _ A a b rfl hA.1 hab
  obtain ⟨colB, hpB, hHB⟩ := bridge_side IH hc hcon hn hnogt _ _ b a rfl sdiff_subset hB
  obtain ⟨f, hfC, hfA⟩ := exists_free colA (H := restr G A) (x := a)
    ((deg_restr_le A a).trans (by rw [deg3 hc (hA.1 hab.ha)]))
  obtain ⟨g, hgC, hgB⟩ := exists_free colB (H := restr G (spt G \ A)) (x := b)
    ((deg_restr_le _ b).trans (by rw [deg3 hc (spt_of_adj' hab.e)]))
  obtain ⟨colB', hpB', hHB', hfB'⟩ := perm_free hpB hHB hgB hgC hfC
  exact asm_L2 hab.ha hab.hb hab.e hab.cut hfC hpA hHA hfA
    (proper_iff restr_sdiff_compl hpB') (hh_iff hpB'.symm restr_sdiff_compl hHB')
    (free_iff restr_sdiff_compl hfB')

end br

end Queens
