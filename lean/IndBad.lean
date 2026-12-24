import Mathlib
import ColorB
import GlueBase
import GlueSide
import IndBase
import IndGraph
import IndClo
import IndSide
import Cert

/-!
# Exceptional sides: the closure is K₄ or K₃,₃

If the closure is K₄ (4 vertices), the side is the diamond; if it is K₃,₃ (6 vertices, no triangle), the side is K₃,₃ minus an edge.
`sideV` (the side plus a new vertex v joined to both interfaces) is K₄ or K₃,₃ with one edge subdivided; the tables in `Cert` give (H),
and the type of the colours of the two edges at the new vertex (same class or mixed) can be chosen (`side_bad`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of a table carried to V. -/
def tabG (t : Tab) (e : Fin t.n → V) (he : Function.Injective e)
    (hl : ∀ i : Fin t.n, t.adj i i = false) : SimpleGraph V where
  Adj x y := ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true
  symm := ⟨fun _ _ ⟨i, j, h1, h2, h3⟩ => ⟨j, i, h2, h1, by rw [Tab.adj_comm]; exact h3⟩⟩
  loopless := ⟨fun _ ⟨i, j, h1, h2, h3⟩ => by
    have := he (h1.symm.trans h2); subst this; rw [hl i] at h3; exact absurd h3 (by simp)⟩

theorem proper_sub {H H' : SimpleGraph V} {col : V → V → ℕ} (hle : ∀ x y, H'.Adj x y → H.Adj x y)
    (hp : ProperCol H col) : ProperCol H' col :=
  ⟨hp.symm, fun x y h => hp.range x y (hle x y h),
    fun x y z hy hz hyz => hp.proper x y z (hle x y hy) (hle x z hz) hyz⟩

/-- The graph of a table satisfies (H). -/
theorem tabG_hh (t : Tab) [NeZero t.n] (e : Fin t.n → V) (he : Function.Injective e)
    (hl : ∀ i : Fin t.n, t.adj i i = false) (hok : t.Ok) {r : ℕ} {d : List ℕ} (hlow : t.Low r d) :
    ProperCol (tabG t e he hl) (tcol t e) ∧ HH (tabG t e he hl) (tcol t e) :=
  ⟨tab_proper he hok (fun _ _ => Iff.rfl), tab_hh he hok hlow (fun _ _ => Iff.rfl)⟩

instance : NeZero t5m.n := ⟨by decide⟩
instance : NeZero t5s.n := ⟨by decide⟩
instance : NeZero t7m.n := ⟨by decide⟩
instance : NeZero t7s.n := ⟨by decide⟩

theorem t5_irr : ∀ i : Fin 5, t5m.adj i i = false ∧ t5s.adj i i = false := by decide
theorem t7_irr : ∀ i : Fin 7, t7m.adj i i = false ∧ t7s.adj i i = false := by decide
theorem t5_edges : ∀ i j : Fin 5, i.val < 4 → j.val < 4 → i ≠ j → ¬ (i.val = 0 ∧ j.val = 1) →
    ¬ (i.val = 1 ∧ j.val = 0) → t5m.adj i j = true ∧ t5s.adj i j = true := by decide
theorem t5_v : t5m.adj 4 0 = true ∧ t5m.adj 4 1 = true ∧ t5s.adj 4 0 = true ∧ t5s.adj 4 1 = true := by
  decide
theorem t7_edges : ∀ i j : Fin 7, i.val < 3 → 3 ≤ j.val → j.val < 6 → ¬ (i.val = 0 ∧ j.val = 3) →
    (t7m.adj i j = true ∧ t7s.adj i j = true) ∧ (t7m.adj j i = true ∧ t7s.adj j i = true) := by
  decide
theorem t7_v : t7m.adj 6 0 = true ∧ t7m.adj 6 3 = true ∧ t7s.adj 6 0 = true ∧ t7s.adj 6 3 = true := by
  decide

/-- A subgraph of the graph of a table ⇒ (H). -/
theorem hh_le_tab (t : Tab) [NeZero t.n] (e : Fin t.n → V) (he : Function.Injective e)
    (hl : ∀ i : Fin t.n, t.adj i i = false) (hok : t.Ok) {r : ℕ} {d : List ℕ} (hlow : t.Low r d)
    {H : SimpleGraph V} (hle : ∀ x y, H.Adj x y → ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true) :
    ProperCol H (tcol t e) ∧ HH H (tcol t e) := by
  obtain ⟨hp, hH⟩ := tabG_hh t e he hl hok hlow
  exact ⟨proper_sub (H := tabG t e he hl) hle hp, hh_sub hp.symm (H := H) hle hH⟩

theorem inj_of_nodup {n : ℕ} {e : Fin n → V} (h : (List.ofFn e).Nodup) : Function.Injective e :=
  List.nodup_ofFn.mp h

section bad
variable {G : SimpleGraph V} {A : Finset V} {a₁ b₁ a₂ b₂ v : V}

/-- Closure K₄: the side plus v is K₄ with one edge subdivided; the type can be chosen. -/
theorem side_bad4 (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂) (hv : v ∉ A)
    (h4 : A.card = 4) (τ : Prop) :
    ∃ col, ProperCol (sideV G A a₁ a₂ v) col ∧ HH (sideV G A a₁ a₂ v) col ∧
      ((col a₁ v ≤ 2 ↔ col v a₂ ≤ 2) ↔ τ) := by
  have h2 : ((A.erase a₁).erase a₂).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.ne.symm, h.a2⟩), card_erase_of_mem h.a1, h4]
  obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.mp h2
  have hp : p ∈ (A.erase a₁).erase a₂ := by rw [hpqe]; simp
  have hq : q ∈ (A.erase a₁).erase a₂ := by rw [hpqe]; simp
  simp only [mem_erase] at hp hq
  have hmem : ∀ x ∈ A, x = a₁ ∨ x = a₂ ∨ x = p ∨ x = q := by
    intro x hx
    by_cases h1 : x = a₁
    · exact Or.inl h1
    by_cases h2 : x = a₂
    · exact Or.inr (Or.inl h2)
    have : x ∈ (A.erase a₁).erase a₂ := by simp [h1, h2, hx]
    rw [hpqe] at this; simp at this; tauto
  have hva1 : v ≠ a₁ := fun e => hv (e ▸ h.a1)
  have hva2 : v ≠ a₂ := fun e => hv (e ▸ h.a2)
  have hvp : v ≠ p := fun e => hv (e ▸ hp.2.2)
  have hvq : v ≠ q := fun e => hv (e ▸ hq.2.2)
  let e : Fin 5 → V := ![a₁, a₂, p, q, v]
  have he : Function.Injective e := inj_of_nodup (by
    simp only [e, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · push Not; exact ⟨h.ne, hp.2.1.symm, hq.2.1.symm, hva1.symm⟩
    · push Not; exact ⟨hp.1.symm, hq.1.symm, hva2.symm⟩
    · push Not; exact ⟨hpq, hvp.symm⟩
    · exact ⟨hvq.symm, not_false⟩)
  have hidx : ∀ x ∈ A, ∃ i : Fin 5, i.val < 4 ∧ x = e i := by
    intro x hx
    rcases hmem x hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
  have hle : ∀ x y, (sideV G A a₁ a₂ v).Adj x y → ∃ i j : Fin 5, x = e i ∧ y = e j ∧
      (t5m.adj i j = true ∧ t5s.adj i j = true) := by
    intro x y hxy
    rcases sideV_adj.mp hxy with ⟨h1, h2, h3⟩ | ⟨e1, -, e3 | e3⟩ | ⟨e1, -, e3 | e3⟩
    · obtain ⟨i, hi, rfl⟩ := hidx x h2
      obtain ⟨j, hj, rfl⟩ := hidx y h3
      refine ⟨i, j, rfl, rfl, t5_edges i j hi hj (fun hij => SimpleGraph.irrefl G (hij ▸ h1))
        (fun hh => ?_) (fun hh => ?_)⟩
      · have : i = 0 := Fin.ext hh.1
        have : j = 1 := Fin.ext hh.2
        subst_vars; exact hn h1
      · have : i = 1 := Fin.ext hh.1
        have : j = 0 := Fin.ext hh.2
        subst_vars; exact hn h1.symm
    · exact ⟨4, 0, e1, e3, t5_v.1, t5_v.2.2.1⟩
    · exact ⟨4, 1, e1, e3, t5_v.2.1, t5_v.2.2.2⟩
    · exact ⟨0, 4, e3, e1, by rw [Tab.adj_comm]; exact t5_v.1, by rw [Tab.adj_comm]; exact t5_v.2.2.1⟩
    · exact ⟨1, 4, e3, e1, by rw [Tab.adj_comm]; exact t5_v.2.1, by rw [Tab.adj_comm]; exact t5_v.2.2.2⟩
  by_cases hτ : τ
  · obtain ⟨hp', hH'⟩ := hh_le_tab t5s e he (fun i => (t5_irr i).2) t5s_ok t5s_low
      (H := sideV G A a₁ a₂ v) (fun x y hxy => by
        obtain ⟨i, j, h1, h2, -, h3⟩ := hle x y hxy; exact ⟨i, j, h1, h2, h3⟩)
    refine ⟨_, hp', hH', ?_⟩
    have c1 : tcol t5s e a₁ v = 3 := tcol_apply (t := t5s) he 0 4
    have c2 : tcol t5s e v a₂ = 4 := tcol_apply (t := t5s) he 4 1
    rw [c1, c2]; simp [hτ]
  · obtain ⟨hp', hH'⟩ := hh_le_tab t5m e he (fun i => (t5_irr i).1) t5m_ok t5m_low
      (H := sideV G A a₁ a₂ v) (fun x y hxy => by
        obtain ⟨i, j, h1, h2, h3, -⟩ := hle x y hxy; exact ⟨i, j, h1, h2, h3⟩)
    refine ⟨_, hp', hH', ?_⟩
    have c1 : tcol t5m e a₁ v = 3 := tcol_apply (t := t5m) he 0 4
    have c2 : tcol t5m e v a₂ = 1 := tcol_apply (t := t5m) he 4 1
    rw [c1, c2]; simp [hτ]

/-- Closure K₃,₃: the side plus v is K₃,₃ with one edge subdivided; the type can be chosen. -/
theorem side_bad6 (hc : CubS G) (hAs : A ⊆ spt G) (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂)
    (hv : v ∉ A) (h6 : A.card = 6) (htf : TriFree (clo G A a₁ a₂ h.ne)) (τ : Prop) :
    ∃ col, ProperCol (sideV G A a₁ a₂ v) col ∧ HH (sideV G A a₁ a₂ v) col ∧
      ((col a₁ v ≤ 2 ↔ col v a₂ ≤ 2) ↔ τ) := by
  set C := clo G A a₁ a₂ h.ne with hCdef
  have hcC : CubS C := cubs_clo hc hAs h hn
  have hsC : spt C = A := spt_clo hc hAs h hn
  have inA : ∀ x y, C.Adj x y → x ∈ A := fun x y hxy => hsC ▸ spt_of_adj hxy
  have d3 : ∀ x ∈ A, deg C x = 3 := fun x hx => deg3 hcC (hsC ▸ hx)
  set Y := univ.filter (C.Adj a₁) with hY
  have memY : ∀ y, y ∈ Y ↔ C.Adj a₁ y := fun y => mem_nbr
  have hY3 : Y.card = 3 := d3 a₁ h.a1
  have hYA : Y ⊆ A := fun y hy => inA y a₁ ((memY y).mp hy).symm
  have ha2Y : a₂ ∈ Y := (memY a₂).mpr (clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have ha1Y : a₁ ∉ Y := fun hh => SimpleGraph.irrefl C ((memY a₁).mp hh)
  set L := A \ Y with hL
  have hL3 : L.card = 3 := by rw [card_sdiff_of_subset hYA, h6, hY3]
  have memL : ∀ x, x ∈ L ↔ x ∈ A ∧ x ∉ Y := fun x => mem_sdiff
  have ha1L : a₁ ∈ L := (memL a₁).mpr ⟨h.a1, ha1Y⟩
  have noYY : ∀ y y', y ∈ Y → y' ∈ Y → ¬ C.Adj y y' := fun y y' hy hy' hyy' =>
    htf a₁ y y' ((memY y).mp hy) hyy' ((memY y').mp hy').symm
  have NY : ∀ y ∈ Y, ∀ l ∈ L, C.Adj y l := by
    intro y hy l hl
    have hsub : univ.filter (C.Adj y) ⊆ L := by
      intro z hz
      rw [mem_nbr] at hz
      exact (memL z).mpr ⟨inA z y hz.symm, fun hzY => noYY y z hy hzY hz⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [hL3]; exact (d3 y (hYA hy)).ge)
    have : l ∈ univ.filter (C.Adj y) := by rw [heq]; exact hl
    exact mem_nbr.mp this
  have NL : ∀ l l', l ∈ L → l' ∈ L → ¬ C.Adj l l' := by
    intro l l' hl hl' hll'
    have hsub : Y ⊆ univ.filter (C.Adj l) := fun y hy => mem_nbr.mpr (NY y hy l hl).symm
    have heq := eq_of_subset_of_card_le hsub (by rw [hY3]; exact (d3 l ((memL l).mp hl).1).le)
    have : l' ∈ Y := by rw [heq]; exact mem_nbr.mpr hll'
    exact ((memL l').mp hl').2 this
  have bip : ∀ x y, C.Adj x y → (x ∈ L ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ L) := by
    intro x y hxy
    have hx := inA x y hxy
    have hy := inA y x hxy.symm
    by_cases hxY : x ∈ Y
    · right; exact ⟨hxY, (memL y).mpr ⟨hy, fun hyY => noYY x y hxY hyY hxy⟩⟩
    · left
      have hxL : x ∈ L := (memL x).mpr ⟨hx, hxY⟩
      refine ⟨hxL, ?_⟩
      by_contra hyY
      exact NL x y hxL ((memL y).mpr ⟨hy, hyY⟩) hxy
  -- labels
  obtain ⟨r₁, r₂, hr12, hre⟩ := card_eq_two.mp (show (Y.erase a₂).card = 2 by
    rw [card_erase_of_mem ha2Y, hY3])
  obtain ⟨l₁, l₂, hl12, hle'⟩ := card_eq_two.mp (show (L.erase a₁).card = 2 by
    rw [card_erase_of_mem ha1L, hL3])
  have hr1 : r₁ ∈ Y.erase a₂ := by rw [hre]; simp
  have hr2 : r₂ ∈ Y.erase a₂ := by rw [hre]; simp
  have hl1 : l₁ ∈ L.erase a₁ := by rw [hle']; simp
  have hl2 : l₂ ∈ L.erase a₁ := by rw [hle']; simp
  rw [mem_erase] at hr1 hr2 hl1 hl2
  have LY : ∀ x, x ∈ L → x ∉ Y := fun x hx => ((memL x).mp hx).2
  have nA : ∀ x ∈ A, x ≠ v := fun x hx e => hv (e ▸ hx)
  have dLY : ∀ x y, x ∈ L → y ∈ Y → x ≠ y := fun x y hx hy e => LY x hx (e ▸ hy)
  let e : Fin 7 → V := ![a₁, l₁, l₂, a₂, r₁, r₂, v]
  have he : Function.Injective e := inj_of_nodup (by
    simp only [e, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · push Not
      exact ⟨hl1.1.symm, hl2.1.symm, dLY _ _ ha1L ha2Y, dLY _ _ ha1L hr1.2,
        dLY _ _ ha1L hr2.2, nA _ h.a1⟩
    · push Not
      exact ⟨hl12, dLY _ _ hl1.2 ha2Y, dLY _ _ hl1.2 hr1.2, dLY _ _ hl1.2 hr2.2,
        nA _ ((memL _).mp hl1.2).1⟩
    · push Not
      exact ⟨dLY _ _ hl2.2 ha2Y, dLY _ _ hl2.2 hr1.2, dLY _ _ hl2.2 hr2.2,
        nA _ ((memL _).mp hl2.2).1⟩
    · push Not; exact ⟨hr1.1.symm, hr2.1.symm, nA _ h.a2⟩
    · push Not; exact ⟨hr12, nA _ (hYA hr1.2)⟩
    · exact ⟨nA _ (hYA hr2.2), not_false⟩)
  have hidxL : ∀ x ∈ L, ∃ i : Fin 7, i.val < 3 ∧ x = e i := by
    intro x hx
    by_cases h0 : x = a₁
    · exact ⟨0, by decide, h0⟩
    have : x ∈ L.erase a₁ := mem_erase.mpr ⟨h0, hx⟩
    rw [hle'] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have hidxY : ∀ y ∈ Y, ∃ j : Fin 7, 3 ≤ j.val ∧ j.val < 6 ∧ y = e j := by
    intro y hy
    by_cases h0 : y = a₂
    · exact ⟨3, by decide, by decide, h0⟩
    have : y ∈ Y.erase a₂ := mem_erase.mpr ⟨h0, hy⟩
    rw [hre] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨4, by decide, by decide, rfl⟩
    · exact ⟨5, by decide, by decide, rfl⟩
  have hle : ∀ x y, (sideV G A a₁ a₂ v).Adj x y → ∃ i j : Fin 7, x = e i ∧ y = e j ∧
      (t7m.adj i j = true ∧ t7s.adj i j = true) := by
    intro x y hxy
    rcases sideV_adj.mp hxy with ⟨h1, h2, h3⟩ | ⟨e1, -, e3 | e3⟩ | ⟨e1, -, e3 | e3⟩
    · have hC : C.Adj x y := clo_adj.mpr (Or.inl ⟨h1, h2, h3⟩)
      rcases bip x y hC with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨i, hi, rfl⟩ := hidxL x hx
        obtain ⟨j, hj1, hj2, rfl⟩ := hidxY y hy
        refine ⟨i, j, rfl, rfl, (t7_edges i j hi hj1 hj2 (fun hh => ?_)).1⟩
        have : i = 0 := Fin.ext hh.1
        have : j = 3 := Fin.ext hh.2
        subst_vars; exact hn h1
      · obtain ⟨i, hi, rfl⟩ := hidxL y hy
        obtain ⟨j, hj1, hj2, rfl⟩ := hidxY x hx
        refine ⟨j, i, rfl, rfl, (t7_edges i j hi hj1 hj2 (fun hh => ?_)).2⟩
        have : i = 0 := Fin.ext hh.1
        have : j = 3 := Fin.ext hh.2
        subst_vars; exact hn h1.symm
    · exact ⟨6, 0, e1, e3, t7_v.1, t7_v.2.2.1⟩
    · exact ⟨6, 3, e1, e3, t7_v.2.1, t7_v.2.2.2⟩
    · exact ⟨0, 6, e3, e1, by rw [Tab.adj_comm]; exact t7_v.1, by rw [Tab.adj_comm]; exact t7_v.2.2.1⟩
    · exact ⟨3, 6, e3, e1, by rw [Tab.adj_comm]; exact t7_v.2.1, by rw [Tab.adj_comm]; exact t7_v.2.2.2⟩
  by_cases hτ : τ
  · obtain ⟨hp', hH'⟩ := hh_le_tab t7s e he (fun i => (t7_irr i).2) t7s_ok t7s_low
      (H := sideV G A a₁ a₂ v) (fun x y hxy => by
        obtain ⟨i, j, h1, h2, -, h3⟩ := hle x y hxy; exact ⟨i, j, h1, h2, h3⟩)
    refine ⟨_, hp', hH', ?_⟩
    have c1 : tcol t7s e a₁ v = 4 := tcol_apply (t := t7s) he 0 6
    have c2 : tcol t7s e v a₂ = 3 := tcol_apply (t := t7s) he 6 3
    rw [c1, c2]; simp [hτ]
  · obtain ⟨hp', hH'⟩ := hh_le_tab t7m e he (fun i => (t7_irr i).1) t7m_ok t7m_low
      (H := sideV G A a₁ a₂ v) (fun x y hxy => by
        obtain ⟨i, j, h1, h2, h3, -⟩ := hle x y hxy; exact ⟨i, j, h1, h2, h3⟩)
    refine ⟨_, hp', hH', ?_⟩
    have c1 : tcol t7m e a₁ v = 4 := tcol_apply (t := t7m) he 0 6
    have c2 : tcol t7m e v a₂ = 2 := tcol_apply (t := t7m) he 6 3
    rw [c1, c2]; simp [hτ]

/-- An exceptional side (closure K₄ or K₃,₃): the side plus v has (H), and the type can be chosen. -/
theorem side_bad (hc : CubS G) (hAs : A ⊆ spt G) (h : Cut2 G A a₁ b₁ a₂ b₂) (hn : ¬ G.Adj a₁ a₂)
    (hv : v ∉ A) (hbad : Bad (clo G A a₁ a₂ h.ne)) (τ : Prop) :
    ∃ col, ProperCol (sideV G A a₁ a₂ v) col ∧ HH (sideV G A a₁ a₂ v) col ∧
      ((col a₁ v ≤ 2 ↔ col v a₂ ≤ 2) ↔ τ) := by
  rw [Bad, spt_clo hc hAs h hn] at hbad
  rcases hbad with h4 | ⟨h6, htf⟩
  · exact side_bad4 h hn hv h4 τ
  · exact side_bad6 hc hAs h hn hv h6 htf τ

end bad

end Queens
