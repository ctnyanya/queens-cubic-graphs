import Mathlib
import Generic
import IndBase
import IndGraph
import IndTrans
import IndAsm
import IndBad
import IndMain
import GlueSide
import GlueRung

/-!
# Main theorem: every finite cubic graph is a queens graph

Components: K₄ and K₃,₃ use the tables in `Cert` (faithful, i.e. SF); the others have (H) by Theorem 2. Two parts with no edges between them,
each SF ⇒ together SF (`sf_disj`). SF ⇒ faithful ⇒ queens placement (Lemma 1.1).
-/

open Finset Classical

namespace Queens

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two parts with no edges between them, each SF ⇒ together SF. -/
theorem sf_disj {G : SimpleGraph V} {col : V → V → ℕ} (hcs : ∀ x y, col x y = col y x)
    {A : Finset V} (hcut : ∀ x y, x ∈ A → y ∉ A → ¬ G.Adj x y)
    (hA : SF (restr G A) col) (hB : SF (restr G Aᶜ) col) : SF G col := by
  have side : ∀ (B : Finset V), (∀ x y, x ∈ B → y ∉ B → ¬ G.Adj x y) →
      ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ →
      IsStress (restr G B) col (fun x y => if x ∈ B ∧ y ∈ B then w x y else 0)
        (fun x => if x ∈ B then ℓ x else 0) := by
    intro B hcB w ℓ hw
    refine stress_congr (stress_restr hw B) (fun x => ?_)
    by_cases hx : x ∈ B
    · rw [if_pos hx, if_pos hx, cross_zero (fun y hy => hw.2.1 x y (hcB x y hx hy)), sub_zero]
    · rw [if_neg hx, if_neg hx]
  have hcutB : ∀ x y, x ∈ Aᶜ → y ∉ Aᶜ → ¬ G.Adj x y := fun x y hx hy h =>
    hcut y x (by simpa using hy) (by simpa using hx) h.symm
  intro u v κ huv hκ w hw
  · have sA := side A hcut w _ hw
    have sB := side Aᶜ hcutB w _ hw
    have hl := load_eq u v κ
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · obtain ⟨h1, h2⟩ := hA u v κ huv hκ _ (stress_congr sA (fun x => by
        by_cases hx : x ∈ A
        · rw [if_pos hx]
        · rw [if_neg hx, hl, if_neg (ne_of_mem_of_not_mem hu hx).symm,
            if_neg (ne_of_mem_of_not_mem hv hx).symm]))
      exact ⟨h1.1, h2⟩
    · exfalso
      have := load_total hcs sA
      rw [sum_eq_single u (fun x _ hxu => by
          by_cases hx : x ∈ A
          · rw [if_pos hx, hl, if_neg hxu, if_neg (ne_of_mem_of_not_mem hx hv)]
          · rw [if_neg hx]) (fun h => absurd (mem_univ u) h), if_pos hu, hl, if_pos rfl] at this
      exact fv_ne_zero hκ this
    · exfalso
      have := load_total hcs sA
      rw [sum_eq_single v (fun x _ hxv => by
          by_cases hx : x ∈ A
          · rw [if_pos hx, hl, if_neg (ne_of_mem_of_not_mem hx hu), if_neg hxv]
          · rw [if_neg hx]) (fun h => absurd (mem_univ v) h), if_pos hv, hl,
        if_neg (Ne.symm huv), if_pos rfl] at this
      exact fv_ne_zero hκ (neg_eq_zero.mp this)
    · have hu' : u ∈ Aᶜ := by simpa using hu
      have hv' : v ∈ Aᶜ := by simpa using hv
      obtain ⟨h1, h2⟩ := hB u v κ huv hκ _ (stress_congr sB (fun x => by
        by_cases hx : x ∈ Aᶜ
        · rw [if_pos hx]
        · rw [if_neg hx, hl, if_neg (ne_of_mem_of_not_mem hu' hx).symm,
            if_neg (ne_of_mem_of_not_mem hv' hx).symm]))
      exact ⟨h1.1, h2⟩

instance : NeZero t4.n := ⟨by decide⟩
instance : NeZero t6.n := ⟨by decide⟩

theorem t4_adj : ∀ i j : Fin 4, (t4.adj i j = true ↔ i ≠ j) := by decide
theorem t6_adj : ∀ i j : Fin 6, (t6.adj i j = true ↔ ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3))) := by
  decide

section comp
variable {G : SimpleGraph V}

/-- A cubic graph whose support has 4 vertices (K₄) is faithful. -/
theorem sf_k4 (hc : CubS G) (h4 : (spt G).card = 4) : ∃ col, ProperCol G col ∧ SF G col := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (spt G).card by omega)
  have hN : ∀ u ∈ spt G, univ.filter (G.Adj u) = (spt G).erase u := by
    intro u hu
    apply eq_of_subset_of_card_le
    · intro w hw; rw [mem_nbr] at hw
      exact mem_erase.mpr ⟨(G.ne_of_adj hw).symm, spt_of_adj' hw⟩
    · rw [card_erase_of_mem hu, h4]; have := deg3 hc hu; unfold deg at this; omega
  have hadj : ∀ u w, u ∈ spt G → w ∈ spt G → u ≠ w → G.Adj u w := by
    intro u w hu hw huw
    have : w ∈ univ.filter (G.Adj u) := by rw [hN u hu]; exact mem_erase.mpr ⟨huw.symm, hw⟩
    exact mem_nbr.mp this
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := card_eq_three.mp (show ((spt G).erase x).card = 3 by
    rw [card_erase_of_mem hx, h4])
  have mem3 : ∀ y, y ∈ (spt G).erase x ↔ y = a ∨ y = b ∨ y = c := by intro y; rw [he]; simp
  have ha := (mem3 a).mpr (Or.inl rfl)
  have hb := (mem3 b).mpr (Or.inr (Or.inl rfl))
  have hc' := (mem3 c).mpr (Or.inr (Or.inr rfl))
  rw [mem_erase] at ha hb hc'
  let e : Fin 4 → V := ![x, a, b, c]
  have he' : Function.Injective e := inj_of_nodup (by
    simp only [e, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_⟩
    · push Not; exact ⟨ha.1.symm, hb.1.symm, hc'.1.symm⟩
    · push Not; exact ⟨hab, hac⟩
    · exact ⟨hbc, not_false⟩)
  have hidx : ∀ y ∈ spt G, ∃ i : Fin 4, y = e i := by
    intro y hy
    by_cases hyx : y = x
    · exact ⟨0, hyx⟩
    rcases (mem3 y).mp (mem_erase.mpr ⟨hyx, hy⟩) with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hes : ∀ i, e i ∈ spt G := by
    intro i; fin_cases i
    exacts [hx, ha.2, hb.2, hc'.2]
  have hH : ∀ u w, G.Adj u w ↔ ∃ i j : Fin t4.n, u = e i ∧ w = e j ∧ t4.adj i j = true := by
    intro u w
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := hidx u (spt_of_adj h)
      obtain ⟨j, rfl⟩ := hidx w (spt_of_adj' h)
      exact ⟨i, j, rfl, rfl, (t4_adj i j).mpr (fun e' => G.ne_of_adj h (by rw [e']))⟩
    · rintro ⟨i, j, rfl, rfl, h⟩
      exact hadj _ _ (hes i) (hes j) (fun e' => (t4_adj i j).mp h (he' e'))
  exact ⟨_, tab_proper he' t4_ok hH, tab_sf he' t4_ok hH⟩

/-- A cubic graph whose support has 6 vertices and no triangle (K₃,₃) is faithful. -/
theorem sf_k33 (hc : CubS G) (h6 : (spt G).card = 6) (htf : TriFree G) :
    ∃ col, ProperCol G col ∧ SF G col := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (spt G).card by omega)
  set Y := univ.filter (G.Adj x) with hY
  have memY : ∀ y, y ∈ Y ↔ G.Adj x y := fun y => mem_nbr
  have hY3 : Y.card = 3 := deg3 hc hx
  have hYs : Y ⊆ spt G := fun y hy => spt_of_adj' ((memY y).mp hy)
  set L := spt G \ Y with hL
  have hL3 : L.card = 3 := by rw [card_sdiff_of_subset hYs, h6, hY3]
  have memL : ∀ y, y ∈ L ↔ y ∈ spt G ∧ y ∉ Y := fun y => mem_sdiff
  have hxL : x ∈ L := (memL x).mpr ⟨hx, fun h => SimpleGraph.irrefl G ((memY x).mp h)⟩
  have noYY : ∀ y y', y ∈ Y → y' ∈ Y → ¬ G.Adj y y' := fun y y' hy hy' h =>
    htf x y y' ((memY y).mp hy) h ((memY y').mp hy').symm
  have NY : ∀ y ∈ Y, ∀ l ∈ L, G.Adj y l := by
    intro y hy l hl
    have hsub : univ.filter (G.Adj y) ⊆ L := fun z hz => by
      rw [mem_nbr] at hz
      exact (memL z).mpr ⟨spt_of_adj' hz, fun hzY => noYY y z hy hzY hz⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [hL3]; exact (deg3 hc (hYs hy)).ge)
    have : l ∈ univ.filter (G.Adj y) := by rw [heq]; exact hl
    exact mem_nbr.mp this
  have NL : ∀ l l', l ∈ L → l' ∈ L → ¬ G.Adj l l' := by
    intro l l' hl hl' h
    have hsub : Y ⊆ univ.filter (G.Adj l) := fun y hy => mem_nbr.mpr (NY y hy l hl).symm
    have heq := eq_of_subset_of_card_le hsub (by rw [hY3]; exact (deg3 hc ((memL l).mp hl).1).le)
    have : l' ∈ Y := by rw [heq]; exact mem_nbr.mpr h
    exact ((memL l').mp hl').2 this
  obtain ⟨y₀, y₁, y₂, h01, h02, h12, hYe⟩ := card_eq_three.mp hY3
  obtain ⟨l₁, l₂, hl12, hLe⟩ := card_eq_two.mp (show (L.erase x).card = 2 by
    rw [card_erase_of_mem hxL, hL3])
  have mY : ∀ y, y ∈ Y ↔ y = y₀ ∨ y = y₁ ∨ y = y₂ := by intro y; rw [hYe]; simp
  have mL : ∀ y, y ∈ L ↔ y = x ∨ y = l₁ ∨ y = l₂ := by
    intro y
    constructor
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      have : y ∈ L.erase x := mem_erase.mpr ⟨hyx, hy⟩
      rw [hLe] at this; simp at this; tauto
    · rintro (e | e | e) <;> rw [e]
      · exact hxL
      · have : l₁ ∈ L.erase x := by rw [hLe]; simp
        exact mem_of_mem_erase this
      · have : l₂ ∈ L.erase x := by rw [hLe]; simp
        exact mem_of_mem_erase this
  have hl1L := (mL l₁).mpr (Or.inr (Or.inl rfl))
  have hl2L := (mL l₂).mpr (Or.inr (Or.inr rfl))
  have hx1 : x ≠ l₁ := by
    intro e; have : l₁ ∈ L.erase x := by rw [hLe]; simp
    exact (mem_erase.mp this).1 e.symm
  have hx2 : x ≠ l₂ := by
    intro e; have : l₂ ∈ L.erase x := by rw [hLe]; simp
    exact (mem_erase.mp this).1 e.symm
  have dLY : ∀ u w, u ∈ L → w ∈ Y → u ≠ w := fun u w hu hw e => ((memL u).mp hu).2 (e ▸ hw)
  have hy0 := (mY y₀).mpr (Or.inl rfl)
  have hy1 := (mY y₁).mpr (Or.inr (Or.inl rfl))
  have hy2 := (mY y₂).mpr (Or.inr (Or.inr rfl))
  let e : Fin 6 → V := ![x, l₁, l₂, y₀, y₁, y₂]
  have he' : Function.Injective e := inj_of_nodup (by
    simp only [e, List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · push Not
      exact ⟨hx1, hx2, dLY _ _ hxL hy0, dLY _ _ hxL hy1, dLY _ _ hxL hy2⟩
    · push Not; exact ⟨hl12, dLY _ _ hl1L hy0, dLY _ _ hl1L hy1, dLY _ _ hl1L hy2⟩
    · push Not; exact ⟨dLY _ _ hl2L hy0, dLY _ _ hl2L hy1, dLY _ _ hl2L hy2⟩
    · push Not; exact ⟨h01, h02⟩
    · exact ⟨h12, not_false⟩)
  have iL : ∀ u ∈ L, ∃ i : Fin 6, i.val < 3 ∧ u = e i := by
    intro u hu
    rcases (mL u).mp hu with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  have iY : ∀ u ∈ Y, ∃ i : Fin 6, 3 ≤ i.val ∧ u = e i := by
    intro u hu
    rcases (mY u).mp hu with rfl | rfl | rfl
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
  have eL : ∀ i : Fin 6, i.val < 3 → e i ∈ L := by
    intro i hi; fin_cases i <;> simp at hi
    exacts [hxL, hl1L, hl2L]
  have eY : ∀ i : Fin 6, 3 ≤ i.val → e i ∈ Y := by
    intro i hi; fin_cases i <;> simp at hi
    exacts [hy0, hy1, hy2]
  have hH : ∀ u w, G.Adj u w ↔ ∃ i j : Fin t6.n, u = e i ∧ w = e j ∧ t6.adj i j = true := by
    intro u w
    constructor
    · intro h
      have hu := spt_of_adj h
      have hw := spt_of_adj' h
      by_cases huY : u ∈ Y
      · have hwL : w ∈ L := (memL w).mpr ⟨hw, fun hwY => noYY u w huY hwY h⟩
        obtain ⟨i, hi, rfl⟩ := iY u huY
        obtain ⟨j, hj, rfl⟩ := iL w hwL
        exact ⟨i, j, rfl, rfl, (t6_adj i j).mpr (Or.inr ⟨hi, hj⟩)⟩
      · have huL : u ∈ L := (memL u).mpr ⟨hu, huY⟩
        have hwY : w ∈ Y := by
          by_contra hh; exact NL u w huL ((memL w).mpr ⟨hw, hh⟩) h
        obtain ⟨i, hi, rfl⟩ := iL u huL
        obtain ⟨j, hj, rfl⟩ := iY w hwY
        exact ⟨i, j, rfl, rfl, (t6_adj i j).mpr (Or.inl ⟨hi, hj⟩)⟩
    · rintro ⟨i, j, rfl, rfl, h⟩
      rcases (t6_adj i j).mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact (NY _ (eY j hj) _ (eL i hi)).symm
      · exact NY _ (eY i hi) _ (eL j hj)
  exact ⟨_, tab_proper he' t6_ok hH, tab_sf he' t6_ok hH⟩

/-- A set closed under adjacency is closed under reachability. -/
theorem closed_reach {B : Finset V} (hB : Closed G B) {x y : V} (hx : x ∈ B) (h : G.Reachable x y) :
    y ∈ B := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons h' _ ih => exact ih (by by_contra hh; exact hB _ _ hx hh h')

/-- Every graph that is cubic on its support has a faithful proper colouring (each component separately). -/
theorem sf_all (hB : BaseCase) : ∀ n (G : SimpleGraph V), (spt G).card = n → CubS G →
    ∃ col, ProperCol G col ∧ SF G col := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hc
  by_cases h0 : n = 0
  · have he : spt G = ∅ := card_eq_zero.mp (hn.trans h0)
    have hno : ∀ x y, ¬ G.Adj x y := fun x y hxy => by
      have := spt_of_adj hxy; rw [he] at this; simp at this
    exact ⟨fun _ _ => 1, ⟨fun _ _ => rfl, fun x y h => absurd h (hno x y),
      fun x y _ h _ _ => absurd h (hno x y)⟩, (hh_empty he _).1⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (spt G).card by omega)
  set C := univ.filter (G.Reachable x) with hCdef
  have memC : ∀ y, y ∈ C ↔ G.Reachable x y := by intro y; simp [hCdef]
  have hCcl : Closed G C := fun u w hu hw h =>
    hw ((memC w).mpr (((memC u).mp hu).trans h.reachable))
  have hCcl' : Closed G Cᶜ := fun u w hu hw h =>
    (mem_compl.mp hu) (by by_contra hh; exact hCcl w u (by simpa using hw) hh h.symm)
  have hxC : x ∈ C := (memC x).mpr (SimpleGraph.Reachable.refl x)
  -- the component
  have degC : ∀ y, y ∈ C → deg (restr G C) y = deg G y := by
    intro y hy; unfold deg; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, restr_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, hy, by by_contra hh; exact hCcl y z hy hh h⟩⟩
  have degC0 : ∀ y, y ∉ C → deg (restr G C) y = 0 := by
    intro y hy; rw [deg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz; exact hy (mem_nbr.mp hz).2.1
  have degR : ∀ y, y ∉ C → deg (restr G Cᶜ) y = deg G y := by
    intro y hy; unfold deg; congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, restr_adj, mem_compl]
    exact ⟨fun h => h.1, fun h => ⟨h, hy, fun hz => hCcl z y hz hy h.symm⟩⟩
  have degR0 : ∀ y, y ∈ C → deg (restr G Cᶜ) y = 0 := by
    intro y hy; rw [deg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz; exact (mem_compl.mp (mem_nbr.mp hz).2.1) hy
  have hcC : CubS (restr G C) := fun y => by
    by_cases hy : y ∈ C
    · rw [degC y hy]; exact hc y
    · rw [degC0 y hy]; exact Or.inl rfl
  have hcR : CubS (restr G Cᶜ) := fun y => by
    by_cases hy : y ∈ C
    · rw [degR0 y hy]; exact Or.inl rfl
    · rw [degR y hy]; exact hc y
  have sptC : ∀ y, y ∈ spt (restr G C) → y ∈ C := fun y hy => by
    obtain ⟨z, hz⟩ := mem_spt.mp hy; exact hz.2.1
  have hconC : ConS (restr G C) := by
    intro B hB
    by_cases hex : ∃ y ∈ B, y ∈ spt (restr G C)
    · right
      obtain ⟨y, hyB, hys⟩ := hex
      have hBC : Closed G (B ∩ C) := by
        intro u w hu hw h
        rw [mem_inter] at hu
        have hwC : w ∈ C := by by_contra hh; exact hCcl u w hu.2 hh h
        exact hB u w hu.1 (fun hwB => hw (mem_inter.mpr ⟨hwB, hwC⟩)) ⟨h, hu.2, hwC⟩
      intro w hw
      have hyC := sptC y hys
      have hwC := sptC w hw
      have hr : G.Reachable y w := ((memC y).mp hyC).symm.trans ((memC w).mp hwC)
      exact (mem_inter.mp (closed_reach hBC (mem_inter.mpr ⟨hyB, hyC⟩) hr)).1
    · left; push Not at hex; exact hex
  have hRn : (spt (restr G Cᶜ)).card < n := by
    rw [← hn]
    apply card_lt_card
    refine ⟨fun y hy => ?_, fun hh => ?_⟩
    · obtain ⟨z, hz⟩ := mem_spt.mp hy; exact spt_of_adj hz.1
    · obtain ⟨z, hz⟩ := mem_spt.mp (hh hx); exact (mem_compl.mp hz.2.1) hxC
  obtain ⟨colR, hpR, hSR⟩ := ih _ hRn _ rfl hcR
  have hCside : ∃ colC, ProperCol (restr G C) colC ∧ SF (restr G C) colC := by
    by_cases hbad : Bad (restr G C)
    · rcases hbad with h4 | ⟨h6, htf⟩
      · exact sf_k4 hcC h4
      · exact sf_k33 hcC h6 htf
    · obtain ⟨col, hp, hH⟩ := thm2 hB _ (restr G C) rfl hcC hconC hbad
      exact ⟨col, hp, hH.1⟩
  obtain ⟨colC, hpC, hSC⟩ := hCside
  have hp := mix_proper (G := G) (X := C) hpC hpR (cross := fun _ _ => 1) (fun _ _ => rfl)
    (fun u w h hw => absurd hw (by
      by_cases hu : u ∈ C
      · exact hCcl u w hu (h.mp hu)
      · exact fun hw' => hCcl w u (by tauto) hu hw'.symm))
    (fun u w hu hw h => absurd h (hCcl u w hu hw))
    (fun u w hu hw h => absurd h.symm (hCcl w u hw hu))
    (fun u y z hy hz _ h1 _ => by
      by_cases hu : u ∈ C
      · exact hCcl u y hu (h1.mp hu) hy
      · exact hCcl y u (by tauto) hu hy.symm)
  refine ⟨_, hp, sf_disj hp.symm (A := C) hCcl ?_ ?_⟩
  · exact sf_congr (fun u w h => (mix_in h.2.1 h.2.2).symm) hSC
  · exact sf_congr (fun u w h => (mix_out (by simpa using h.2.1) (by simpa using h.2.2)).symm) hSR

end comp

/-- Main theorem: every finite simple cubic graph is a queens graph (adjacent ⟺ attacking, no three queens on a line).
    Hypothesis: the computer check up to 18 vertices (`BaseCase`). -/
theorem queens_all (hB : BaseCase) (G : SimpleGraph V) [DecidableRel G.Adj] (hc : Cubic G) :
    ∃ Z : V → ℤ × ℤ, Function.Injective Z ∧ (∀ x y, x ≠ y → (Attack (Z x) (Z y) ↔ G.Adj x y)) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ OnOneLine (Z x) (Z y) (Z z)) := by
  have hcS : CubS G := by
    intro x; right
    rw [← hc x, SimpleGraph.neighborFinset_eq_filter]
    unfold deg; congr 1; ext; simp
  obtain ⟨col, hp, hS⟩ := sf_all hB _ G rfl hcS
  exact queens_of_faithful hp (faithful_of_sf hp.symm hS)

end Queens
