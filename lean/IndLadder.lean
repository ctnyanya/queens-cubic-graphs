import Mathlib
import GlueBase
import GlueRung
import IndBase
import IndGraph
import IndClo
import IndSide
import IndBad
import IndAsm
import IndBridge
import D4

/-!
# Ladder sides

If the two interfaces p, q of a side S are adjacent (a rung), then S minus p and q is again a side of a 2-edge cut (with no bridges, its two new interfaces are distinct).
By induction on the size of S: S has a colouring satisfying (H), and the free colours at p and q can be any two prescribed distinct colours (`ladder`).
The innermost side has nonadjacent interfaces: its closure has (H) by induction or by a certificate. Each rung is added with `glue_rung` (`rung_step`).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_fourth (a b c : ℕ) : ∃ x ∈ ({1,2,3,4} : Finset ℕ), x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c
  · exact ⟨1, by simp, h1⟩
  by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c
  · exact ⟨2, by simp, h2⟩
  by_cases h3 : 3 ≠ a ∧ 3 ≠ b ∧ 3 ≠ c
  · exact ⟨3, by simp, h3⟩
  by_cases h4 : 4 ≠ a ∧ 4 ≠ b ∧ 4 ≠ c
  · exact ⟨4, by simp, h4⟩
  exfalso
  simp only [not_and_or, not_not] at h1 h2 h3 h4
  omega

/-- A vertex with two neighbours outside T, while no other vertex of T has edges leaving T ⇒ there is a bridge. -/
theorem bridge_of_two {G : SimpleGraph V} (hcon : ConS G) {T : Finset V} {w u v : V}
    (hT : T ⊆ spt G) (hw : w ∈ T) (hu : G.Adj w u) (hv : G.Adj w v) (huv : u ≠ v) (huT : u ∉ T)
    (hvT : v ∉ T) (hcut : ∀ x y, x ∈ T → y ∉ T → G.Adj x y → x = w) (hc : CubS G)
    (hne : (T.erase w).Nonempty) : ∃ R, Side G R ∧ (cutS G R).card = 1 := by
  obtain ⟨r, hr, -, -, hN⟩ := third_nbr (deg3 hc (hT hw)) hu hv huv
  have hside : Side G (T.erase w) :=
    ⟨fun x hx => hT (mem_of_mem_erase hx), hne, ⟨w, mem_sdiff.mpr ⟨hT hw, notMem_erase w T⟩⟩⟩
  refine ⟨_, hside, le_antisymm ?_ (cut_pos hcon hside)⟩
  calc (cutS G (T.erase w)).card ≤ ({(r, w)} : Finset (V × V)).card := by
        apply card_le_card
        intro p hp
        rw [mem_cutS, mem_erase, mem_erase] at hp
        obtain ⟨⟨hpw, hpT⟩, hy, hadj⟩ := hp
        rw [mem_singleton]
        by_cases hyT : p.2 ∈ T
        · have e : p.2 = w := by
            by_contra hh; exact hy ⟨hh, hyT⟩
          rcases hN p.1 (e ▸ hadj.symm) with e' | e' | e'
          · exact absurd (e' ▸ hpT) huT
          · exact absurd (e' ▸ hpT) hvT
          · exact Prod.ext e' e
        · exact absurd (hcut p.1 p.2 hpT hyT hadj) hpw
    _ = 1 := card_singleton _

theorem free_perm {H : SimpleGraph V} {col : V → V → ℕ} {σ : ℕ → ℕ} (hσ : D4 σ)
    (hp : ProperCol H col) {x : V} {f : ℕ} (hfC : f ∈ ({1,2,3,4} : Finset ℕ))
    (hf : Free H col x f) : Free H (fun a b => σ (col a b)) x (σ f) :=
  fun y hy e => hf y hy (hσ.inj (hp.range x y hy) hfC e)

section rung
variable {G : SimpleGraph V} {S : Finset V} {p q p' q' : V}

/-- Adding one rung: S′ = S minus p, q; p is joined to p′, q to q′, and p, q are adjacent. -/
theorem rung_step (hpS : p ∈ S) (hqS : q ∈ S) (hpq : G.Adj p q) (hpp : G.Adj p p')
    (hqq : G.Adj q q') (hp'S : p' ∈ S) (hq'S : q' ∈ S) (hp'q' : p' ≠ q') (hp'p : p' ≠ p)
    (hp'q : p' ≠ q) (hq'p : q' ≠ p) (hq'q : q' ≠ q)
    (hNp : ∀ z ∈ S, G.Adj p z → z = q ∨ z = p') (hNq : ∀ z ∈ S, G.Adj q z → z = p ∨ z = q')
    {colC : V → V → ℕ} {s t x k₁ k₂ : ℕ}
    (hpC : ProperCol (restr G ((S.erase p).erase q)) colC)
    (hHC : HH (restr G ((S.erase p).erase q)) colC)
    (hfs : Free (restr G ((S.erase p).erase q)) colC p' s)
    (hft : Free (restr G ((S.erase p).erase q)) colC q' t)
    (hsC : s ∈ ({1,2,3,4} : Finset ℕ)) (htC : t ∈ ({1,2,3,4} : Finset ℕ))
    (hxC : x ∈ ({1,2,3,4} : Finset ℕ)) (hxs : x ≠ s) (hxt : x ≠ t) (hxk1 : x ≠ k₁)
    (hxk2 : x ≠ k₂) (hsk : s ≠ k₁) (htk : t ≠ k₂) :
    ∃ col, ProperCol (restr G S) col ∧ HH (restr G S) col ∧ Free (restr G S) col p k₁ ∧
      Free (restr G S) col q k₂ := by
  have hpq' : p ≠ q := G.ne_of_adj hpq
  set S' := (S.erase p).erase q with hS'
  have memS' : ∀ z, z ∈ S' ↔ z ∈ S ∧ z ≠ p ∧ z ≠ q := by
    intro z; simp only [hS', mem_erase]; tauto
  set col := upd (upd (upd colC p p' s) q q' t) p q x with hcol
  have hcs : ∀ a b, col a b = col b a := upd_symm (upd_symm (upd_symm hpC.symm _ _ _) _ _ _) _ _ _
  have vpp : col p p' = s := by
    simp [hcol, upd, hp'q, hpq', hp'p.symm, hq'p.symm]
  have vqq : col q q' = t := by
    simp [hcol, upd, hq'p, hpq', hpq'.symm, hq'q.symm]
  have vpq : col p q = x := by simp [hcol, upd]
  have coff : ∀ a b, a ∈ S' → b ∈ S' → col a b = colC a b := by
    intro a b ha hb
    rw [memS'] at ha hb
    simp [hcol, upd, ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  have hp'S' : p' ∈ S' := (memS' p').mpr ⟨hp'S, hp'p, hp'q⟩
  have hq'S' : q' ∈ S' := (memS' q').mpr ⟨hq'S, hq'p, hq'q⟩
  -- the edges in S
  have cls : ∀ a b, (restr G S).Adj a b → (a = p ∧ (b = p' ∨ b = q)) ∨ (a = q ∧ (b = q' ∨ b = p)) ∨
      (a ≠ p ∧ a ≠ q ∧ ((b = p ∧ a = p') ∨ (b = q ∧ a = q') ∨ (restr G S').Adj a b)) := by
    rintro a b ⟨h, ha, hb⟩
    by_cases hap : a = p
    · subst hap; rcases hNp b hb h with e | e
      · exact Or.inl ⟨rfl, Or.inr e⟩
      · exact Or.inl ⟨rfl, Or.inl e⟩
    by_cases haq : a = q
    · subst haq; rcases hNq b hb h with e | e
      · exact Or.inr (Or.inl ⟨rfl, Or.inr e⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inl e⟩)
    refine Or.inr (Or.inr ⟨hap, haq, ?_⟩)
    by_cases hbp : b = p
    · subst hbp; rcases hNp a ha h.symm with e | e
      · exact absurd e haq
      · exact Or.inl ⟨rfl, e⟩
    by_cases hbq : b = q
    · subst hbq; rcases hNq a ha h.symm with e | e
      · exact absurd e hap
      · exact Or.inr (Or.inl ⟨rfl, e⟩)
    exact Or.inr (Or.inr ⟨h, (memS' a).mpr ⟨ha, hap, haq⟩, (memS' b).mpr ⟨hb, hbp, hbq⟩⟩)
  have hp : ProperCol (restr G S) col := by
    refine ⟨hcs, fun a b hab => ?_, fun a y z hy hz hyz => ?_⟩
    · rcases cls a b hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h⟩
      · rw [vpp]; exact hsC
      · rw [vpq]; exact hxC
      · rw [vqq]; exact htC
      · rw [hcs, vpq]; exact hxC
      · rw [hcs, vpp]; exact hsC
      · rw [hcs, vqq]; exact htC
      · rw [coff a b h.2.1 h.2.2]; exact hpC.range a b h
    · by_cases hap : a = p
      · rw [hap] at hy hz ⊢
        have ny : ∀ w, (restr G S).Adj p w → w = p' ∨ w = q := fun w hw => by
          rcases cls p w hw with ⟨-, h⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact h
          · exact absurd e hpq'
          · exact absurd rfl e
        rcases ny y hy with ey | ey <;> rcases ny z hz with ez | ez <;> rw [ey, ez] at hyz ⊢
        · exact absurd rfl hyz
        · rw [vpp, vpq]; exact hxs.symm
        · rw [vpp, vpq]; exact hxs
        · exact absurd rfl hyz
      by_cases haq : a = q
      · rw [haq] at hy hz ⊢
        have ny : ∀ w, (restr G S).Adj q w → w = q' ∨ w = p := fun w hw => by
          rcases cls q w hw with ⟨e, -⟩ | ⟨-, h⟩ | ⟨-, e, -⟩
          · exact absurd e hpq'.symm
          · exact h
          · exact absurd rfl e
        rcases ny y hy with ey | ey <;> rcases ny z hz with ez | ez <;> rw [ey, ez] at hyz ⊢
        · exact absurd rfl hyz
        · rw [vqq, hcs, vpq]; exact hxt.symm
        · rw [vqq, hcs, vpq]; exact hxt
        · exact absurd rfl hyz
      have ny : ∀ w, (restr G S).Adj a w → (w = p ∧ a = p') ∨ (w = q ∧ a = q') ∨
          (restr G S').Adj a w := fun w hw => by
        rcases cls a w hw with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, h⟩
        · exact absurd e hap
        · exact absurd e haq
        · exact h
      rcases ny y hy with ⟨ey, ea⟩ | ⟨ey, ea⟩ | hy' <;>
        rcases ny z hz with ⟨ez, ea'⟩ | ⟨ez, ea'⟩ | hz'
      · exact absurd (ey.trans ez.symm) hyz
      · exact absurd (ea.symm.trans ea') hp'q'
      · rw [ey, ea, hcs, vpp, coff _ _ (ea ▸ hz'.2.1) hz'.2.2]
        rw [ea] at hz'; exact (hfs z hz').symm
      · exact absurd (ea'.symm.trans ea) hp'q'
      · exact absurd (ey.trans ez.symm) hyz
      · rw [ey, ea, hcs, vqq, coff _ _ (ea ▸ hz'.2.1) hz'.2.2]
        rw [ea] at hz'; exact (hft z hz').symm
      · rw [ez, ea', hcs p' p, vpp, coff _ _ (ea' ▸ hy'.2.1) hy'.2.2]
        rw [ea'] at hy'; exact hfs y hy'
      · rw [ez, ea', hcs q' q, vqq, coff _ _ (ea' ▸ hy'.2.1) hy'.2.2]
        rw [ea'] at hy'; exact hft y hy'
      · rw [coff _ _ hy'.2.1 hy'.2.2, coff _ _ hz'.2.1 hz'.2.2]
        exact hpC.proper a y z hy' hz' hyz
  refine ⟨col, hp, ?_, ?_, ?_⟩
  · refine glue_rung (S' := restr G S') (p := p') (q := q') (p₀ := p) (q₀ := q) hp hp'q' hpq'
      hp'p.symm hq'p.symm hp'q.symm hq'q.symm (fun a b => ?_) (fun z => ?_)
      (hh_congr (fun a b h => (coff a b h.2.1 h.2.2).symm) hHC)
    · constructor
      · intro h
        rcases cls a b h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inl h'
      · rintro (⟨h, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩)
        · exact ⟨h, ((memS' a).mp h1).1, ((memS' b).mp h2).1⟩
        · exact ⟨hpp, hpS, hp'S⟩
        · exact ⟨hpp.symm, hp'S, hpS⟩
        · exact ⟨hqq, hqS, hq'S⟩
        · exact ⟨hqq.symm, hq'S, hqS⟩
        · exact ⟨hpq, hpS, hqS⟩
        · exact ⟨hpq.symm, hqS, hpS⟩
    · exact ⟨fun h => ((memS' p).mp h.2.1).2.1 rfl, fun h => ((memS' q).mp h.2.1).2.2 rfl⟩
  · intro y hy
    rcases cls p y hy with ⟨-, rfl | rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · rw [vpp]; exact hsk
    · rw [vpq]; exact hxk1
    · exact absurd e hpq'
    · exact absurd rfl e
  · intro y hy
    rcases cls q y hy with ⟨e, -⟩ | ⟨-, rfl | rfl⟩ | ⟨-, e, -⟩
    · exact absurd e hpq'.symm
    · rw [vqq]; exact htk
    · rw [hcs, vpq]; exact hxk2
    · exact absurd rfl e

end rung

section lad
variable {G : SimpleGraph V} {n : ℕ}

/-- Ladder side: a side whose interfaces are adjacent has a colouring satisfying (H), and the free colours at the interfaces can be prescribed (distinct). -/
theorem ladder
    (IH : ∀ H : SimpleGraph V, (spt H).card < n → CubS H → ConS H → ¬ Bad H →
      ∃ col, ProperCol H col ∧ HH H col)
    (hc : CubS G) (hcon : ConS G) (hn : (spt G).card = n)
    (hnob : ∀ A, Side G A → (cutS G A).card ≠ 1) :
    ∀ m (S : Finset V) (p p₀ q q₀ : V), S.card = m → S ⊆ spt G → Cut2 G S p p₀ q q₀ → G.Adj p q →
    ∀ k₁ k₂, k₁ ∈ ({1,2,3,4} : Finset ℕ) → k₂ ∈ ({1,2,3,4} : Finset ℕ) → k₁ ≠ k₂ →
    ∃ col, ProperCol (restr G S) col ∧ HH (restr G S) col ∧ Free (restr G S) col p k₁ ∧
      Free (restr G S) col q k₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro S p p₀ q q₀ hm hSs hS hpq k₁ k₂ hk1 hk2 hk12
  have hp₀q : p₀ ≠ q := fun e => hS.b1 (e ▸ hS.a2)
  have hq₀p : q₀ ≠ p := fun e => hS.b2 (e ▸ hS.a1)
  obtain ⟨p', hpp', hp'p₀, hp'q, hNp⟩ := third_nbr (deg3 hc (hSs hS.a1)) hS.e1 hpq hp₀q
  obtain ⟨q', hqq', hq'q₀, hq'p, hNq⟩ := third_nbr (deg3 hc (hSs hS.a2)) hS.e2 hpq.symm hq₀p
  have hp'S : p' ∈ S := by by_contra hh; exact hp'p₀ (hS.out1 hh hpp')
  have hq'S : q' ∈ S := by by_contra hh; exact hq'q₀ (hS.out2 hh hqq')
  have hp'p : p' ≠ p := (G.ne_of_adj hpp').symm
  have hq'q : q' ≠ q := (G.ne_of_adj hqq').symm
  have hNpS : ∀ z ∈ S, G.Adj p z → z = q ∨ z = p' := fun z hz h => by
    rcases hNp z h with e | e | e
    · exact absurd (e ▸ hz) hS.b1
    · exact Or.inl e
    · exact Or.inr e
  have hNqS : ∀ z ∈ S, G.Adj q z → z = p ∨ z = q' := fun z hz h => by
    rcases hNq z h with e | e | e
    · exact absurd (e ▸ hz) hS.b2
    · exact Or.inl e
    · exact Or.inr e
  set S' := (S.erase p).erase q with hS'
  have memS' : ∀ z, z ∈ S' ↔ z ∈ S ∧ z ≠ p ∧ z ≠ q := by
    intro z; simp only [hS', mem_erase]; tauto
  have hp'S' : p' ∈ S' := (memS' p').mpr ⟨hp'S, hp'p, hp'q⟩
  have hq'S' : q' ∈ S' := (memS' q').mpr ⟨hq'S, hq'p, hq'q⟩
  have hS's : S' ⊆ spt G := fun z hz => hSs ((memS' z).mp hz).1
  have hpS' : p ∉ S' := fun h => ((memS' p).mp h).2.1 rfl
  have hqS' : q ∉ S' := fun h => ((memS' q).mp h).2.2 rfl
  have cutS' : ∀ x y, x ∈ S' → y ∉ S' → G.Adj x y → (x = p' ∧ y = p) ∨ (x = q' ∧ y = q) := by
    intro x y hx hy hxy
    obtain ⟨hxS, hxp, hxq⟩ := (memS' x).mp hx
    by_cases hyS : y ∈ S
    · by_cases hyp : y = p
      · subst hyp
        rcases hNpS x hxS hxy.symm with e | e
        · exact absurd e hxq
        · exact Or.inl ⟨e, rfl⟩
      · have hyq : y = q := by
          by_contra hh; exact hy ((memS' y).mpr ⟨hyS, hyp, hh⟩)
        subst hyq
        rcases hNqS x hxS hxy.symm with e | e
        · exact absurd e hxp
        · exact Or.inr ⟨e, rfl⟩
    · rcases hS.cut x y hxS hyS hxy with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd e hxp
      · exact absurd e hxq
  -- the two new interfaces are distinct (otherwise there is a bridge)
  have hp'q' : p' ≠ q' := by
    intro e
    obtain ⟨r, hr, hrp, hrq, -⟩ := third_nbr (deg3 hc (hSs hp'S)) hpp'.symm
      (e ▸ hqq'.symm) (G.ne_of_adj hpq)
    have hrS : r ∈ S := hS.inner hp'S hp'p hp'q hr
    obtain ⟨R, hR, hR1⟩ := bridge_of_two hcon hS's hp'S' hpp'.symm (e ▸ hqq'.symm)
      (G.ne_of_adj hpq) hpS' hqS' (fun x y hx hy hxy => by
        rcases cutS' x y hx hy hxy with ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact h.trans e.symm) hc
      ⟨r, mem_erase.mpr ⟨(G.ne_of_adj hr).symm, (memS' r).mpr ⟨hrS, hrp, hrq⟩⟩⟩
    exact hnob R hR hR1
  have hS'c : Cut2 G S' p' p q' q :=
    ⟨hp'S', hq'S', hpS', hqS', hpp'.symm, hqq'.symm, hp'q', cutS'⟩
  have hS'm : S'.card < m := by
    rw [← hm, hS', card_erase_of_mem (mem_erase.mpr ⟨(G.ne_of_adj hpq).symm, hS.a2⟩),
      card_erase_of_mem hS.a1]
    have : 0 < S.card := card_pos.mpr ⟨p, hS.a1⟩
    omega
  have step := fun {colC : V → V → ℕ} {s t x : ℕ} => rung_step (G := G) (S := S) (k₁ := k₁)
    (k₂ := k₂) (colC := colC) (s := s) (t := t) (x := x) hS.a1 hS.a2 hpq hpp' hqq' hp'S hq'S
    hp'q' hp'p hp'q hq'p hq'q hNpS hNqS
  by_cases hadj : G.Adj p' q'
  · -- the next rung
    obtain ⟨colC, hpC, hHC, hf1, hf2⟩ := ihm _ hS'm S' p' p q' q rfl hS's hS'c hadj k₂ k₁ hk2 hk1
      hk12.symm
    obtain ⟨x, hxC, hx1, hx2, -⟩ := exists_fourth k₁ k₂ k₂
    exact step hpC hHC hf1 hf2 hk2 hk1 hxC hx2 hx1 hx1 hx2 hk12.symm hk12
  · -- the end block
    have hS'n : S'.card < n := by
      rw [← hn]
      exact card_lt_card ⟨hS's, fun hh => hpS' (hh (hSs hS.a1))⟩
    by_cases hbad : Bad (clo G S' p' q' hS'c.ne)
    · obtain ⟨colB, hpB, hHB, -⟩ := side_bad hc hS's hS'c hadj hpS' hbad True
      have hle : ∀ a b, (restr G S').Adj a b → (sideV G S' p' q' p).Adj a b := fun a b h => Or.inl h
      have hpB' := proper_sub hle hpB
      have hHB' := hh_sub hpB.symm hle hHB
      have hf1 := free_of_sideV hpS' hpB (Or.inl rfl) (x := p') (a₂ := q')
      have hf2 := free_of_sideV hpS' hpB (Or.inr rfl) (x := q') (a₁ := p')
      have hv1 : (sideV G S' p' q' p).Adj p' p :=
        sideV_adj.mpr (Or.inr (Or.inr ⟨rfl, hp'p, Or.inl rfl⟩))
      have hv2 : (sideV G S' p' q' p).Adj q' p :=
        sideV_adj.mpr (Or.inr (Or.inr ⟨rfl, hq'p, Or.inr rfl⟩))
      have hf1C := hpB.range _ _ hv1
      have hf2C := hpB.range _ _ hv2
      have hf12 : colB p' p ≠ colB q' p := by
        rw [hpB.symm p' p, hpB.symm q' p]
        exact hpB.proper p p' q' hv1.symm hv2.symm hp'q'
      obtain ⟨σ, hσ, hσ1⟩ := col_trans hf1C hk2
      have ht := hσ.mem hf2C
      have htk : σ (colB q' p) ≠ k₂ := fun e => hf12 (hσ.inj hf1C hf2C (hσ1.trans e.symm))
      obtain ⟨x, hxC, hx1, hx2, hxt⟩ := exists_fourth k₁ k₂ (σ (colB q' p))
      refine step (hσ.proper hpB') (hσ.hh hpB' hHB') ?_ (free_perm hσ hpB' hf2C hf2)
        hk2 ht hxC hx2 hxt hx1 hx2 hk12.symm htk
      rw [← hσ1]; exact free_perm hσ hpB' hf1C hf1
    · obtain ⟨colK, hpK, hHK⟩ := IH _ (by rw [spt_clo hc hS's hS'c hadj]; exact hS'n)
        (cubs_clo hc hS's hS'c hadj) (cons_clo hc hcon hS's hS'c hadj) hbad
      have hle : ∀ a b, (restr G S').Adj a b → (clo G S' p' q' hS'c.ne).Adj a b :=
        fun a b h => Or.inl h
      have hpK' := proper_sub hle hpK
      have hHK' := hh_of_closure hpK.symm hS'c.ne (S := restr G S') (fun h => hadj h.1) hHK
      have hcl : (clo G S' p' q' hS'c.ne).Adj p' q' := clo_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hkC := hpK.range _ _ hcl
      have hf1 : Free (restr G S') colK p' (colK p' q') := fun y hy =>
        hpK.proper p' y q' (Or.inl hy) hcl (fun e => hadj (e ▸ hy.1))
      have hf2 : Free (restr G S') colK q' (colK p' q') := fun y hy => by
        rw [hpK.symm p' q']
        exact hpK.proper q' y p' (Or.inl hy) hcl.symm (fun e => hadj (e ▸ hy.1).symm)
      obtain ⟨c, hcC, hc1, hc2, -⟩ := exists_fourth k₁ k₂ k₂
      obtain ⟨σ, hσ, hσ1⟩ := col_trans hkC hcC
      obtain ⟨x, hxC, hx1, hx2, hxc⟩ := exists_fourth k₁ k₂ c
      have g1 := free_perm hσ hpK' hkC hf1
      have g2 := free_perm hσ hpK' hkC hf2
      rw [hσ1] at g1 g2
      exact step (hσ.proper hpK') (hσ.hh hpK' hHK') g1 g2 hcC hcC hxC hxc hxc hx1 hx2 hc1 hc2

end lad

end Queens
