import Mathlib
import IndBase
import IndGraph

/-!
# The subtype on the support

Restricting a graph on V to its support (the vertices with an edge) gives the graph `sub G` in which every vertex is cubic. Theorem 1 and the computer check up to 18 vertices
are about such graphs; here their conclusions are carried back to V (`hh_of_sub`).
-/

open Finset Classical

namespace Queens

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The induced graph on the support subtype. -/
def sub (G : SimpleGraph V) : SimpleGraph {x // x ∈ spt G} where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => SimpleGraph.irrefl G h⟩

variable {G : SimpleGraph V}

theorem card_sub : Fintype.card {x // x ∈ spt G} = (spt G).card := Fintype.card_coe _

theorem sub_cubic (hc : CubS G) : Cubic (sub G) := by
  intro a
  have h3 := deg3 hc a.2
  rw [← h3]
  unfold deg
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype, mem_filter,
    mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro hy; exact ⟨⟨y, spt_of_adj' hy⟩, hy, rfl⟩

theorem sub_conn (hcon : ConS G) (hne : (spt G).Nonempty) : (sub G).Connected := by
  obtain ⟨x0, hx0⟩ := hne
  haveI : Nonempty {x // x ∈ spt G} := ⟨⟨x0, hx0⟩⟩
  refine ⟨fun a b => ?_⟩
  set B : Finset V := univ.filter (fun z => ∃ h : z ∈ spt G, (sub G).Reachable a ⟨z, h⟩) with hB
  have hcl : Closed G B := by
    intro x y hx hy hxy
    apply hy
    simp only [hB, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hxs, hr⟩ := hx
    exact ⟨spt_of_adj' hxy, hr.trans (SimpleGraph.Adj.reachable (G := sub G) hxy)⟩
  have ha : a.1 ∈ B := by simp only [hB, mem_filter, mem_univ, true_and]; exact ⟨a.2, by rfl⟩
  have := cons_all hcon hcl ha a.2 b.2
  simp only [hB, mem_filter, mem_univ, true_and] at this
  obtain ⟨_, hr⟩ := this
  exact hr

theorem sub_three (hc : CubS G) (h3 : ∀ A, Side G A → 3 ≤ (cutS G A).card) :
    ThreeConn (sub G) := by
  intro u v a b
  set C : Finset V := univ.filter (fun z => ∃ h : z ∈ spt G, ∃ h' : (⟨z, h⟩ : {x // x ∈ spt G}) ≠ u ∧
    (⟨z, h⟩ : {x // x ∈ spt G}) ≠ v, ((sub G).induce {x | x ≠ u ∧ x ≠ v}).Reachable a ⟨⟨z, h⟩, h'⟩)
    with hC
  have memC : ∀ z, z ∈ C ↔ ∃ h : z ∈ spt G, ∃ h' : (⟨z, h⟩ : {x // x ∈ spt G}) ≠ u ∧
      (⟨z, h⟩ : {x // x ∈ spt G}) ≠ v,
      ((sub G).induce {x | x ≠ u ∧ x ≠ v}).Reachable a ⟨⟨z, h⟩, h'⟩ := by
    intro z; simp [hC]
  have hCs : C ⊆ spt G := fun z hz => ((memC z).mp hz).1
  have huC : u.1 ∉ C := fun h => by
    obtain ⟨_, h', _⟩ := (memC _).mp h; exact h'.1 rfl
  have hvC : v.1 ∉ C := fun h => by
    obtain ⟨_, h', _⟩ := (memC _).mp h; exact h'.2 rfl
  have hcl : ∀ x y, x ∈ C → G.Adj x y → y ∈ C ∨ y = u.1 ∨ y = v.1 := by
    intro x y hx hxy
    by_cases hyu : y = u.1
    · exact Or.inr (Or.inl hyu)
    by_cases hyv : y = v.1
    · exact Or.inr (Or.inr hyv)
    left
    obtain ⟨hxs, hx', hr⟩ := (memC x).mp hx
    have hys := spt_of_adj' hxy
    have hy' : (⟨y, hys⟩ : {x // x ∈ spt G}) ≠ u ∧ (⟨y, hys⟩ : {x // x ∈ spt G}) ≠ v :=
      ⟨fun h => hyu (congrArg Subtype.val h), fun h => hyv (congrArg Subtype.val h)⟩
    refine (memC y).mpr ⟨hys, hy', hr.trans ?_⟩
    exact SimpleGraph.Adj.reachable (G := (sub G).induce {x | x ≠ u ∧ x ≠ v}) (by
      show G.Adj x y; exact hxy)
  have ha : a.1.1 ∈ C := (memC _).mpr ⟨a.1.2, a.2, by rfl⟩
  rcases cut3_closed hc h3 u.1 v.1 C hCs huC hvC hcl with h | h
  · rw [h] at ha; simp at ha
  · have hb := h b.1.1 b.1.2 (fun e => b.2.1 (Subtype.ext e)) (fun e => b.2.2 (Subtype.ext e))
    obtain ⟨_, _, hr⟩ := (memC _).mp hb
    exact hr

theorem trifree_sub (h : TriFree (sub G)) : TriFree G := by
  intro a b c hab hbc hca
  exact h ⟨a, spt_of_adj hab⟩ ⟨b, spt_of_adj hbc⟩ ⟨c, spt_of_adj hca⟩ hab hbc hca

theorem trifree_of_sub (h : TriFree G) : TriFree (sub G) :=
  fun a b c hab hbc hca => h a.1 b.1 c.1 hab hbc hca

/-- A colouring on the support carried back to V. -/
noncomputable def colOf (G : SimpleGraph V) (c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ)
    (x y : V) : ℕ := if h : x ∈ spt G ∧ y ∈ spt G then c ⟨x, h.1⟩ ⟨y, h.2⟩ else 1

theorem colOf_apply (c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ) {x y : V} (hx : x ∈ spt G)
    (hy : y ∈ spt G) : colOf G c x y = c ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [colOf, hx, hy]

/-- A stress on V restricted to the support. -/
theorem stress_subT {c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ} {w : V → V → ℚ}
    {ℓ : V → ℚ × ℚ} (hw : IsStress G (colOf G c) w ℓ) :
    IsStress (sub G) c (fun a b => w a.1 b.1) (fun a => ℓ a.1) := by
  refine mk_stress (fun a b => hw.1 a.1 b.1) (fun a b h => hw.2.1 a.1 b.1 h) (fun a => ?_)
  rw [← bal_vec hw a.1]
  have e1 : ∑ b : {x // x ∈ spt G}, w a.1 b.1 • fv (c a b) =
      ∑ y ∈ spt G, w a.1 y • fv (colOf G c a.1 y) := by
    rw [← Finset.sum_coe_sort (spt G)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [colOf_apply c a.2 b.2]
  rw [e1]
  apply sum_subset (subset_univ _)
  intro y _ hy
  rw [hw.2.1 a.1 y (fun h => hy (spt_of_adj' h)), zero_smul]

theorem proper_of_sub {c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ} (hp : ProperCol (sub G) c) :
    ProperCol G (colOf G c) := by
  refine ⟨fun x y => ?_, fun x y h => ?_, fun x y z hy hz hyz => ?_⟩
  · by_cases hx : x ∈ spt G <;> by_cases hy : y ∈ spt G
    · rw [colOf_apply c hx hy, colOf_apply c hy hx, hp.symm]
    all_goals simp [colOf, *]
  · rw [colOf_apply c (spt_of_adj h) (spt_of_adj' h)]
    exact hp.range _ _ h
  · rw [colOf_apply c (spt_of_adj hy) (spt_of_adj' hy), colOf_apply c (spt_of_adj hz) (spt_of_adj' hz)]
    exact hp.proper _ _ _ hy hz (fun h => hyz (congrArg Subtype.val h))

/-- SF on the support ⇒ SF on V. -/
theorem sf_of_sub {c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ} (hS : SF (sub G) c) :
    SF G (colOf G c) := by
  intro u v k huv hk w hw
  obtain ⟨y, hy⟩ := adj_of_load hw (x := u) (by rw [load_eq, if_pos rfl]; exact fv_ne_zero hk)
  obtain ⟨y', hy'⟩ := adj_of_load hw (x := v) (by
    rw [load_eq, if_neg huv.symm, if_pos rfl]; exact neg_ne_zero.mpr (fv_ne_zero hk))
  have hu := spt_of_adj hy
  have hv := spt_of_adj hy'
  have h2 := stress_congr (stress_subT hw) (ℓ' := load ⟨u, hu⟩ ⟨v, hv⟩ k) (fun a => by
    simp only [load_eq, Subtype.ext_iff])
  obtain ⟨h1, h3⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩ k (fun h => huv (congrArg Subtype.val h)) hk _ h2
  exact ⟨h1, by rw [colOf_apply c hu hv]; exact h3⟩

/-- (H) on the support ⇒ (H) on V. -/
theorem hh_of_sub {c : {x // x ∈ spt G} → {x // x ∈ spt G} → ℕ} (hH : HH (sub G) c) :
    HH G (colOf G c) := by
  refine ⟨sf_of_sub hH.1, fun w hw x y => ?_⟩
  by_cases hxy : G.Adj x y
  · have := hH.2 _ (stress_congr (stress_subT hw) (fun a => rfl))
      ⟨x, spt_of_adj hxy⟩ ⟨y, spt_of_adj' hxy⟩
    exact this
  · exact hw.2.1 x y hxy

/-- Empty support: no edges, so (H) holds trivially. -/
theorem hh_empty (h : spt G = ∅) (col : V → V → ℕ) : HH G col := by
  have hno : ∀ x y, ¬ G.Adj x y := fun x y hxy => by
    have := spt_of_adj hxy; rw [h] at this; simp at this
  refine ⟨fun u v k huv hk w hw => ?_, fun w hw x y => hw.2.1 x y (hno x y)⟩
  obtain ⟨y, hy⟩ := adj_of_load hw (x := u) (by rw [load_eq, if_pos rfl]; exact fv_ne_zero hk)
  exact absurd hy (hno u y)

/-- A cubic graph has an even number of vertices. -/
theorem even_card_cubic {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hc : Cubic H) : Even (Fintype.card W) := by
  have := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ v, H.degree v = 3 := fun v => by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hc v
  simp only [h3, sum_const, card_univ, smul_eq_mul] at this
  rcases Nat.even_or_odd (Fintype.card W) with h | ⟨m, hm⟩
  · exact h
  · omega

/-- The computer check up to 18 vertices (Section 6), as a hypothesis: every connected cubic graph (except K₄, K₃,₃) has a proper colouring
    that is faithful and has no self-stress. -/
def BaseCase : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Cubic H → H.Connected → Fintype.card W ≤ 18 → Fintype.card W ≠ 4 →
    ¬ (Fintype.card W = 6 ∧ TriFree H) →
    ∃ col, ProperCol H col ∧ Faithful H col ∧ NoSelfStress H col

end Queens
