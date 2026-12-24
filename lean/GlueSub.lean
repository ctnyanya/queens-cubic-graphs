import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueCut

/-!
# Gluing lemmas L1 (subdividing an edge) and L1′ (sides from closures)

L1: G₀ satisfies (H); insert a new vertex v into the edge xy (colour k), colour xv with k and vy with the missing colour m of y; the new graph satisfies (H).
L1′: hence the side obtained by deleting the two edges at v satisfies (H) and has the three-point property for the pair (col a₁ v, col v a₂).
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_split2 {f g : V → ℚ × ℚ} {p q : V} (hpq : p ≠ q)
    (h : ∀ b, b ≠ p → b ≠ q → f b = g b) :
    ∑ b, f b = ∑ b, g b + (f p - g p) + (f q - g q) := by
  have e : ∑ b, (f b - g b) = (f p - g p) + (f q - g q) := by
    rw [sum_eq_add_of_mem p q (mem_univ _) (mem_univ _) hpq
      (fun c _ hc => by rw [h c hc.1 hc.2, sub_self])]
  rw [sum_sub_distrib] at e
  rw [add_assoc, ← e]; abel

/-- A vertex with only two neighbours: the balance has only two terms. -/
theorem bal_two {G : SimpleGraph V} {col : V → V → ℕ} {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hw : IsStress G col w ℓ) {z a c : V} (hac : a ≠ c)
    (hN : ∀ b, G.Adj z b → b = a ∨ b = c) :
    w z a • fv (col z a) + w z c • fv (col z c) = ℓ z := by
  rw [← bal_vec hw z, sum_eq_add_of_mem a c (mem_univ _) (mem_univ _) hac (fun b _ hb => by
    rw [hw.2.1 z b (fun h => by rcases hN b h with h' | h'; exact hb.1 h'; exact hb.2 h'), zero_smul])]

/-- L1: subdividing an edge. -/
theorem glue_subdiv {G₀ G : SimpleGraph V} {col₀ col : V → V → ℕ} {x y v : V}
    (hp₀ : ProperCol G₀ col₀) (hcs : ∀ a b, col a b = col b a)
    (hxy : G₀.Adj x y) (hv : ∀ z, ¬ G₀.Adj v z)
    (hG : ∀ a b, G.Adj a b ↔ (G₀.Adj a b ∧ ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))) ∨
      (a = x ∧ b = v) ∨ (a = v ∧ b = x) ∨ (a = v ∧ b = y) ∨ (a = y ∧ b = v))
    (hcol : ∀ a b, G₀.Adj a b → ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x)) → col a b = col₀ a b)
    (hxv : col x v = col₀ x y) (hm : col v y ∈ ({1,2,3,4} : Finset ℕ))
    (hmy : ∀ z, G₀.Adj y z → col₀ y z ≠ col v y) (hH : HH G₀ col₀) : HH G col := by
  have hvx : v ≠ x := fun h => hv y (h ▸ hxy)
  have hvy : v ≠ y := fun h => hv x (h ▸ hxy.symm)
  have hxy' : x ≠ y := G₀.ne_of_adj hxy
  set k := col₀ x y with hkdef
  set m := col v y with hmdef
  have hkC : k ∈ ({1,2,3,4} : Finset ℕ) := hp₀.range x y hxy
  have hmk : m ≠ k := fun h => hmy x hxy.symm (by rw [hp₀.symm, ← hkdef, h])
  have hvN : ∀ b, G.Adj v b → b = x ∨ b = y := by
    intro b hb
    rcases (hG v b).mp hb with ⟨h, -⟩ | h | h | h | h
    · exact absurd h (hv b)
    · exact absurd h.1 hvx
    · exact Or.inl h.2
    · exact Or.inr h.2
    · exact absurd h.1 hvy
  have hadjv : ∀ a, a ≠ x → a ≠ y → ¬ G.Adj a v := fun a hax hay h => by
    rcases hvN a h.symm with h' | h'; exact hax h'; exact hay h'
  have hagree : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → G₀.Adj a b ∧ col a b = col₀ a b := by
    intro a b ha hb h
    rcases (hG a b).mp h with ⟨h1, h2⟩ | h' | h' | h' | h'
    · exact ⟨h1, hcol a b h1 h2⟩
    · exact absurd h'.2 hb
    · exact absurd h'.1 ha
    · exact absurd h'.1 ha
    · exact absurd h'.2 hb
  have hnxy : ¬ G.Adj x y := fun h => by
    rcases (hG x y).mp h with ⟨-, h2⟩ | h' | h' | h' | h'
    · exact h2 (Or.inl ⟨rfl, rfl⟩)
    · exact hvy h'.2.symm
    · exact hvx h'.1.symm
    · exact hvx h'.1.symm
    · exact hxy' h'.1
  have hGxv : G.Adj x v := (hG x v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hGvy : G.Adj v y := (hG v y).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  -- carry a stress of G back to G₀
  have back : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress G col w ℓ →
      IsStress G₀ col₀ (fun a b => if a = x ∧ b = y then w x v else if a = y ∧ b = x then w v x
        else if a = v ∨ b = v then 0 else w a b)
        (fun z => if z = v then 0 else if z = y then ℓ y + ℓ v else ℓ z) ∧
      w v x • fv k + w v y • fv m = ℓ v := by
    intro w ℓ hw
    have hbv : w v x • fv k + w v y • fv m = ℓ v := by
      have := bal_two hw hxy' hvN
      rwa [hcs v x, hxv] at this
    refine ⟨mk_stress (fun a b => ?_) (fun a b hab => ?_) (fun z => ?_), hbv⟩
    · by_cases h1 : a = x ∧ b = y
      · rw [h1.1, h1.2]; simp [hxy', hxy'.symm, hw.1 x v]
      · by_cases h2 : a = y ∧ b = x
        · rw [h2.1, h2.2]; simp [hxy', hxy'.symm, hw.1 x v]
        · have h1' : ¬ (b = y ∧ a = x) := fun h => h1 ⟨h.2, h.1⟩
          have h2' : ¬ (b = x ∧ a = y) := fun h => h2 ⟨h.2, h.1⟩
          simp only [h1, h2, h1', h2', ↓reduceIte]
          by_cases h3 : a = v ∨ b = v
          · have h3' : b = v ∨ a = v := h3.symm
            rw [if_pos h3, if_pos h3', neg_zero]
          · have h3' : ¬ (b = v ∨ a = v) := fun h => h3 h.symm
            simp only [h3, h3', ↓reduceIte]; exact hw.1 a b
    · by_cases h1 : a = x ∧ b = y
      · obtain ⟨rfl, rfl⟩ := h1; exact absurd hxy hab
      · by_cases h2 : a = y ∧ b = x
        · obtain ⟨rfl, rfl⟩ := h2; exact absurd hxy.symm hab
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with h3
          · rfl
          · push Not at h3
            exact hw.2.1 a b (fun h => hab (hagree a b h3.1 h3.2 h).1)
    · set w₀ := fun a b => if a = x ∧ b = y then w x v else if a = y ∧ b = x then w v x
        else if a = v ∨ b = v then 0 else w a b with hw₀
      -- a general vertex: both sides agree term by term
      have same : ∀ b, b ≠ v → ¬ ((z = x ∧ b = y) ∨ (z = y ∧ b = x)) → z ≠ v →
          w₀ z b • fv (col₀ z b) = w z b • fv (col z b) := by
        intro b hb hzb hz
        have e : w₀ z b = w z b := by
          simp only [hw₀]
          rw [if_neg (fun h => hzb (Or.inl h)), if_neg (fun h => hzb (Or.inr h)),
            if_neg (by push Not; exact ⟨hz, hb⟩)]
        rw [e]
        by_cases hwz : w z b = 0
        · simp [hwz]
        · rw [(hagree z b hz hb (by by_contra h; exact hwz (hw.2.1 z b h))).2]
      by_cases hzv : z = v
      · rw [if_pos hzv]
        exact sum_eq_zero (fun b _ => by simp [hw₀, hzv, hvx, hvy])
      · rw [if_neg hzv]
        by_cases hzx : z = x
        · subst hzx
          rw [if_neg hxy', ← bal_vec hw z, sum_split2 (p := y) (q := v) hvy.symm (fun b hby hbv =>
            same b hbv (by rintro (⟨-, h⟩ | ⟨h, -⟩); exact hby h; exact hxy' h) hzv)]
          simp only [hw₀, and_self, ↓reduceIte, hxy', hvx.symm, hvx, hvy, hvy.symm, if_true,
            true_or, or_true, false_and, and_false]
          rw [hw.2.1 z y hnxy, hxv, ← hkdef]
          simp
        · by_cases hzy : z = y
          · subst hzy
            rw [if_pos rfl, ← bal_vec hw z, ← hbv, sum_split2 (p := x) (q := v) hvx.symm
              (fun b hbx hbv => same b hbv (by rintro (⟨h, -⟩ | ⟨-, h⟩); exact hzx h; exact hbx h) hzv)]
            simp only [hw₀, ↓reduceIte, hxy'.symm, hvy.symm, hvx, hvy, hvx.symm, if_true, true_or,
              or_true, false_and, and_false, and_self]
            rw [hw.2.1 z x (fun h => hnxy h.symm), hp₀.symm z x, ← hkdef, hcs z v, ← hmdef,
              hw.1 z v]
            simp only [zero_smul, sub_zero, neg_smul, sub_neg_eq_add, zero_sub]
            abel
          · rw [if_neg hzy, ← bal_vec hw z]
            refine sum_congr rfl (fun b _ => ?_)
            by_cases hbv : b = v
            · subst hbv
              rw [hw.2.1 z b (hadjv z hzx hzy)]
              simp [hw₀, hzx, hzy, hvx, hvy]
            · exact same b hbv (by rintro (⟨h, -⟩ | ⟨h, -⟩); exact hzx h; exact hzy h) hzv
  refine ⟨?_, ?_⟩
  · -- faithful
    apply sf_of_oriented hcs (P := fun _ u' => u' ≠ v) _ (fun u u' huu' => by
      by_cases h : u' = v
      · exact Or.inr (h ▸ huu')
      · exact Or.inl h)
    intro u u' κ huu' hκ w hw hu'v
    obtain ⟨hb0, hbv⟩ := back w _ hw
    have hlv : ∀ z, load u u' κ z = if z = u then fv κ else if z = u' then -fv κ else 0 :=
      load_eq u u' κ
    by_cases huv : u = v
    · -- u = v
      rw [load_eq, if_pos huv.symm] at hbv
      by_cases hu'y : u' = y
      · -- the loads cancel at y
        have h0 := hH.2 _ (stress_congr hb0 (fun z => by
          by_cases hz : z = v
          · rw [if_pos hz]; rfl
          · rw [if_neg hz]
            by_cases hzy : z = y
            · rw [if_pos hzy, hlv, hlv, hzy, if_neg (fun h => hvy (huv ▸ h).symm), if_pos hu'y.symm,
                if_pos huv.symm]
              simp
            · rw [if_neg hzy, hlv, if_neg (fun h => hz (h.trans huv)),
                if_neg (fun h => hzy (h.trans hu'y))]; rfl))
        have hwx : w x v = 0 := by have := h0 x y; simpa using this
        rw [hw.1 v x, hwx, neg_zero, zero_smul, zero_add] at hbv
        obtain ⟨h1, -⟩ := parallel hm hκ hbv
        rw [huv, hu'y]; exact ⟨hGvy, h1⟩
      · -- a (y, u', κ) stress in G₀
        obtain ⟨hadj, hc, hes⟩ := hh_unique hH hp₀.symm (Ne.symm hu'y) hκ (w := fun a b =>
            if a = x ∧ b = y then w x v else if a = y ∧ b = x then w v x
            else if a = v ∨ b = v then 0 else w a b)
          (stress_congr hb0 (fun z => by
            by_cases hz : z = v
            · rw [if_pos hz, load_eq, hz, if_neg hvy, if_neg hu'v.symm]
            · rw [if_neg hz]
              by_cases hzy : z = y
              · rw [if_pos hzy, hlv, hlv, hzy, if_neg (fun h => hvy (huv ▸ h).symm),
                  if_neg (Ne.symm hu'y), if_pos huv.symm, load_eq, if_pos rfl]
                simp
              · rw [if_neg hzy, hlv, if_neg (fun h => hz (h.trans huv)), load_eq, if_neg hzy]))
        by_cases hu'x : u' = x
        · -- the pair is the edge vx
          rw [huv, hu'x]
          refine ⟨(hG v x).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
          rw [hcs, hxv, ← hc, hu'x, hp₀.symm]
        · exfalso
          have hwx : w x v = 0 := by
            have := hes x y
            simp only [↓reduceIte, and_self] at this
            rw [this]; simp [es, hxy', hu'x, Ne.symm hu'x]
          rw [hw.1 v x, hwx, neg_zero, zero_smul, zero_add] at hbv
          obtain ⟨h1, -⟩ := parallel hm hκ hbv
          exact hmy u' hadj (hc.trans h1.symm)
    · -- neither u nor u' is v
      rw [load_eq, if_neg (Ne.symm huv), if_neg (Ne.symm hu'v)] at hbv
      obtain ⟨hvx0, hvy0⟩ := indep hkC hm hmk.symm hbv
      obtain ⟨hadj, hc, hes⟩ := hh_unique hH hp₀.symm huu' hκ
        (stress_congr hb0 (fun z => by
          by_cases hz : z = v
          · rw [if_pos hz, hlv, hz, if_neg (Ne.symm huv), if_neg (Ne.symm hu'v)]
          · rw [if_neg hz]
            by_cases hzy : z = y
            · rw [if_pos hzy, hzy, hlv v, if_neg (Ne.symm huv), if_neg (Ne.symm hu'v), add_zero]
            · rw [if_neg hzy]))
      by_cases hxy2 : (u = x ∧ u' = y) ∨ (u = y ∧ u' = x)
      · exfalso
        rcases hxy2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hes
          have := hes x y
          simp [es, hxy', hw.1 x v, hvx0] at this
        · rw [h1, h2] at hes
          have := hes y x
          simp [es, hxy', hxy'.symm, hvx0] at this
      · refine ⟨(hG u u').mpr (Or.inl ⟨hadj, hxy2⟩), ?_⟩
        rw [hcol u u' hadj hxy2, hc]
  · -- no self-stress
    intro w hw
    obtain ⟨hb0, hbv⟩ := back w _ hw
    simp only [Pi.zero_apply] at hbv
    obtain ⟨hvx0, hvy0⟩ := indep hkC hm hmk.symm hbv
    have h0 := hH.2 _ (stress_congr hb0 (fun z => by simp))
    intro a b
    by_cases ha : a = v
    · subst ha
      by_cases hbx : b = x
      · rw [hbx, hvx0]
      · by_cases hby : b = y
        · rw [hby, hvy0]
        · exact hw.2.1 a b (fun h => by rcases hvN b h with h' | h'; exact hbx h'; exact hby h')
    · by_cases hb : b = v
      · subst hb
        rw [hw.1]
        by_cases hax : a = x
        · rw [hax, hvx0, neg_zero]
        · by_cases hay : a = y
          · rw [hay, hvy0, neg_zero]
          · rw [hw.2.1 b a (fun h => by rcases hvN a h with h' | h'; exact hax h'; exact hay h'),
              neg_zero]
      · by_cases hxy2 : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
        · rcases hxy2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw.2.1 a b hnxy
          · exact hw.2.1 a b (fun h => hnxy h.symm)
        · have := h0 a b
          simp only [ha, hb, or_self, ↓reduceIte] at this
          rwa [if_neg (fun h => hxy2 (Or.inl h)), if_neg (fun h => hxy2 (Or.inr h))] at this

/-- L1′: if the subdivided closure G satisfies (H), the side S obtained by deleting the two edges at v satisfies (H)
    and has the three-point property for the pair (col a₁ v, col v a₂). -/
theorem glue_side {G S : SimpleGraph V} {col : V → V → ℕ} {v a₁ a₂ : V}
    (hcs : ∀ a b, col a b = col b a) (h12 : a₁ ≠ a₂) (hv1 : G.Adj v a₁) (hv2 : G.Adj v a₂)
    (hvN : ∀ z, G.Adj v z → z = a₁ ∨ z = a₂) (hS : ∀ a b, S.Adj a b ↔ G.Adj a b ∧ a ≠ v ∧ b ≠ v)
    (hH : HH G col) : HH S col ∧ P3 S col a₁ a₂ (col a₁ v) (col v a₂) := by
  have hle : ∀ a b, S.Adj a b → G.Adj a b := fun a b h => ((hS a b).mp h).1
  have hv0 : ∀ (w : V → V → ℚ) (ℓ : V → ℚ × ℚ), IsStress S col w ℓ → ℓ v = 0 := by
    intro w ℓ hw
    rw [← bal_vec hw v]
    exact sum_eq_zero (fun b _ => by
      rw [hw.2.1 v b (fun h => ((hS v b).mp h).2.1 rfl), zero_smul])
  have hva1 : v ≠ a₁ := G.ne_of_adj hv1
  have hva2 : v ≠ a₂ := G.ne_of_adj hv2
  refine ⟨⟨?_, fun w hw => hH.2 w (stress_mono hle hw)⟩, ?_⟩
  · intro u u' κ huu' hκ w hw
    obtain ⟨h1, h2⟩ := hH.1 u u' κ huu' hκ w (stress_mono hle hw)
    have hl := hv0 w _ hw
    have hκ0 := fv_ne_zero hκ
    have huv : u ≠ v := by
      intro h; rw [load_eq, if_pos h.symm] at hl; exact hκ0 hl
    have hu'v : u' ≠ v := by
      intro h; rw [load_eq, if_neg (h ▸ huu').symm, if_pos h.symm] at hl
      exact hκ0 (neg_eq_zero.mp hl)
    exact ⟨(hS u u').mpr ⟨h1, huv, hu'v⟩, h2⟩
  · intro u hu1 hu2 κ hκ γ₁ γ₂ hγ w hw
    have hl := hv0 w _ hw
    have huv : u ≠ v := by
      intro h; rw [if_pos h.symm] at hl; exact fv_ne_zero hκ (neg_eq_zero.mp hl)
    have e1 := stress_smul γ₁ (es_stress hcs hv1)
    have e2 := stress_smul γ₂ (es_stress hcs hv2)
    have hsum := stress_add (stress_add (stress_mono hle hw) e1) e2
    obtain ⟨hadj, -⟩ := hH.1 v u κ huv.symm hκ _ (stress_congr hsum (fun z => by
      simp only [load_eq]
      by_cases hzv : z = v
      · rw [hzv]; simp [huv.symm, hva1, hva2, ← hγ, hcs v a₁]
      · by_cases hz1 : z = a₁
        · rw [hz1]; simp [hu1.symm, hva1.symm, h12, hcs v a₁]
        · by_cases hz2 : z = a₂
          · rw [hz2]; simp [hu2.symm, hva2.symm, h12.symm]
          · by_cases hzu : z = u
            · rw [hzu]; simp [hu1, hu2, huv]
            · simp [hzv, hz1, hz2, hzu]))
    rcases hvN u hadj with h | h
    · exact hu1 h
    · exact hu2 h

end Queens
