import Mathlib
import Core
import Dual

/-!
# The support of a stress: property T ⇒ faithful and free of self-stress (PROOF.md, Lemmas 2.2, 2.3, Theorem 2.4)
-/

open Finset

namespace Queens

/-- The finite core of Lemma 2.2: if three edges have distinct colours and the resultant is 0, their weights are proportional to the relation coefficients. -/
theorem aon_core (ca cb cc : ℕ) (ha : ca ∈ ({1,2,3,4} : Finset ℕ)) (hb : cb ∈ ({1,2,3,4} : Finset ℕ))
    (hc : cc ∈ ({1,2,3,4} : Finset ℕ)) (hab : ca ≠ cb) (hac : ca ≠ cc) (hbc : cb ≠ cc)
    (wa wb wc : ℚ)
    (h1 : wa * fx ca + wb * fx cb + wc * fx cc = 0) (h2 : wa * fy ca + wb * fy cb + wc * fy cc = 0) :
    ∃ l : ℚ, wa = l * r (10 - (ca + cb + cc)) ca ∧ wb = l * r (10 - (ca + cb + cc)) cb ∧
      wc = l * r (10 - (ca + cb + cc)) cc := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  refine ⟨wa / (r (10 - (ca + cb + cc)) ca : ℚ), ?_, ?_, ?_⟩ <;>
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
    simp [fx, fy] at h1 h2 <;> norm_num [r] <;> linarith

/-- Finite facts about the missing colour: it is the fourth colour, different from three given distinct ones. -/
theorem miss_facts (a b c : ℕ) (ha : a ∈ ({1,2,3,4} : Finset ℕ)) (hb : b ∈ ({1,2,3,4} : Finset ℕ))
    (hc : c ∈ ({1,2,3,4} : Finset ℕ)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    10 - (a + b + c) ∈ ({1,2,3,4} : Finset ℕ) ∧ a ≠ 10 - (a + b + c) ∧ b ≠ 10 - (a + b + c) ∧
      c ≠ 10 - (a + b + c) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ⊢
  omega

theorem r_ne_zero (m c : ℕ) (hm : m ∈ ({1,2,3,4} : Finset ℕ)) (hc : c ∈ ({1,2,3,4} : Finset ℕ))
    (h : c ≠ m) : (r m c : ℚ) ≠ 0 := by
  have := relation_nonzero m (by simp at hm; simp; omega) c (by simp at hc; simp; omega) h
  exact_mod_cast this

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (col : V → V → ℕ)

/-- A proper 4-edge-colouring (colours 1..4, symmetric, two edges at a vertex have different colours). -/
structure ProperCol : Prop where
  symm : ∀ x y, col x y = col y x
  range : ∀ x y, G.Adj x y → col x y ∈ ({1,2,3,4} : Finset ℕ)
  proper : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → col x y ≠ col x z

/-- Cubic. -/
def Cubic : Prop := ∀ x, (G.neighborFinset x).card = 3

/-- 3-connected: removing any two vertices leaves a connected graph. -/
def ThreeConn : Prop := ∀ u v : V, (G.induce {x | x ≠ u ∧ x ≠ v}).Preconnected

/-- The missing colour at x. -/
def mcol (x : V) : ℕ := 10 - ∑ y ∈ G.neighborFinset x, col x y

/-- The cycle ratio ρ(x→y). -/
def rho (x y : V) : ℚ := -(r (mcol G col x) (col x y) : ℚ) / (r (mcol G col y) (col x y) : ℚ)

/-- The cycle ratio of a closed walk z 0, z 1, …, z n = z 0. -/
def rhoWalk (n : ℕ) (z : ℕ → V) : ℚ := ∏ i ∈ range n, rho G col (z i) (z (i + 1))

/-- Property T: after removing any two vertices, the rest contains a closed walk whose cycle ratio is not 1. -/
def PropT : Prop := ∀ u v : V, ∃ (n : ℕ) (z : ℕ → V), (∀ i ≤ n, z i ≠ u ∧ z i ≠ v) ∧
  (∀ i < n, G.Adj (z i) (z (i + 1))) ∧ z n = z 0 ∧ rhoWalk G col n z ≠ 1

/-- Faithful: no bad alignment holds on the whole realization space. -/
def Faithful : Prop := ∀ u v k, u ≠ v → k ∈ ({1,2,3,4} : Finset ℕ) →
  (∀ P, Realizes G col P → fval k (P u) = fval k (P v)) → G.Adj u v ∧ col u v = k

/-- Free of redundancy: there is no nonzero self-stress. -/
def NoSelfStress : Prop := ∀ w, IsStress G col w 0 → ∀ x y, w x y = 0

variable {G col}

theorem nbr3 (hc : Cubic G) (x : V) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset x = {a, b, c} := by
  obtain ⟨a, b, c, h1, h2, h3, h⟩ := Finset.card_eq_three.mp (hc x)
  exact ⟨a, b, c, h1, h2, h3, h⟩

/-- A function that vanishes off the neighbours: the sum has only three terms. -/
theorem sum_nbr {x a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : G.neighborFinset x = {a, b, c}) (f : V → ℚ) (hf : ∀ y, ¬ G.Adj x y → f y = 0) :
    ∑ y, f y = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset x))]
  · rw [hN, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  · intro y _ hy; exact hf y (by simpa using hy)

theorem adj_of_mem {x a b c : V} (hN : G.neighborFinset x = {a, b, c}) :
    G.Adj x a ∧ G.Adj x b ∧ G.Adj x c := by
  have ha : a ∈ G.neighborFinset x := by rw [hN]; simp
  have hb : b ∈ G.neighborFinset x := by rw [hN]; simp
  have hc : c ∈ G.neighborFinset x := by rw [hN]; simp
  simp only [SimpleGraph.mem_neighborFinset] at ha hb hc
  exact ⟨ha, hb, hc⟩

theorem mem_of_adj {x a b c y : V} (hN : G.neighborFinset x = {a, b, c}) (h : G.Adj x y) :
    y = a ∨ y = b ∨ y = c := by
  have : y ∈ G.neighborFinset x := by simpa using h
  rw [hN] at this; simpa using this

/-- Local facts at a vertex: the three edge colours are distinct and the missing colour is the fourth one. -/
theorem local_facts (hp : ProperCol G col) {x a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hN : G.neighborFinset x = {a, b, c}) :
    col x a ∈ ({1,2,3,4} : Finset ℕ) ∧ col x b ∈ ({1,2,3,4} : Finset ℕ) ∧
    col x c ∈ ({1,2,3,4} : Finset ℕ) ∧ col x a ≠ col x b ∧ col x a ≠ col x c ∧
    col x b ≠ col x c ∧ mcol G col x = 10 - (col x a + col x b + col x c) := by
  obtain ⟨ha, hb, hc⟩ := adj_of_mem hN
  refine ⟨hp.range _ _ ha, hp.range _ _ hb, hp.range _ _ hc, hp.proper _ _ _ ha hb hab,
    hp.proper _ _ _ ha hc hac, hp.proper _ _ _ hb hc hbc, ?_⟩
  simp only [mcol, hN]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

/-- The relation coefficient at (missing colour, edge colour) is nonzero. -/
theorem r_mcol_ne (hc : Cubic G) (hp : ProperCol G col) {x y : V} (h : G.Adj x y) :
    (r (mcol G col x) (col x y) : ℚ) ≠ 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := nbr3 hc x
  obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := local_facts hp hab hac hbc hN
  obtain ⟨hm1, hm2, hm3, hm4⟩ := miss_facts _ _ _ h1 h2 h3 h4 h5 h6
  rw [hm]
  rcases mem_of_adj hN h with rfl | rfl | rfl
  · exact r_ne_zero _ _ hm1 h1 hm2
  · exact r_ne_zero _ _ hm1 h2 hm3
  · exact r_ne_zero _ _ hm1 h3 hm4

/-- Lemma 2.2: at an unloaded vertex the three edge weights are proportional to the relation coefficients. -/
theorem aon (hc : Cubic G) (hp : ProperCol G col) {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hw : IsStress G col w ℓ) {x : V} (hx : ℓ x = 0) :
    ∃ l : ℚ, ∀ y, G.Adj x y → w x y = l * r (mcol G col x) (col x y) := by
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := nbr3 hc x
  obtain ⟨h1, h2, h3, h4, h5, h6, hm⟩ := local_facts hp hab hac hbc hN
  have hbal := hw.2.2 x
  rw [hx] at hbal
  have e1 : ∑ y, w x y * (fx (col x y) : ℚ) = 0 := congrArg Prod.fst hbal
  have e2 : ∑ y, w x y * (fy (col x y) : ℚ) = 0 := congrArg Prod.snd hbal
  rw [sum_nbr hab hac hbc hN _ (fun y hy => by simp [hw.2.1 x y hy])] at e1 e2
  obtain ⟨l, la, lb, lc⟩ := aon_core _ _ _ h1 h2 h3 h4 h5 h6 _ _ _ e1 e2
  refine ⟨l, fun y hy => ?_⟩
  rw [hm]
  rcases mem_of_adj hN hy with rfl | rfl | rfl
  · exact la
  · exact lb
  · exact lc

/-- Passing the proportionality factor along an edge: λ_y = ρ(x→y)·λ_x. -/
theorem lam_step (hc : Cubic G) (hp : ProperCol G col) {w : V → V → ℚ} {ℓ : V → ℚ × ℚ}
    (hw : IsStress G col w ℓ) {x y : V} (hxy : G.Adj x y) {lx ly : ℚ}
    (hlx : ∀ z, G.Adj x z → w x z = lx * r (mcol G col x) (col x z))
    (hly : ∀ z, G.Adj y z → w y z = ly * r (mcol G col y) (col y z)) :
    ly = rho G col x y * lx := by
  have e1 := hlx y hxy
  have e2 := hly x hxy.symm
  have ha := hw.1 x y
  rw [hp.symm y x] at e2
  have hne := r_mcol_ne hc hp hxy.symm
  rw [hp.symm y x] at hne
  unfold rho
  field_simp
  rw [e1, e2] at ha
  linarith

/-- 3-connectivity: a nonempty set in G − {u, v} closed under adjacency contains all of G − {u, v}. -/
theorem reach_all (h3 : ThreeConn G) (u v : V) (S : V → Prop) (x0 : V) (hx0 : x0 ≠ u ∧ x0 ≠ v)
    (h0 : S x0) (hcl : ∀ x y, S x → x ≠ u → x ≠ v → G.Adj x y → y ≠ u → y ≠ v → S y) :
    ∀ x, x ≠ u → x ≠ v → S x := by
  intro x hxu hxv
  have hr := h3 u v ⟨x0, hx0⟩ ⟨x, ⟨hxu, hxv⟩⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  suffices ∀ b : {x | x ≠ u ∧ x ≠ v}, Relation.ReflTransGen (G.induce {x | x ≠ u ∧ x ≠ v}).Adj
      ⟨x0, hx0⟩ b → S b.1 from this _ hr
  intro b hb
  induction hb with
  | refl => exact h0
  | tail _ hbc ih =>
    rename_i b' c' _
    exact hcl _ _ ih b'.2.1 b'.2.2 hbc c'.2.1 c'.2.2

/-- The core of Lemma 2.3 and Theorem 2.4: a stress with loads only at u and v has zero weight on every edge at every other vertex. -/
theorem support_zero (hc : Cubic G) (hp : ProperCol G col) (h3 : ThreeConn G) (hT : PropT G col)
    (u v : V) {w : V → V → ℚ} {ℓ : V → ℚ × ℚ} (hw : IsStress G col w ℓ)
    (hℓ : ∀ x, x ≠ u → x ≠ v → ℓ x = 0) : ∀ x y, x ≠ u → x ≠ v → w x y = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, y0, hx0u, hx0v, hw0⟩ := hne
  have hl : ∀ x, ∃ l : ℚ, x ≠ u → x ≠ v →
      ∀ y, G.Adj x y → w x y = l * r (mcol G col x) (col x y) := by
    intro x
    by_cases h : x ≠ u ∧ x ≠ v
    · obtain ⟨l, hl⟩ := aon hc hp hw (hℓ x h.1 h.2); exact ⟨l, fun _ _ => hl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose lam hlam using hl
  -- a nonzero edge ⟺ a nonzero factor
  have key : ∀ x, x ≠ u → x ≠ v → (∃ y, w x y ≠ 0) → lam x ≠ 0 := by
    intro x hxu hxv ⟨y, hy⟩ h0
    apply hy
    by_cases hxy : G.Adj x y
    · rw [hlam x hxu hxv y hxy, h0, zero_mul]
    · exact hw.2.1 x y hxy
  have all := reach_all h3 u v (fun x => lam x ≠ 0) x0 ⟨hx0u, hx0v⟩ (key x0 hx0u hx0v ⟨y0, hw0⟩)
    (by
      intro x y hx hxu hxv hxy hyu hyv
      apply key y hyu hyv
      refine ⟨x, ?_⟩
      rw [hw.1 y x, neg_ne_zero, hlam x hxu hxv y hxy]
      exact mul_ne_zero hx (r_mcol_ne hc hp hxy))
  obtain ⟨n, z, hz, hadj, hclose, hrho⟩ := hT u v
  have step : ∀ m ≤ n, lam (z m) = (∏ i ∈ range m, rho G col (z i) (z (i + 1))) * lam (z 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, mul_comm _ (rho G col _ _), mul_assoc, ← ih (by omega)]
      have h1 := hz m (by omega)
      have h2 := hz (m + 1) hm
      exact lam_step hc hp hw (hadj m (by omega)) (hlam _ h1.1 h1.2) (hlam _ h2.1 h2.2)
  have hn := step n le_rfl
  rw [hclose] at hn
  have h0 := all (z 0) (hz 0 (Nat.zero_le _)).1 (hz 0 (Nat.zero_le _)).2
  apply hrho
  unfold rhoWalk
  have : (∏ i ∈ range n, rho G col (z i) (z (i + 1)) - 1) * lam (z 0) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h h0

theorem fxy_ne_zero (k : ℕ) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) :
    (fx k : ℚ) ≠ 0 ∨ (fy k : ℚ) ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [fx, fy]

/-- Theorem 2.4: cubic, 3-connected, and a colouring with property T ⇒ faithful and free of self-stress. -/
theorem faithful_of_T (hc : Cubic G) (hp : ProperCol G col) (h3 : ThreeConn G) (hT : PropT G col) :
    Faithful G col ∧ NoSelfStress G col := by
  constructor
  · intro u v k huv hk hforced
    obtain ⟨w, hw⟩ := stress_of_forced G col hp.symm u v huv k hforced
    have hz := support_zero hc hp h3 hT u v hw (fun x hxu hxv => by simp [load, hxu, hxv])
    have hbal := hw.2.2 u
    have hsum : ∀ g : ℕ → ℤ, ∑ y, w u y * (g (col u y) : ℚ) = w u v * (g (col u v) : ℚ) := by
      intro g
      rw [Finset.sum_eq_single v]
      · intro y _ hyv
        by_cases hyu : y = u
        · subst hyu; rw [hw.2.1 y y (SimpleGraph.irrefl G), zero_mul]
        · rw [hw.1 u y, hz y u hyu hyv, neg_zero, zero_mul]
      · simp
    have e1 : w u v * (fx (col u v) : ℚ) = fx k := by
      have := congrArg Prod.fst hbal; rw [hsum fx] at this; simpa [load] using this
    have e2 : w u v * (fy (col u v) : ℚ) = fy k := by
      have := congrArg Prod.snd hbal; rw [hsum fy] at this; simpa [load] using this
    by_cases hadj : G.Adj u v
    · refine ⟨hadj, ?_⟩
      by_contra hck
      have hcr := hp.range u v hadj
      have hpi := pairwise_independent (col u v) (by simpa using hcr) k (by simpa using hk) hck
      apply hpi
      have : ((fx (col u v) * fy k - fy (col u v) * fx k : ℤ) : ℚ) = 0 := by
        push_cast; rw [← e1, ← e2]; ring
      exact_mod_cast this
    · have hw0 : w u v = 0 := hw.2.1 u v hadj
      rw [hw0, zero_mul] at e1 e2
      rcases fxy_ne_zero k hk with h | h
      · exact absurd e1.symm h
      · exact absurd e2.symm h
  · intro w hw x y
    obtain ⟨a, b, c, hab, _, _, hN⟩ := nbr3 hc x
    obtain ⟨ha, hb, _⟩ := adj_of_mem hN
    exact support_zero hc hp h3 hT a b hw (fun _ _ _ => rfl) x y (G.ne_of_adj ha) (G.ne_of_adj hb)

end Queens
