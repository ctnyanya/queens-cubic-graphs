import Mathlib
import Core
import Dual
import Stress

/-!
# Tools for the gluing lemmas (PROOF.md, Section 7)

All graphs live on one vertex set V: sides, closures, subdivided graphs and contracted graphs are all
graphs on V, and unused vertices are isolated (isolated vertices do not affect the stress arguments). (H) in stress form:
* `SF`: every stress with load (u, v, k) shows that uv is an edge of colour k (faithful);
* `NSS`: there is no nonzero self-stress.
-/

open Finset Classical

namespace Queens

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The direction vector f_k. -/
def fv (k : ℕ) : ℚ × ℚ := ((fx k : ℚ), (fy k : ℚ))

/-- Faithful (stress form). -/
def SF (G : SimpleGraph V) (col : V → V → ℕ) : Prop :=
  ∀ u v k, u ≠ v → k ∈ ({1,2,3,4} : Finset ℕ) → ∀ w, IsStress G col w (load u v k) →
    G.Adj u v ∧ col u v = k

/-- No nonzero self-stress. -/
def NSS (G : SimpleGraph V) (col : V → V → ℕ) : Prop :=
  ∀ w, IsStress G col w 0 → ∀ x y, w x y = 0

/-- Property (H). -/
def HH (G : SimpleGraph V) (col : V → V → ℕ) : Prop := SF G col ∧ NSS G col

variable {G H : SimpleGraph V} {col : V → V → ℕ} {w w' : V → V → ℚ} {ℓ ℓ' : V → ℚ × ℚ}

theorem bal_vec (hw : IsStress G col w ℓ) (x : V) : ∑ y, w x y • fv (col x y) = ℓ x := by
  rw [← hw.2.2 x]; ext <;> simp [fv, Prod.fst_sum, Prod.snd_sum]

theorem mk_stress (h1 : ∀ x y, w x y = - w y x) (h2 : ∀ x y, ¬ G.Adj x y → w x y = 0)
    (h3 : ∀ x, ∑ y, w x y • fv (col x y) = ℓ x) : IsStress G col w ℓ := by
  refine ⟨h1, h2, fun x => ?_⟩
  rw [← h3 x]; ext <;> simp [fv, Prod.fst_sum, Prod.snd_sum]

theorem load_eq (u v : V) (k : ℕ) (x : V) :
    load u v k x = if x = u then fv k else if x = v then -fv k else 0 := by
  unfold load fv; split_ifs <;> rfl

/-! ## Linear independence of the four directions -/

theorem fv_ne_zero {k : ℕ} (hk : k ∈ ({1,2,3,4} : Finset ℕ)) : fv k ≠ 0 := by
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [fv, fx, fy, Prod.ext_iff]

theorem indep {k₁ k₂ : ℕ} (h1 : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (h2 : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    (hne : k₁ ≠ k₂) {a b : ℚ} (h : a • fv k₁ + b • fv k₂ = 0) : a = 0 ∧ b = 0 := by
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false] at hne <;>
    simp [fv, fx, fy, Prod.ext_iff] at h <;> constructor <;> linarith

theorem smul_fv_eq_zero {k : ℕ} (hk : k ∈ ({1,2,3,4} : Finset ℕ)) {a : ℚ} (h : a • fv k = 0) :
    a = 0 := by
  rcases smul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h (fv_ne_zero hk)

theorem parallel {k₁ k₂ : ℕ} (h1 : k₁ ∈ ({1,2,3,4} : Finset ℕ)) (h2 : k₂ ∈ ({1,2,3,4} : Finset ℕ))
    {a : ℚ} (h : a • fv k₁ = fv k₂) : k₁ = k₂ ∧ a = 1 := by
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [fv, fx, fy, Prod.ext_iff] at h <;> first | (constructor <;> linarith) | linarith

/-! ## Operations on stresses -/

theorem stress_add (h : IsStress G col w ℓ) (h' : IsStress G col w' ℓ') :
    IsStress G col (fun x y => w x y + w' x y) (fun x => ℓ x + ℓ' x) := by
  refine mk_stress (fun x y => by rw [h.1, h'.1]; ring) (fun x y hxy => by
    rw [h.2.1 x y hxy, h'.2.1 x y hxy, add_zero]) (fun x => ?_)
  rw [← bal_vec h, ← bal_vec h', ← sum_add_distrib]
  exact sum_congr rfl (fun y _ => add_smul _ _ _)

theorem stress_smul (t : ℚ) (h : IsStress G col w ℓ) :
    IsStress G col (fun x y => t * w x y) (fun x => t • ℓ x) := by
  refine mk_stress (fun x y => by rw [h.1]; ring) (fun x y hxy => by
    rw [h.2.1 x y hxy, mul_zero]) (fun x => ?_)
  rw [← bal_vec h, smul_sum]
  exact sum_congr rfl (fun y _ => mul_smul _ _ _)

theorem stress_sub (h : IsStress G col w ℓ) (h' : IsStress G col w' ℓ') :
    IsStress G col (fun x y => w x y - w' x y) (fun x => ℓ x - ℓ' x) := by
  have := stress_add h (stress_smul (-1) h')
  convert this using 2
  · ring
  · simp [sub_eq_add_neg]

/-- A stress moves to a larger graph. -/
theorem stress_mono (hle : ∀ x y, G.Adj x y → H.Adj x y) (h : IsStress G col w ℓ) :
    IsStress H col w ℓ :=
  ⟨h.1, fun x y hxy => h.2.1 x y (fun h' => hxy (hle x y h')), h.2.2⟩

/-- A stress that is nonzero only on edges of H is a stress of H. -/
theorem stress_supp (hs : ∀ x y, w x y ≠ 0 → H.Adj x y) (h : IsStress G col w ℓ) :
    IsStress H col w ℓ :=
  ⟨h.1, fun x y hxy => by by_contra hne; exact hxy (hs x y hne), h.2.2⟩

/-- If the colours agree wherever the stress is nonzero, it is a stress for the other colouring too. -/
theorem stress_col {col' : V → V → ℕ} (hs : ∀ x y, w x y ≠ 0 → col' x y = col x y)
    (h : IsStress G col w ℓ) : IsStress G col' w ℓ := by
  refine mk_stress h.1 h.2.1 (fun x => ?_)
  rw [← bal_vec h]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases hw : w x y = 0
  · simp [hw]
  · rw [hs x y hw]

/-! ## Edge stresses and uniqueness -/

/-- The stress on the single edge ab. -/
def es (a b : V) : V → V → ℚ := fun x y =>
  if x = a ∧ y = b then 1 else if x = b ∧ y = a then -1 else 0

theorem es_stress (hcs : ∀ x y, col x y = col y x) {a b : V} (hab : G.Adj a b) :
    IsStress G col (es a b) (load a b (col a b)) := by
  have hne : a ≠ b := G.ne_of_adj hab
  refine mk_stress (fun x y => ?_) (fun x y hxy => ?_) (fun x => ?_)
  · unfold es
    by_cases h1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hne, Ne.symm hne]
    · by_cases h2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hne, Ne.symm hne]
      · have h3 : ¬ (y = a ∧ x = b) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (y = b ∧ x = a) := fun h => h1 ⟨h.2, h.1⟩
        simp only [h1, h2, h3, h4, ↓reduceIte, neg_zero]
  · unfold es
    split_ifs with h1 h2
    · exact absurd (h1.1 ▸ h1.2 ▸ hab) hxy
    · exact absurd (h2.1 ▸ h2.2 ▸ hab.symm) hxy
    · rfl
  · rw [load_eq]
    by_cases hxa : x = a
    · subst hxa
      rw [sum_eq_single b]
      · simp [es, hne]
      · intro y _ hy; simp [es, hy, hne]
      · simp
    · by_cases hxb : x = b
      · subst hxb
        rw [sum_eq_single a]
        · simp [es, hne, Ne.symm hne, hcs x a]
        · intro y _ hy; simp [es, hy, hne, Ne.symm hne]
        · simp
      · simp [es, hxa, hxb]

theorem hh_unique (hH : HH G col) (hcs : ∀ x y, col x y = col y x) {u v : V} {k : ℕ}
    (huv : u ≠ v) (hk : k ∈ ({1,2,3,4} : Finset ℕ)) (hw : IsStress G col w (load u v k)) :
    G.Adj u v ∧ col u v = k ∧ ∀ x y, w x y = es u v x y := by
  obtain ⟨hadj, hc⟩ := hH.1 u v k huv hk w hw
  refine ⟨hadj, hc, fun x y => ?_⟩
  have he := es_stress hcs hadj (col := col)
  rw [hc] at he
  have := hH.2 _ (by convert stress_sub hw he using 1; funext z; simp) x y
  linarith

/-- The load is t times (u, v, k): t = 0 or uv is an edge of colour k. -/
theorem hh_scaled (hH : HH G col) {u v : V} {k : ℕ} (huv : u ≠ v)
    (hk : k ∈ ({1,2,3,4} : Finset ℕ)) {t : ℚ}
    (hw : IsStress G col w (fun x => t • load u v k x)) :
    t = 0 ∨ (G.Adj u v ∧ col u v = k) := by
  by_cases ht : t = 0
  · exact Or.inl ht
  · right
    apply hH.1 u v k huv hk _ (w := fun x y => t⁻¹ * w x y)
    convert stress_smul t⁻¹ hw using 1
    funext x; rw [smul_smul, inv_mul_cancel₀ ht, one_smul]

/-! ## Summing over a side, restricting to a side -/

/-- Summing over a vertex set A: the inner edges cancel, only the edges leaving A remain. -/
theorem side_sum (hcs : ∀ x y, col x y = col y x) (hw : IsStress G col w ℓ) (A : Finset V) :
    ∑ x ∈ A, ℓ x = ∑ x ∈ A, ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) := by
  have hsplit : ∀ x, ∑ y, w x y • fv (col x y) = ∑ y ∈ A, w x y • fv (col x y) +
      ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) := by
    intro x
    rw [← sum_filter_add_sum_filter_not univ (· ∈ A), filter_mem_eq_inter, univ_inter]
  have hin : ∑ x ∈ A, ∑ y ∈ A, w x y • fv (col x y) = 0 := by
    have h1 : ∑ x ∈ A, ∑ y ∈ A, w x y • fv (col x y) =
        -∑ x ∈ A, ∑ y ∈ A, w x y • fv (col x y) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun y _ => ?_)
      rw [hw.1 y x, hcs y x, neg_smul]
    have h2 : ∑ x ∈ A, ∑ y ∈ A, w x y • fv (col x y) + ∑ x ∈ A, ∑ y ∈ A, w x y • fv (col x y) = 0 := by
      nth_rewrite 2 [h1]; exact add_neg_cancel _
    rw [← two_smul ℚ] at h2
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  calc ∑ x ∈ A, ℓ x = ∑ x ∈ A, ∑ y, w x y • fv (col x y) :=
        sum_congr rfl (fun x _ => (bal_vec hw x).symm)
    _ = _ := by rw [sum_congr rfl (fun x _ => hsplit x), sum_add_distrib, hin, zero_add]

/-- Keep only the edges inside A. -/
def restr (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => SimpleGraph.irrefl G h.1⟩

/-- Restricting a stress to A: the load at a vertex of A minus the contribution of the edges leaving A. -/
theorem stress_restr (hw : IsStress G col w ℓ) (A : Finset V) :
    IsStress (restr G A) col (fun x y => if x ∈ A ∧ y ∈ A then w x y else 0)
      (fun x => if x ∈ A then ℓ x - ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) else 0) := by
  refine mk_stress (fun x y => ?_) (fun x y hxy => ?_) (fun x => ?_)
  · by_cases h : x ∈ A ∧ y ∈ A
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hw.1]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩), neg_zero]
  · by_cases h : x ∈ A ∧ y ∈ A
    · rw [if_pos h]; exact hw.2.1 x y (fun h' => hxy ⟨h', h⟩)
    · rw [if_neg h]
  · by_cases hx : x ∈ A
    · rw [if_pos hx]
      have e1 : ∑ y, (if x ∈ A ∧ y ∈ A then w x y else 0) • fv (col x y) =
          ∑ y ∈ A, w x y • fv (col x y) := by
        rw [← sum_filter_add_sum_filter_not univ (· ∈ A), filter_mem_eq_inter, univ_inter]
        have z : ∑ y ∈ univ.filter (· ∉ A),
            (if x ∈ A ∧ y ∈ A then w x y else 0) • fv (col x y) = 0 :=
          sum_eq_zero (fun y hy => by
            simp only [mem_filter] at hy; rw [if_neg (fun h => hy.2 h.2), zero_smul])
        rw [z, add_zero]
        exact sum_congr rfl (fun y hy => by rw [if_pos ⟨hx, hy⟩])
      have e2 : ℓ x = ∑ y ∈ A, w x y • fv (col x y) +
          ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) := by
        rw [← bal_vec hw x, ← sum_filter_add_sum_filter_not univ (· ∈ A), filter_mem_eq_inter,
          univ_inter]
      rw [e1, e2, add_sub_cancel_right]
    · rw [if_neg hx]
      exact sum_eq_zero (fun y _ => by simp [hx])

/-- With only one edge leaving, the outgoing sum is that edge. -/
theorem cross_one {A : Finset V} {x z : V} (hz : z ∉ A)
    (h : ∀ y, y ∉ A → w x y ≠ 0 → y = z) :
    ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) = w x z • fv (col x z) := by
  rw [sum_eq_single z]
  · intro y hy hyz
    simp only [mem_filter] at hy
    by_contra hne
    exact hyz (h y hy.2 (fun h0 => hne (by rw [h0, zero_smul])))
  · intro h'; simp [hz] at h'

theorem cross_zero {A : Finset V} {x : V} (h : ∀ y, y ∉ A → w x y = 0) :
    ∑ y ∈ univ.filter (· ∉ A), w x y • fv (col x y) = 0 :=
  sum_eq_zero (fun y hy => by simp only [mem_filter] at hy; rw [h y hy.2, zero_smul])

/-- Add an edge ab. -/
def addE (G : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨h.2, h.1⟩), Or.inr (Or.inl ⟨h.2, h.1⟩)]⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact SimpleGraph.irrefl G h
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩

/-- The three-point property (P3): in S there is no stress with loads "−f_κ at u, γ₁f_{k₁} at a₁, γ₂f_{k₂} at a₂"
(u ≠ a₁, a₂, γ₁f_{k₁} + γ₂f_{k₂} = f_κ). -/
def P3 (S : SimpleGraph V) (col : V → V → ℕ) (a₁ a₂ : V) (k₁ k₂ : ℕ) : Prop :=
  ∀ u, u ≠ a₁ → u ≠ a₂ → ∀ κ ∈ ({1,2,3,4} : Finset ℕ), ∀ γ₁ γ₂ : ℚ,
    γ₁ • fv k₁ + γ₂ • fv k₂ = fv κ → ∀ w, ¬ IsStress S col w (fun x =>
      if x = u then -fv κ else if x = a₁ then γ₁ • fv k₁ else if x = a₂ then γ₂ • fv k₂ else 0)

end Queens
