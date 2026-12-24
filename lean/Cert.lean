import Mathlib
import Core
import Dual
import Stress
import GlueBase
import GlueSide
import IndBase

/-!
# Certificates for the exceptional blocks

A small graph is written as a table: vertices 0..n−1, edges (with colours) and integer coordinates for each vertex. The finite checks on the table are done by `decide`:
the colouring is proper, the edges are aligned and no other pair of vertices is aligned (that is, a queens placement), the degrees are ≤ 3, and every vertex can be reached
from a vertex of degree ≤ 2. The table is then carried to any labelled copy inside V: the placement gives SF (`sf_of_place`),
and the degree conditions give no self-stress (`nss_of_low`).

Tables needed: K₄ with one edge subdivided (= the diamond plus a vertex joined to its two interfaces) and K₃,₃ with one edge subdivided, each in two types
(the colours of the two edges at the new vertex of the same class or mixed); and K₄, K₃,₃ themselves (SF only).
-/

open Finset

namespace Queens

/-- The table of a small graph. -/
structure Tab where
  n : ℕ
  E : List (ℕ × ℕ × ℕ)
  Q : List (ℤ × ℤ)

namespace Tab

def adj (t : Tab) (i j : ℕ) : Bool :=
  t.E.any (fun e => (e.1 == i && e.2.1 == j) || (e.1 == j && e.2.1 == i))

theorem adj_comm (t : Tab) (i j : ℕ) : t.adj i j = t.adj j i := by
  unfold adj; congr 1; funext e; rw [Bool.or_comm]

def col (t : Tab) (i j : ℕ) : ℕ :=
  ((t.E.find? (fun e => (e.1 == i && e.2.1 == j) || (e.1 == j && e.2.1 == i))).map
    (fun e => e.2.2)).getD 0

def pt (t : Tab) (i : ℕ) : ℤ × ℤ := t.Q.getD i (0, 0)

def fz (k : ℕ) (p : ℤ × ℤ) : ℤ := fx k * p.1 + fy k * p.2

def deg (t : Tab) (i : ℕ) : ℕ := ((Finset.range t.n).filter (fun j => t.adj i j = true)).card

def rg (t : Tab) : List ℕ := List.range t.n

/-- All finite checks on a table (as a boolean). -/
def okB (t : Tab) : Bool :=
  t.rg.all (fun i => t.rg.all (fun j => t.col i j == t.col j i)) &&
  t.rg.all (fun i => t.rg.all (fun j => !t.adj i j || (1 ≤ t.col i j && t.col i j ≤ 4))) &&
  t.rg.all (fun i => t.rg.all (fun j => t.rg.all (fun l =>
    !t.adj i j || !t.adj i l || j == l || t.col i j != t.col i l))) &&
  t.rg.all (fun i => t.rg.all (fun j =>
    !t.adj i j || fz (t.col i j) (t.pt i) == fz (t.col i j) (t.pt j))) &&
  t.rg.all (fun i => t.rg.all (fun j => i == j || [1,2,3,4].all (fun k =>
    fz k (t.pt i) != fz k (t.pt j) || (t.adj i j && t.col i j == k))))

/-- Checks for no self-stress: degrees ≤ 3; the root r has degree ≤ 2; the depth d decreases towards the root. -/
def lowB (t : Tab) (r : ℕ) (d : List ℕ) : Bool :=
  t.rg.all (fun i => t.deg i ≤ 3) && t.deg r ≤ 2 && r < t.n && d.getD r 1 == 0 &&
  t.rg.all (fun i => i == r || t.rg.any (fun j => t.adj i j && d.getD j 0 < d.getD i 0))

structure Ok (t : Tab) : Prop where
  symm : ∀ i < t.n, ∀ j < t.n, t.col i j = t.col j i
  range : ∀ i < t.n, ∀ j < t.n, t.adj i j = true → 1 ≤ t.col i j ∧ t.col i j ≤ 4
  proper : ∀ i < t.n, ∀ j < t.n, ∀ l < t.n, t.adj i j = true → t.adj i l = true → j ≠ l →
    t.col i j ≠ t.col i l
  real : ∀ i < t.n, ∀ j < t.n, t.adj i j = true → fz (t.col i j) (t.pt i) = fz (t.col i j) (t.pt j)
  sep : ∀ i < t.n, ∀ j < t.n, i ≠ j → ∀ k ∈ [1,2,3,4], fz k (t.pt i) = fz k (t.pt j) →
    t.adj i j = true ∧ t.col i j = k

theorem ok_of (t : Tab) (h : t.okB = true) : t.Ok := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, rg, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.decide_and] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun i hi j hj => h1 i hi j hj, fun i hi j hj ha => ?_, fun i hi j hj l hl ha hb hjl => ?_,
    fun i hi j hj ha => ?_, fun i hi j hj hij k hk he => ?_⟩
  · rcases h2 i hi j hj with h | h
    · simp [h] at ha
    · simpa using h
  · rcases h3 i hi j hj l hl with ((h | h) | h) | h
    · simp [h] at ha
    · simp [h] at hb
    · exact absurd h hjl
    · exact h
  · rcases h4 i hi j hj with h | h
    · simp [h] at ha
    · exact h
  · rcases h5 i hi j hj with h | h
    · exact absurd h hij
    · rcases h k hk with h' | h'
      · exact absurd he h'
      · simpa using h'

structure Low (t : Tab) (r : ℕ) (d : List ℕ) : Prop where
  deg3 : ∀ i < t.n, t.deg i ≤ 3
  deg2 : t.deg r ≤ 2
  rlt : r < t.n
  d0 : d.getD r 1 = 0
  step : ∀ i < t.n, i ≠ r → ∃ j < t.n, t.adj i j = true ∧ d.getD j 0 < d.getD i 0

theorem low_of (t : Tab) (r : ℕ) (d : List ℕ) (h : t.lowB r d = true) : t.Low r d := by
  simp only [lowB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, rg, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun i hi hir => ?_⟩
  rcases h5 i hi with h | ⟨j, hj, h⟩
  · exact absurd h hir
  · exact ⟨j, hj, by simpa using h⟩

end Tab

/-! ## The concrete tables -/

/-- K₄ with one edge subdivided: K₄ on 0..3 minus the edge 01, new vertex 4 joined to 0 and 1. Colours at the new vertex (3, 1), mixed. -/
def t5m : Tab := ⟨5, [(0,2,1),(0,3,2),(1,2,2),(1,3,3),(2,3,4),(0,4,3),(1,4,1)],
  [(0,0),(2,-1),(0,-1),(1,0),(2,-2)]⟩
/-- As above, colours at the new vertex (3, 4), same class. -/
def t5s : Tab := ⟨5, [(0,2,1),(0,3,2),(1,2,2),(1,3,3),(2,3,4),(0,4,3),(1,4,4)],
  [(0,0),(4,-2),(0,-2),(2,0),(3,-3)]⟩
/-- K₃,₃ with one edge subdivided: left 0,1,2, right 3,4,5, minus the edge 03, new vertex 6 joined to 0 and 3. Colours at the new vertex (4, 3), same class. -/
def t7s : Tab := ⟨7, [(0,4,1),(0,5,2),(1,3,1),(1,4,2),(1,5,3),(2,3,4),(2,4,3),(2,5,1),(0,6,4),(3,6,3)],
  [(0,0),(-3,4),(1,3),(-3,-1),(0,4),(1,0),(-2,-2)]⟩
/-- As above, colours at the new vertex (4, 2), mixed. -/
def t7m : Tab := ⟨7, [(0,4,1),(0,5,2),(1,3,1),(1,4,2),(1,5,3),(2,3,4),(2,4,3),(2,5,1),(0,6,4),(3,6,2)],
  [(0,0),(3,-1),(2,-3),(3,-2),(0,-1),(2,0),(-2,-2)]⟩
/-- K₄. -/
def t4 : Tab := ⟨4, [(0,1,1),(0,2,2),(0,3,3),(1,2,4),(1,3,2),(2,3,1)], [(0,0),(0,-1),(1,0),(1,-1)]⟩
/-- K₃,₃: left 0,1,2, right 3,4,5. -/
def t6 : Tab := ⟨6, [(0,3,1),(0,4,2),(0,5,3),(1,3,2),(1,4,1),(1,5,4),(2,3,3),(2,4,4),(2,5,2)],
  [(0,0),(1,-3),(-1,-2),(0,-3),(1,0),(2,-2)]⟩

theorem t5m_ok : t5m.Ok := Tab.ok_of _ (by decide)
theorem t5s_ok : t5s.Ok := Tab.ok_of _ (by decide)
theorem t7s_ok : t7s.Ok := Tab.ok_of _ (by decide)
theorem t7m_ok : t7m.Ok := Tab.ok_of _ (by decide)
theorem t4_ok : t4.Ok := Tab.ok_of _ (by decide)
theorem t6_ok : t6.Ok := Tab.ok_of _ (by decide)
theorem t5m_low : t5m.Low 4 [1,1,2,2,0] := Tab.low_of _ _ _ (by decide)
theorem t5s_low : t5s.Low 4 [1,1,2,2,0] := Tab.low_of _ _ _ (by decide)
theorem t7s_low : t7s.Low 6 [1,2,2,1,2,2,0] := Tab.low_of _ _ _ (by decide)
theorem t7m_low : t7m.Low 6 [1,2,2,1,2,2,0] := Tab.low_of _ _ _ (by decide)

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

section cert
variable (t : Tab) [NeZero t.n] (e : Fin t.n → V)

/-- The colouring of a table carried to V. -/
noncomputable def tcol (x y : V) : ℕ := t.col (Function.invFun e x).val (Function.invFun e y).val

variable {t e}

theorem tcol_apply (he : Function.Injective e) (i j : Fin t.n) :
    tcol t e (e i) (e j) = t.col i j := by
  simp [tcol, Function.leftInverse_invFun he i, Function.leftInverse_invFun he j]

variable {H : SimpleGraph V}

theorem tab_proper (he : Function.Injective e) (hok : t.Ok)
    (hH : ∀ x y, H.Adj x y ↔ ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true) :
    ProperCol H (tcol t e) := by
  refine ⟨fun x y => hok.symm _ (Fin.isLt _) _ (Fin.isLt _), fun x y h => ?_,
    fun x y z hy hz hyz => ?_⟩
  · obtain ⟨i, j, rfl, rfl, h'⟩ := (hH x y).mp h
    rw [tcol_apply he]
    have := hok.range i i.isLt j j.isLt h'
    simp only [mem_insert, mem_singleton]; omega
  · obtain ⟨i, j, rfl, rfl, h1⟩ := (hH x y).mp hy
    obtain ⟨i', l, hi, rfl, h2⟩ := (hH (e i) z).mp hz
    have := he hi; subst this
    rw [tcol_apply he, tcol_apply he]
    exact hok.proper i i.isLt j j.isLt l l.isLt h1 h2 (fun h => hyz (by rw [Fin.ext h]))

theorem tab_sf (he : Function.Injective e) (hok : t.Ok)
    (hH : ∀ x y, H.Adj x y ↔ ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true) :
    SF H (tcol t e) := by
  have hp := tab_proper he hok hH
  let P : V → ℚ × ℚ := fun x => (((t.pt (Function.invFun e x).val).1 : ℚ),
    ((t.pt (Function.invFun e x).val).2 : ℚ))
  have hPe : ∀ i : Fin t.n, ∀ k, fval k (P (e i)) = (Tab.fz k (t.pt i) : ℚ) := by
    intro i k
    simp [P, fval, Tab.fz, Function.leftInverse_invFun he i]
  refine sf_of_place hp.symm (P := P) (fun x y h => ?_) (fun u v huv hu hv k hk h => ?_)
  · obtain ⟨i, j, rfl, rfl, h'⟩ := (hH x y).mp h
    rw [tcol_apply he, hPe, hPe]
    exact_mod_cast hok.real i i.isLt j j.isLt h'
  · obtain ⟨y, hy⟩ := hu
    obtain ⟨i, _, rfl, -, -⟩ := (hH u y).mp hy
    obtain ⟨y', hy'⟩ := hv
    obtain ⟨j, _, rfl, -, -⟩ := (hH v y').mp hy'
    rw [hPe, hPe] at h
    have hij : (i : ℕ) ≠ j := fun h' => huv (by rw [Fin.ext h'])
    obtain ⟨h1, h2⟩ := hok.sep i i.isLt j j.isLt hij k (by simp at hk ⊢; omega)
      (by exact_mod_cast h)
    exact ⟨(hH _ _).mpr ⟨i, j, rfl, rfl, h1⟩, by rw [tcol_apply he]; exact h2⟩

/-- Labels beyond the size of the table are filled with e 0. -/
noncomputable def eN (e : Fin t.n → V) (j : ℕ) : V := if h : j < t.n then e ⟨j, h⟩ else e 0

theorem nbr_card (he : Function.Injective e)
    (hH : ∀ x y, H.Adj x y ↔ ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true)
    (i : Fin t.n) : (H.neighborFinset (e i)).card ≤ t.deg i := by
  calc (H.neighborFinset (e i)).card
      ≤ (((Finset.range t.n).filter (fun j => t.adj i j = true)).image (eN e)).card := by
        apply card_le_card
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        obtain ⟨i', j, h1, rfl, h2⟩ := (hH _ _).mp hy
        have := he h1; subst this
        simp only [mem_image, mem_filter, mem_range]
        exact ⟨j.val, ⟨j.isLt, h2⟩, by simp [eN, j.isLt]⟩
    _ ≤ t.deg i := card_image_le

theorem tab_hh (he : Function.Injective e) (hok : t.Ok) {r : ℕ} {d : List ℕ} (hlow : t.Low r d)
    (hH : ∀ x y, H.Adj x y ↔ ∃ i j : Fin t.n, x = e i ∧ y = e j ∧ t.adj i j = true) :
    HH H (tcol t e) := by
  have hp := tab_proper he hok hH
  have hout : ∀ x, (∀ i, x ≠ e i) → (H.neighborFinset x).card = 0 := by
    intro x hx
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨i, _, h1, -, -⟩ := (hH _ _).mp hy
    exact hx i h1
  set r' : Fin t.n := ⟨r, hlow.rlt⟩
  have hreach : ∀ m, ∀ i : Fin t.n, d.getD i 0 ≤ m → H.Reachable (e r') (e i) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      by_cases hir : (i : ℕ) = r
      · have : i = r' := Fin.ext hir
        rw [this]
      · obtain ⟨j, _, _, hlt⟩ := hlow.step i i.isLt hir
        omega
    | succ m ih =>
      intro i hi
      by_cases hir : (i : ℕ) = r
      · have : i = r' := Fin.ext hir
        rw [this]
      · obtain ⟨j, hj, hadj, hlt⟩ := hlow.step i i.isLt hir
        have h1 := ih ⟨j, hj⟩ (by simp only; omega)
        exact h1.trans ((hH _ _).mpr ⟨⟨j, hj⟩, i, rfl, rfl, by
          rw [Tab.adj_comm]; exact hadj⟩).reachable
  refine ⟨tab_sf he hok hH, nss_of_low hp (fun x => ?_) (fun x y hxy => ?_)⟩
  · by_cases hx : ∃ i, x = e i
    · obtain ⟨i, rfl⟩ := hx
      exact (nbr_card he hH i).trans (hlow.deg3 i i.isLt)
    · push Not at hx
      rw [hout x hx]; omega
  · obtain ⟨i, _, rfl, -, -⟩ := (hH _ _).mp hxy
    exact ⟨e r', (nbr_card he hH r').trans hlow.deg2, hreach _ i le_rfl⟩

end cert

end Queens
