import Core
/-!
# The counting part of Lemma A, for cycles of any length

Write a cycle as the list of third colours os = [o₀, …, o_{L-1}] and the list of edge colours cs (edge i joins positions i and i+1, indices mod L).
If every edge is valid and every transition edge has the rule colour, then the sum of the 2-adic contributions equals the number of axis→diagonal transitions;
when both classes occur among the third colours this number is ≥ 1, so the product around the cycle is not 1.
-/

/-- Consecutive pairs along a path. -/
def pairs : List Nat → List (Nat × Nat)
  | a :: b :: t => (a, b) :: pairs (b :: t)
  | _ => []

/-- Consecutive pairs around a cycle: append the first element at the end. -/
def cpairs (os : List Nat) : List (Nat × Nat) :=
  match os with
  | [] => []
  | a :: t => pairs (a :: t ++ [a])

def ab (p : Nat × Nat) : Bool := isA p.1 && !isA p.2

/-- A good edge: valid, and coloured by the rule if it is a transition. -/
def goodEdge (p : Nat × Nat) (c : Nat) : Bool :=
  validEdge p.1 p.2 c && (isA p.1 == isA p.2 || c == ruleColor p.1 p.2)

def total : List (Nat × Nat) → List Nat → Int
  | p :: ps, c :: cs => contrib p.1 p.2 c + total ps cs
  | _, _ => 0

def countAB : List (Nat × Nat) → Int
  | p :: ps => (if ab p then 1 else 0) + countAB ps
  | [] => 0

def allGood : List (Nat × Nat) → List Nat → Bool
  | p :: ps, c :: cs => goodEdge p c && allGood ps cs
  | [], [] => true
  | _, _ => false

def inRange (p : Nat × Nat) : Bool := p.1 ∈ [1,2,3,4] && p.2 ∈ [1,2,3,4]

/-- One edge: the contribution of a good edge is 1 if it is an axis→diagonal transition and 0 otherwise (checked case by case). -/
theorem edge_table : ∀ o ∈ [1,2,3,4], ∀ o' ∈ [1,2,3,4], ∀ c ∈ [1,2,3,4],
    goodEdge (o, o') c = true → contrib o o' c = (if ab (o, o') then 1 else 0) := by decide

theorem edge_eq (o o' c : Nat) (ho : o ∈ [1,2,3,4]) (ho' : o' ∈ [1,2,3,4])
    (hg : goodEdge (o, o') c = true) :
    contrib o o' c = (if ab (o, o') then 1 else 0) := by
  have hc : c ∈ [1,2,3,4] := by
    simp [goodEdge, validEdge] at hg; simp [hg.1.1.1]
  exact edge_table o ho o' ho' c hc hg

theorem total_eq : ∀ (ps : List (Nat × Nat)) (cs : List Nat),
    (ps.all inRange = true) → allGood ps cs = true → total ps cs = countAB ps
  | [], [], _, _ => rfl
  | p :: ps, c :: cs, hr, hg => by
    simp [allGood] at hg
    simp [List.all] at hr
    have h1 : p.1 ∈ [1,2,3,4] := by
      have := hr.1; simp [inRange] at this; simp [this.1]
    have h2 : p.2 ∈ [1,2,3,4] := by
      have := hr.1; simp [inRange] at this; simp [this.2]
    have he := edge_eq p.1 p.2 c h1 h2 (by simpa using hg.1)
    have ih := total_eq ps cs (by simpa [List.all] using hr.2) hg.2
    simp [total, countAB, he, ih]
  | [], _ :: _, _, hg => by simp [allGood] at hg
  | _ :: _, [], _, hg => by simp [allGood] at hg

/-- A path that starts with an axis colour and contains a diagonal colour has a consecutive (axis, diagonal) pair. -/
theorem exists_ab_path : ∀ (l : List Nat), (∀ x ∈ l.head?, isA x = true) →
    (∃ y ∈ l, isA y = false) → countAB (pairs l) ≥ 1
  | [], _, ⟨y, hy, _⟩ => by simp at hy
  | [a], hh, ⟨y, hy, hy2⟩ => by
    simp at hy; subst hy; simp at hh; simp [hh] at hy2
  | a :: b :: t, hh, ⟨y, hy, hy2⟩ => by
    simp at hh
    by_cases hb : isA b = true
    · have ih := exists_ab_path (b :: t) (by simp [hb]) (by
        refine ⟨y, ?_, hy2⟩
        simp at hy
        rcases hy with h | h
        · subst h; simp [hh] at hy2
        · simpa using h)
      have h0 : (if ab (a, b) then (1:Int) else 0) ≥ 0 := by split <;> decide
      simp [pairs, countAB] at ih ⊢; omega
    · have : ab (a, b) = true := by simp [ab, hh]; simpa using hb
      have hrest : countAB (pairs (b :: t)) ≥ 0 := by
        clear this hb hy hy2 hh
        induction t generalizing b with
        | nil => simp [pairs, countAB]
        | cons x t ih =>
          have := ih x
          simp [pairs, countAB] at this ⊢
          split <;> omega
      simp [pairs, countAB, this]; omega

/-- If both classes occur, a cycle has at least one axis→diagonal transition.
    We number the cycle from a vertex with an axis colour (any cycle with both classes can be numbered this way). -/
theorem exists_ab_cycle (a : Nat) (t : List Nat) (ha : isA a = true)
    (hb : ∃ y ∈ a :: t, isA y = false) : countAB (cpairs (a :: t)) ≥ 1 := by
  simp only [cpairs]
  apply exists_ab_path
  · simp [ha]
  · obtain ⟨y, hy, hy2⟩ := hb
    exact ⟨y, by simp at hy ⊢; rcases hy with h | h <;> simp [h], hy2⟩

/-- Lemma A (counting part): if the cycle is numbered from an axis vertex, both classes occur and every edge is good,
    then the total 2-adic contribution is ≥ 1, so the product around the cycle is not 1. -/
theorem lemmaA_count (a : Nat) (t : List Nat) (cs : List Nat) (ha : isA a = true)
    (hb : ∃ y ∈ a :: t, isA y = false)
    (hr : (cpairs (a :: t)).all inRange = true) (hg : allGood (cpairs (a :: t)) cs = true) :
    total (cpairs (a :: t)) cs ≥ 1 := by
  rw [total_eq _ _ hr hg]; exact exists_ab_cycle a t ha hb
