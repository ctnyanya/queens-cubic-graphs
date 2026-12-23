/-!
# Queens and cubic graphs: the finite core facts (plain Lean 4, no Mathlib)

Colour 1 = vertical (same x), 2 = horizontal (same y), 3 = diagonal with equal x+y, 4 = diagonal with equal x−y.
The linear form of direction k is f_k(x,y) = fx k * x + fy k * y; two queens are aligned in direction k iff their values of f_k agree.
-/

def fx : Nat → Int | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0
def fy : Nat → Int | 1 => 0 | 2 => 1 | 3 => 1 | 4 => -1 | _ => 0

/-- The four direction forms are pairwise linearly independent (nonzero determinant). -/
theorem pairwise_independent :
    ∀ a ∈ [1,2,3,4], ∀ b ∈ [1,2,3,4], a ≠ b → fx a * fy b - fy a * fx b ≠ 0 := by decide

/-- At a vertex whose missing colour is m: the coefficients of the linear relation among the forms of its three edge colours (≠ m). -/
def r : Nat → Nat → Int
  | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => 1
  | 3, 1 => -1 | 3, 2 => 1  | 3, 4 => 1
  | 2, 1 => -2 | 2, 3 => 1  | 2, 4 => 1
  | 1, 2 => -2 | 1, 3 => 1  | 1, 4 => -1
  | _, _ => 0

/-- The relation holds: Σ_{c≠m} r m c · f_c = 0 (checked in both coordinates). -/
theorem relation_holds : ∀ m ∈ [1,2,3,4],
    ([1,2,3,4].filter (· ≠ m)).foldl (fun s c => s + r m c * fx c) 0 = 0 ∧
    ([1,2,3,4].filter (· ≠ m)).foldl (fun s c => s + r m c * fy c) 0 = 0 := by decide

/-- All relation coefficients are nonzero (so at a balanced vertex the three edge weights are either all zero or all nonzero). -/
theorem relation_nonzero : ∀ m ∈ [1,2,3,4], ∀ c ∈ [1,2,3,4], c ≠ m → r m c ≠ 0 := by decide

/-- The table h, scaled by 2: H o c = 2·h_o(c). -/
def H : Nat → Nat → Int
  | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => -2
  | 2, 1 => 2 | 2, 3 => 2 | 2, 4 => 2
  | 3, 1 => 2 | 3, 2 => -2 | 3, 4 => 1
  | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1
  | _, _ => 0

def miss (a b c : Nat) : Nat := 10 - a - b - c

/-- Vertex factor formula: if the third edge has colour o, the incoming edge colour i and the outgoing edge colour u,
    then −r_m(u)/r_m(i) = H_o(u)/H_o(i), where m is the missing colour (checked after cross-multiplying). -/
theorem vertex_factor : ∀ o ∈ [1,2,3,4], ∀ i ∈ [1,2,3,4], ∀ u ∈ [1,2,3,4],
    o ≠ i → o ≠ u → i ≠ u →
    -(r (miss o i u) u) * H o i = H o u * r (miss o i u) i := by decide

/-- The 2-adic exponent of H: 0 exactly at (3,4) and (4,3) (where h = 1/2), and 1 at the other valid entries. -/
def v2H (o c : Nat) : Int := if (o = 3 ∧ c = 4) ∨ (o = 4 ∧ c = 3) then 0 else 1

theorem v2H_correct : ∀ o ∈ [1,2,3,4], ∀ c ∈ [1,2,3,4], o ≠ c →
    (v2H o c = 0 ∧ (H o c = 1 ∨ H o c = -1)) ∨ (v2H o c = 1 ∧ (H o c = 2 ∨ H o c = -2)) := by decide

def isA (o : Nat) : Bool := o == 1 || o == 2

/-- Contribution of one cycle edge (tail's third colour o, head's third colour o', own colour c) to the power of 2. -/
def contrib (o o' c : Nat) : Int := v2H o c - v2H o' c

/-- The construction rule: an axis→diagonal transition edge gets the other diagonal colour, a diagonal→axis transition edge gets the other axis colour. -/
def ruleColor (o o' : Nat) : Nat :=
  if isA o && !isA o' then 7 - o' else if !isA o && isA o' then 3 - o' else 0

/-- A valid edge: its colour is in 1..4 and differs from the third colours at both ends. -/
def validEdge (o o' c : Nat) : Bool :=
  c ∈ [1,2,3,4] && c != o && c != o'

/-- The key table: an edge between ends of the same class contributes 0; a rule-coloured axis→diagonal transition contributes 1, a diagonal→axis transition contributes 0. -/
theorem contrib_table : ∀ o ∈ [1,2,3,4], ∀ o' ∈ [1,2,3,4], ∀ c ∈ [1,2,3,4],
    validEdge o o' c = true →
      (isA o = isA o' → contrib o o' c = 0) ∧
      (isA o = true → isA o' = false → c = ruleColor o o' → contrib o o' c = 1) ∧
      (isA o = false → isA o' = true → c = ruleColor o o' → contrib o o' c = 0) := by decide

/-- The rule colour is valid. -/
theorem rule_valid : ∀ o ∈ [1,2,3,4], ∀ o' ∈ [1,2,3,4], isA o ≠ isA o' →
    validEdge o o' (ruleColor o o') = true := by decide
