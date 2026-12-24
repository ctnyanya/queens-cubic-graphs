# Every cubic graph is a queens graph (proof)

[中文](PROOF.zh.md)

**Theorem.** Let G be a finite simple graph in which every vertex has degree 3. Then the vertices of G can be placed as queens on a large enough chessboard so that two queens share a row, a column or a diagonal if and only if the corresponding vertices are adjacent; moreover, no three queens lie on a common line of attack (so it does not matter whether queens block each other).

This settles the conjecture of Erich Friedman on the Math Magic page of August 2005 (Geoff Exoo had checked it up to 14 vertices). In the language of graph drawing: with the four basic slopes {0, π/4, π/2, 3π/4}, every graph of maximum degree at most 3 has slope parameter at most 4. This answers the question at the end of arXiv 1106.1973; the best known upper bound was 7 (arXiv 1009.4641, Section 7).

The proof has four parts: linear algebra turns the problem into a combinatorial one (Sections 1–3); an explicit construction handles 3-connected graphs with at least 20 vertices (Sections 4–5); graphs with at most 18 vertices are checked by computer (Section 6); graphs of low connectivity are handled by gluing lemmas and induction (Sections 7–8). Section 9 lists how each step was verified.

---

## 1. Notation and reduction

**Colours are directions.** The four directions of attack are coded by four colours, each with a linear form:

| Colour | Direction | Linear form f_k(x, y) |
|---|---|---|
| 1 | vertical | x |
| 2 | horizontal | y |
| 3 | one diagonal | x + y |
| 4 | the other diagonal | x − y |

Two points p, q are aligned in direction k iff f_k(p) = f_k(q). The four forms are pairwise linearly independent (Lean: `pairwise_independent`).

**Colourings.** Colour the edges of G so that the three edges at each vertex have different colours (a proper 4-edge-colouring; every cubic graph has one, by Vizing's theorem). The colour not used at a vertex v is its *missing colour* m(v).

**Realization space.** For a colouring c let

  L(G, c) = { positions P = (p_v) of the vertices in the plane : f_{c(uv)}(p_u) = f_{c(uv)}(p_v) for every edge uv }.

This is a linear subspace defined over the integers.

**Bad forms.** For two vertices u ≠ w and a direction k, the linear form φ(P) = f_k(p_u) − f_k(p_w) is *bad* if uw is not an edge, or uw is an edge whose colour is not k.

**Definitions.** The colouring c is **faithful** (F) if no bad form vanishes identically on L(G, c). It is **free of redundancy** (S) if the constraints of the edges, as defining equations of L, are linearly independent. Both together are called **(H)**.

**Lemma 1.1 (faithful ⇒ queens).** If G has a faithful colouring, then G can be realized by queens with no three queens on a common line of attack.

Proof. Each bad form vanishes on a proper subspace of L. There are finitely many of them and rational points are dense in L, so some rational point of L avoids all these subspaces. Clearing denominators and translating gives integer coordinates on a finite board. Adjacent vertices are aligned in the direction of their colour; an alignment in another direction, or a coincidence of two queens, would make a bad form vanish. Non-adjacent vertices are aligned in no direction. If three queens were on one line of direction k, all three pairs would have to be edges of colour k, but two edges at a vertex have different colours. ∎

**Disconnected graphs.** The realization space of a disjoint union is the product of the spaces of the components. A bad form for two vertices in different components involves two independent translations, so it never vanishes identically. Hence it suffices to treat connected graphs.

---

## 2. Duality: stresses

**Lemma 2.1 (duality).** A bad form φ = f_k(p_u) − f_k(p_w) vanishes identically on L iff there are real weights ω_e on the edges (each edge oriented a→b) such that for every vertex x

  Σ_{e starting at x} ω_e f_{c(e)} − Σ_{e ending at x} ω_e f_{c(e)} = load(x),

where load(u) = f_k, load(w) = −f_k and all other loads are 0. Such weights are called a (u, w, k) *stress*; with all loads 0 it is a *self-stress*.

Proof. L is the kernel of P ↦ (f_{c(e)}(p_a) − f_{c(e)}(p_b))_e. A linear form vanishes on the kernel iff it is a combination Σ ω_e (f_{c(e)}(p_a) − f_{c(e)}(p_b)). Comparing the coefficients of p_x gives the equations. ∎

So (S) holds iff there is no nonzero self-stress.

**Lemma 2.2 (all or nothing).** If a vertex x carries no load and has three edges, then the weights of its three edges are either all zero or all nonzero, and in the latter case proportional to the relation coefficients r_m of its missing colour m (table in Section 3). If x carries no load and has only two edges, both weights are zero.

Proof. Any two direction forms are independent, so three pairwise independent covectors in the plane satisfy a one-dimensional space of linear relations, with all coefficients nonzero (Lean: `relation_holds`, `relation_nonzero`). The case of two edges is pairwise independence. ∎

**The cycle ratio ρ.** For an edge e = xy of colour c put ρ(x→y) = −r_{m(x)}(c) / r_{m(y)}(c). If both x and y lie in the "all nonzero" region of a stress, Lemma 2.2 gives λ_x r_{m(x)}(c) = −λ_y r_{m(y)}(c), that is λ_y/λ_x = ρ(x→y). For a cycle Z let ρ(Z) be the product of ρ along Z (reversing the orientation inverts it). Z is **trivial** if ρ(Z) = 1.

**Lemma 2.3 (support of a stress).** Let G be cubic and suppose there is a (u, w, k) stress or a nonzero self-stress. Let X be the set of vertices without load that have an edge of nonzero weight. Then (a) every neighbour of a vertex of X lies in X ∪ {u, w}, so X is a union of components of G − {u, w}; (b) every cycle of G[X] is trivial; (c) if X is empty, nonzero weights can only occur on the edge uw, so k = c(uw) and the pair is not bad.

Proof. (a) By Lemma 2.2 all three edges at x ∈ X are nonzero, and each neighbour either carries a load (u or w) or lies in X. (b) λ is consistent on X, so the product of ratios around a cycle is 1. (c) If X is empty, both ends of a nonzero edge carry loads, so the edge is uw, and the balance at u reads ω f_{c(uw)} = f_k. ∎

**Definition (property T).** A colouring has property T if for any two vertices u, w the graph G − {u, w} contains a non-trivial cycle.

**Theorem 2.4.** If G is 3-connected and cubic and the colouring has property T, then the colouring satisfies (H).

Proof. For a bad (u, w, k) stress, X is nonempty by 2.3(c); G − {u, w} is connected, so X = V − {u, w} by 2.3(a); then all cycles of G − {u, w} are trivial by 2.3(b), contradicting T. A self-stress is handled the same way (X is then the whole graph, and T provides a non-trivial cycle). ∎

---

## 3. The vertex factor formula

Let a cycle Z pass through x, entering along an edge of colour i and leaving along an edge of colour u, and let o be the colour of the third edge at x (the edge that leaves the cycle; called the *third edge* below). The missing colour is m = {1,2,3,4} − {i, u, o}, and the factor of x in ρ(Z) is −r_m(u)/r_m(i).

**Lemma 3.1.** −r_m(u)/r_m(i) = h_o(u)/h_o(i), where

| o | h_o(1) | h_o(2) | h_o(3) | h_o(4) |
|---|---|---|---|---|
| 1 | – | 1 | 1 | −1 |
| 2 | 1 | – | 1 | 1 |
| 3 | 1 | −1 | – | 1/2 |
| 4 | 1 | 1 | 1/2 | – |

The relation coefficients are r_4 = (1:−1, 2:−1, 3:1), r_3 = (1:−1, 2:1, 4:1), r_2 = (1:−2, 3:1, 4:1), r_1 = (2:−2, 3:1, 4:−1).

Proof. A finite check (Lean: `vertex_factor`, with H = 2h after cross-multiplying). ∎

Regrouping the vertex factors edge by edge,

  **ρ(Z) = Π over the edges e = x→y of Z, of colour c, of h_{o(x)}(c) / h_{o(y)}(c)**,

where o(x) is the colour of the third edge at x. An edge whose two ends have third edges of the same colour contributes 1.

---

## 4. Lemma A: a cycle can be made non-trivial using only its own edges

Colours 1 and 2 are **axis colours**, colours 3 and 4 are **diagonal colours**.

**Lemma A.** Let Z be a cycle (of any length, chords allowed) whose third edges have fixed colours, including at least one axis colour and at least one diagonal colour. Then the edges of Z alone can be recoloured, keeping the colouring proper, so that ρ(Z) ≠ 1. More precisely, the exponent of 2 in ρ(Z) equals the number of "axis blocks", which is at least 1.

**Construction.** Split the cycle into maximal blocks of consecutive vertices whose third edges are of the same class (axis or diagonal).
- The edge from the last vertex of an axis block to the first vertex of the next diagonal block (an *axis→diagonal transition*) gets the diagonal colour different from the third colour at its diagonal end.
- The edge from the last vertex of a diagonal block to the first vertex of the next axis block (a *diagonal→axis transition*) gets the axis colour different from the third colour at its axis end.
- The inner edges of an axis block get diagonal colours, alternating 3 and 4 backwards from the end of the block, the last one differing from the transition edge leaving the block.
- The inner edges of a diagonal block get axis colours, alternating 1 and 2 in the same way.

**Validity.** Inner edges have the class opposite to the third colours at their ends, so they avoid them; consecutive inner edges alternate; the last inner edge of a block differs from the exit transition by choice; the first inner edge has the class opposite to the entry transition; for a block of one vertex the entry and exit transitions are one axis and one diagonal colour; transition colours avoid both third colours (Lean: `rule_valid`).

**Computation.** By Section 3, each edge contributes v₂(h_{o(x)}(c)) − v₂(h_{o(y)}(c)) to the exponent of 2 in ρ(Z). A finite check (Lean: `contrib_table`) shows: an edge whose ends have third colours of the same class contributes 0; a rule-coloured axis→diagonal transition contributes +1; a diagonal→axis transition contributes 0. So the exponent equals the number of axis→diagonal transitions, that is the number of axis blocks, which is at least 1 (Lean: `total_eq`, `exists_ab_cycle`, `lemmaA_count`, for cycles of any length). The exponent is nonzero, so ρ(Z) ≠ 1. ∎

The construction was also checked on 197 370 random sequences of third colours of length 3 to 40 (`construct/lemA_construct.py`).

---

## 5. 3-connected graphs with at least 20 vertices

**Three-cycle lemma.** Every cubic simple graph with n ≥ 20 vertices has three pairwise vertex-disjoint induced cycles.

Proof. Take a shortest cycle C, of length g; it has no chord and its third edges are distinct. By the Moore bound, girth g ≥ 7 forces n ≥ 22 and g ≥ 8 forces n ≥ 30; in general n ≥ 2g + 8, and for g ≤ 6 this follows from n ≥ 20. Removing the vertices of C leaves n − g vertices and 3n/2 − 2g edges, so the excess (edges minus vertices) is k = n/2 − g ≥ 4. Repeatedly delete vertices of degree ≤ 1 (the excess does not decrease) and suppress vertices of degree 2 (the excess is unchanged). If what remains has two components containing cycles, take one cycle in each. Otherwise we get a multigraph M in which every vertex has degree 3, with 2k ≥ 8 vertices. M has two disjoint cycles: a loop together with a cycle in M minus its vertex (excess ≥ k − 1 ≥ 0); or a double edge together with a cycle in M minus its two ends (excess ≥ k − 2 ≥ 0); or, if M is simple, a shortest cycle C' of length g' together with a cycle in M − C', whose excess is at least k − g' ≥ 0 (g' = 3: 2k ≥ 8 > 6; g' = 4: 2k ≥ 8; g' ≥ 5: 2k ≥ Moore(g') ≥ 2g'). Lifting these cycles to G gives, with C, three disjoint cycles; replacing a cycle with a chord by the shorter cycle cut off by the chord keeps them disjoint and makes them induced. ∎

**The Lean proof of the three-cycle lemma (`ThreeCyc.lean`).** Same idea, without multigraphs. The length g of a shortest cycle is bounded by a Moore bound (layer the vertices by distance from a vertex; without short cycles each layer doubles), giving 2g + 8 ≤ n. After deleting a shortest cycle the rest has edges ≥ vertices + 4, and induction on the number of vertices gives two disjoint cycles: delete a vertex of degree ≤ 1; for a vertex of degree 2 whose neighbours are adjacent, take that triangle, and the rest still has a cycle; if they are not adjacent, smooth the vertex out (replace its two edges by one, and put the vertex back when lifting cycles); finally, in the cubic case, delete a shortest cycle (of length ≤ half the number of vertices), and the rest still has a cycle. The cycles obtained may have chords; the Lean versions of Lemmas B and A do not need induced cycles.

**Lemma B (both classes on the third edges).** Let Z₁, Z₂, Z₃ be disjoint induced cycles and let Q be G minus the edges of the three cycles. Then Q has a proper 4-edge-colouring such that the third edges of each Z_t include an axis colour and a diagonal colour.

Proof. It is enough to split the edges of Q into two classes (axis/diagonal) such that (i) every vertex not on the cycles (degree 3 in Q) has edges of both classes; (ii) neither class contains an odd cycle; (iii) the third edges of each Z_t have both classes. Each class is then a union of paths and even cycles, which we colour alternately with the two colours of the class.

For (i) and (iii): identify all vertices of each Z_t (they are leaves of Q) to a single vertex ζ_t, giving a multigraph Q'. Every vertex of Q' has degree at least 3 (vertices off the cycles have degree 3; ζ_t has degree |Z_t| ≥ 3, since an induced cycle has distinct third edges). In each component, if there are vertices of odd degree, add a new vertex joined to all of them and take an Euler circuit starting at the new vertex; otherwise (all degrees even, hence ≥ 4) start anywhere. Colour the circuit alternately with the two classes and delete the new vertex. Each passage of the circuit through an original vertex uses two edges of different classes, and a vertex of degree ≥ 3 has at least one passage using two original edges, so it sees both classes.

For (ii): an odd monochromatic cycle C'' can only use vertices off the cycles (leaves lie on no cycle). Each vertex of C'' has exactly one edge of the other class and is an end of a path of that class. Call an edge ab of C'' immovable if a and b are the two ends of the same path of the other class. Immovable edges are pairwise non-adjacent, so an odd cycle has a movable edge; move it to the other class. Its ends still see both classes, C'' is broken, two paths of the other class are joined into one without creating a cycle, and (iii) is unaffected since the edge is not a third edge. The number of odd monochromatic cycles drops by one; repeat. ∎

**Another proof of Lemma B (used in Lean, `LemmaB.lean`; induced cycles are not needed).** First give Q a proper 4-colouring: Q has maximum degree ≤ 3, and every component of Q contains a cycle vertex (of degree 1 in Q); delete an edge at a vertex of degree ≤ 2, colour the rest by induction, and put the edge back — at most 1 + 2 colours are taken at its ends, so a colour is free. Among all proper colourings, take one with the largest number of cycles whose third edges have both classes. If some Z_t does not, its third edges are all of one class. For each vertex z of Z_t, let a be the colour of its third edge and a′ its partner (1↔3, 2↔4: one axis, one diagonal), and swap a and a′ on the component of z in the graph of edges coloured a or a′ (a Kempe chain); the colouring stays proper. A Kempe chain is connected with all degrees ≤ 2, so by counting degrees it contains at most 2 vertices of degree 1, that is, at most 2 cycle vertices. After the swap the third edge of z has changed class while some vertex of Z_t is not on the chain, so Z_t is now fine; unless the other end of the chain is the only vertex of its class in another good cycle (a critical vertex), every good cycle stays good — contradicting maximality. So the chain of every z ∈ Z_t contains a critical vertex, and different z give different critical vertices (two chains of the same colour pair that coincide would contain 3 vertices of degree 1; different colour pairs are disjoint). But each cycle has at most one critical vertex, so there are at most 2, contradicting |Z_t| ≥ 3.

**Theorem 1.** Every 3-connected cubic graph with at least 20 vertices has a colouring satisfying (H).

Proof. Take Z₁, Z₂, Z₃ by the three-cycle lemma, colour Q by Lemma B, and recolour the edges of each Z_t by Lemma A, so that ρ(Z_t) ≠ 1. The cycles are disjoint, so recolouring one of them changes no colour at a vertex of another; all three are non-trivial at once. Two vertices meet at most two of the three cycles, so property T holds, and Theorem 2.4 gives (H). ∎

The construction is implemented in `construct/theorem1.py`. It gives colourings satisfying (H) on random 3-connected graphs with 20 to 60 vertices, the dodecahedron, the Desargues graph, the McGee graph (girth 7), the Tutte–Coxeter graph (girth 8), the Nauru graph, GP(13,5), the Foster graph (90 vertices, girth 10), and samples of the 3-connected graphs with 20 and 22 vertices.

---

## 6. At most 18 vertices: computer

There are 45 982 connected cubic graphs with 4 to 18 vertices (1 + 2 + 5 + 19 + 85 + 509 + 4060 + 41301, generated with nauty's geng). Two methods that share no code:

- **Method 1 (certificates mod p, `verify/cert_modp.cpp`).** Find a colouring and check modulo p = 2⁶¹ − 1 that the constraint matrix has full row rank and that no bad form lies in its row space. This is a rigorous certificate over the rationals: the rank of an integer matrix mod p is at most its rank over Q, so full row rank mod p gives (S), and an increase of the rank mod p when a bad form is added gives an increase over Q, so the form is not in the rational row space (F).
- **Method 2 (exact rationals, `verify/exact_coords.py`).** Read the colouring found by Method 1, compute the rank exactly with fractions (= number of edges, that is (S)), compute an exact basis of the realization space, take an integer combination to get integer coordinates, and check every pair directly: aligned ⇔ adjacent, the direction equals the colour of the edge, and no two queens coincide. This also proves (F): a bad form vanishing on L would vanish at this point.

Result: all 45 980 graphs other than K₄ and K₃,₃ have a colouring satisfying (H), and the two methods agree. The coordinates are in `data/coords/`.

K₄ and K₃,₃: K₄ has 6 constraints on 8 coordinates while translations and scaling always lie in L (3 dimensions), so a constraint is always redundant; every faithful colouring of K₃,₃ has exactly one redundant constraint (checked over all 1056 proper colourings). Both have faithful colourings (`construct/gadgets.py`), so both are queens graphs.

---

## 7. Low connectivity: gluing lemmas

A *side* is the subgraph induced by one side of a cut; its one or two interface vertices have only two edges. Faithfulness of a side (a connected subgraph that is not cubic) is defined as in Section 1; a side has no nonzero self-stress (by Lemma 2.2, the support of a self-stress consists of vertices of degree 3 whose neighbours are all in the support, which is impossible in a connected graph with a vertex of degree 2). The *free colours* of an interface vertex are the colours it does not use.

Two facts used throughout. (1) Faithfulness passes to induced subgraphs (deleting vertices only enlarges the realization space). (2) Symmetry: the linear maps (x,y)↦(−y,x), (x,y)↦(x,−y) and (x,y)↦(x+y,x−y) generate 8 maps that permute the four directions; the corresponding colour permutations form D₄ = {id, (34), (12), (12)(34), (13)(24), (14)(23), (1324), (1423)}. Applying a permutation from D₄ to the colouring of one side preserves faithfulness and (H). D₄ is transitive on the 4 colours; on ordered pairs of distinct colours it has two orbits, the pairs of the same class (both axis or both diagonal, 4 pairs) and the mixed pairs (8 pairs), and it is transitive on each.

**L1 (subdivision).** Let the cubic graph G₀ have a colouring satisfying (H), let xy be an edge of colour k, and let m be the missing colour of y. Insert a new vertex v in the middle of xy, colour xv with k and vy with m, and keep all other colours. The resulting graph is faithful, and the free colours of v are {1,2,3,4} − {k, m}.

Proof. Take a stress of the new graph, with weights α on xv and β on vy. The same weights on G₀, with weight α on xy, give a chain of G₀ with the same loads, except that y also receives the load of v; and the balance at v reads α f_k − β f_m = load(v).
- v carries no load: α f_k = β f_m, so α = β = 0 by independence. Then G₀ has a stress with the same loads not using xy; by (F) for G₀ the pair is an edge of G₀ with the right colour. If this edge is xy, subtracting the stress of the edge xy gives a self-stress of G₀ that is nonzero on xy, contradicting (S). Otherwise it is an edge of the new graph too, so the pair is not bad.
- v carries the load −f_κ and the other load is at w ≠ y: G₀ has a (y, w, κ) stress, so by (F) and (S) yw is an edge of G₀ of colour κ and the stress is that edge alone. If yw = xy (w = x, κ = k), then α = −1, β = 0 and the stress in the new graph is the edge vx of colour k, which is not bad. If yw ≠ xy, then α = 0, and the balance gives β f_m = f_κ, so κ = m; but y has no edge of colour m in G₀, a contradiction.
- w = y: the loads cancel in G₀, giving a self-stress, which is 0 by (S); so α = 0 and κ = m, i.e. the pair is the edge vy, which is not bad.
A self-stress reduces as in the first case to a self-stress of G₀, which is 0. ∎

**Corollary L1′ (a side from its closure).** Let a side A of a 2-edge cut have non-adjacent interface vertices a₁, a₂, and let the closure G_A = G[A] + a₁a₂ satisfy (H), with a₁a₂ of colour k and m the missing colour of a₂ in G_A. Then G[A] is faithful; the free colours of a₁ include {k, m(a₁)} and those of a₂ include {k, m}; and A has the **three-point property (P3)** for the pair (k₁, k₂) = (k, m): for every vertex u ∈ A other than a₁, a₂ and every direction κ, G[A] has no chain with loads −f_κ at u, γ₁f_{k₁} at a₁ and γ₂f_{k₂} at a₂ (where γ₁f_{k₁} + γ₂f_{k₂} = f_κ). Exchanging the roles of a₁ and a₂, the same holds for the pair (m(a₁), k).

Proof. Insert v in a₁a₂ (a₁v of colour k, va₂ of colour m); by L1 the result G_A⁺ is faithful. G[A] = G_A⁺ − v is an induced subgraph, hence faithful. If (P3) failed, moving the loads at a₁, a₂ along va₁, va₂ to v would give a (u, v, κ) stress in G_A⁺, while u and v are not adjacent. ∎

**L2 (bridge).** Let ab be a bridge, let the sides G[A], G[B] be faithful, and let k be a common free colour of a and b; colour the bridge k. Then G is faithful and has no self-stress.

Proof. Summing the balance equations over A (inner edges cancel) shows that the bridge carries the total load of A. If both loads are in A, the bridge has weight 0 and the stress lives in G[A], which is faithful. If u ∈ A and w ∈ B, the total load −f_κ of A is carried by the bridge, so κ = k, and the A-part is a (u, a, k) stress in G[A]; since k is free at a, u = a. Likewise w = b, so the pair is the bridge itself. Self-stresses are 0 in the same way. ∎

The free colours can always be matched: apply to B a permutation from D₄ that sends a free colour of b to a free colour of a.

**L3 (2-edge cut, equal cut colours).** Let {a₁b₁, a₂b₂} be a 2-edge cut with non-adjacent interfaces on both sides, and let the closures G_A, G_B satisfy (H). Permute the colours of B so that both closure edges have the same colour k, and colour both cut edges k. Then G satisfies (H).

Proof. Suppose both loads are in A. Summing over B, the cut edges contribute β f_k at b₁ and −β f_k at b₂, so the B-part plus weight β on the closure edge b₁b₂ is a self-stress of G_B, hence 0 by (S); so β = 0, the B-part and the cut edges vanish, and the stress is a stress of G[A], i.e. of G_A not using a₁a₂. By (F) for G_A it is not bad (if the pair were a₁, a₂ with direction k, subtracting the stress of a₁a₂ would give a self-stress of G_A nonzero on a₁a₂, contradicting (S)). Suppose u ∈ A and w ∈ B: the total load −f_κ of A is carried by the two cut edges of colour k, so κ = k; moving the contribution at a₂ to a₁ along the closure edge gives a (u, a₁, k) stress in G_A, so u ∈ {a₁, a₂}. If u = a₁, the same argument makes the A-part a self-stress of G_A, hence 0; only a₁b₁ carries weight, and the B-part is a (b₁, w, k) stress, so w = b₁ (w = b₂ would give a self-stress of G_B nonzero on b₁b₂), and the pair is the cut edge a₁b₁. The case u = a₂ is the same. Self-stresses reduce to self-stresses of the closures, which are 0. ∎

**L4 (2-edge cut, different cut colours).** Let {a₁b₁, a₂b₂} be a 2-edge cut such that every component of each side is faithful, k₁ is a common free colour of a₁ and b₁, k₂ is a common free colour of a₂ and b₂, k₁ ≠ k₂, and A has property (P3) for (k₁, k₂). Colour a₁b₁ with k₁ and a₂b₂ with k₂. Then G is faithful and has no self-stress. (Side B may be disconnected.)

Proof. If one side carries no load, summing over it gives β₁f_{k₁} + β₂f_{k₂} = 0, so both cut edges have weight 0 and the stress lives in the other side, which is faithful. Suppose u ∈ A and w ∈ B (in the opposite case apply (P3) to w in the same way). The loads on A are −f_κ at u and the contributions γ₁f_{k₁}, γ₂f_{k₂} of the cut edges at a₁, a₂, with γ₁f_{k₁} + γ₂f_{k₂} = f_κ. If u ∉ {a₁, a₂} this contradicts (P3). If u = a₁, the loads on A become −γ₂f_{k₂} at a₁ and γ₂f_{k₂} at a₂; since G[A] is faithful (even if a₁a₂ is an edge, its colour is not k₂, which is free at a₂), γ₂ = 0, so κ = k₁ and the A-part is a self-stress, hence 0; the B-part is a (b₁, w, k₁) stress, and since G[B] is faithful and k₁ is free at b₁, w = b₁: the pair is a cut edge. Self-stresses: the cut edges have weight 0 and the sides have no self-stress. ∎

**L5 (ladder side).** Let a side S consist of r ≥ 1 rungs p_iq_i and an end block E: the edges are p_i–p_{i+1}, q_i–q_{i+1} and p_i–q_i; p_r and q_r are joined to the interface vertices c₁, c₂ of E (c₁, c₂ not adjacent); the interface of S is p₁, q₁ (each with two edges). The cut edges at E are coloured in one of two ways: (good end) the closure G_E satisfies (H) and both cut edges get the colour of the closure edge; (exceptional end) the side E is faithful, the cut edges have different colours e₁ ≠ e₂, and E has (P3) for (e₁, e₂). The ladder itself gets any proper colouring. Then S is faithful.

Proof. By Lemma 2.2 an unloaded vertex with one edge of weight 0 has all edges of weight 0, and the unloaded vertices p₁, q₁ of degree 2 have weight 0 on both edges.
- No load on the ladder: going down rung by rung from p₁, q₁, the ladder and the cut edges at E all vanish, so the stress lives in E, which is faithful.
- Both loads on the ladder: E carries no load, so the cut edges at E vanish (by (S) for G_E as in L3 at a good end, by e₁ ≠ e₂ as in L4 at an exceptional end). Going inwards from both ends, nonzero edges can only join the two loaded vertices, so the pair is an edge (if the loaded vertices are opposite corners of a square of the ladder, the other two corners each have an edge of weight 0, so all weights vanish and the loads are 0, a contradiction).
- One load u on the ladder and one load w in E: at a good end, summing over E shows that κ is the colour of the cut edges, and moving along the closure edge gives a (w, c₁, κ) stress in G_E, so w ∈ {c₁, c₂} and only one cut edge carries weight. Say w = c₁; then the cut edge at q_r vanishes, so q_r is all zero, the rung at p_r vanishes, and if p_r carried no load, "all or nothing" would contradict the nonzero cut edge; so u = p_r and the pair is a cut edge. At an exceptional end, (P3) gives the same conclusion as in L4.
- Self-stresses vanish going down from p₁, q₁. ∎

Free colours at the interface of S: if r = 1 and E is an exceptional end (e₁ ≠ e₂), take the rung colour x₁ ∉ {e₁, e₂} and let y be the fourth colour; then p₁ has free colours {e₂, y} and q₁ has {e₁, y}, so the ordered pairs (e₂, e₁), (e₂, y), (y, e₁) are available, and among the pairs of three distinct colours both types occur. Otherwise colour the two sides p₁p₂ and q₁q₂ alike (with s₁; for r = 1, s₁ is the colour of the cut edges); then p₁ and q₁ have the same set of free colours F = {1,2,3,4} − {s₁, x₁}, where x₁ is the colour of the rung p₁q₁. There are 3 choices for x₁, and both types of F (same class or mixed) occur.

**L6 (triangle).** Let G have a triangle T = {t₁, t₂, t₃} whose outer neighbours x₁, x₂, x₃ are distinct, and let G' = G/T (T contracted to a vertex t). Suppose G' satisfies (H) and the edges of t have colours c₁, c₂, c₃. Colour G by keeping the colours c_i on t_ix_i and colouring the triangle by any proper colouring (for example t₁t₂, t₂t₃, t₃t₁ get c₃, c₁, c₂). Then G satisfies (H).

Proof. Push a stress of G down to G': put the weight of t_ix_i on tx_i, drop the triangle edges, and give t the sum of the loads on T. The forces inside the triangle cancel in pairs, so this is a stress of G'.
- No load on T: G' has a stress for the same pair, so by (F) for G' the pair is an edge of G' with the right colour, hence also an edge of G.
- Both loads on T: G' has a self-stress, which vanishes by (S); so the three outer edges have weight 0. The third vertex t_l is unloaded with outer weight 0, and its two triangle edges have different colours, so they vanish too; then the balance at a loaded vertex has a single term, the edge between the two loaded vertices, so the pair is a triangle edge with the right colour.
- u = t_i and w ∉ T: G' has a (t, w, κ) stress, which by (F) and (S) is the edge tx_j itself: w = x_j, κ = c_j, the outer edge t_jx_j has weight 1 and the other two outer edges have weight 0. If j = i the pair is the edge t_ix_i. If j ≠ i, the third vertex t_l is unloaded with outer weight 0, so its two triangle edges vanish; then t_j is unloaded, t_jt_l vanishes, and the two remaining edges t_jt_i and t_jx_j have different colours and zero resultant, so t_jx_j has weight 0, not 1, a contradiction.
- Self-stresses: G' has a self-stress, so the outer edges vanish, and at each triangle vertex the two remaining edges have different colours, so they vanish too. ∎

(An earlier version required the triangle to be coloured by Lemma A with ρ(T) ≠ 1, to rule out "T ⊆ X". Once the stress is pushed down to G', that case is excluded directly by (S) for G', so this is not needed.)

**Exceptional blocks (computer, `construct/gadgets.py`).** Sides whose closure is K₄ or K₃,₃ cannot use L1′; they are computed directly.
- The diamond (K₄ minus an edge) and K₃,₃ minus an edge, as a side of a 2-edge cut: for both types of ordered pairs (k₁, k₂) there is a colouring such that "the side plus a new vertex v joined to both interface vertices" is faithful, which is exactly "the side is faithful and has (P3) for (k₁, k₂)".
- K₄ and K₃,₃ with one edge subdivided (bridge sides, the interface being the new vertex): both have faithful colourings.

**The gluing lemmas in Lean (`lean/Glue*.lean`).** All graphs live on one vertex set (sides, closures, subdivided graphs and contracted graphs; unused vertices are isolated). (H) is written with stresses: (F) says that a stress with loads f_k at u and −f_k at w must be the edge uw of colour k; (S) says that there is no nonzero self-stress. The lemmas are L1 = `glue_subdiv`, L1′ = `glue_side`, L2 = `glue_bridge`, L3 = `glue_cut2_same`, L4 = `glue_cut2_diff`, L6 = `glue_tri`. The text asks only that sides be faithful, while Lean asks for (H) on sides; these agree because a side has no nonzero self-stress (`nss_of_low`: all degrees are ≤ 3 and every edge can be reached from a vertex of degree ≤ 2). The free-colour conditions in L2 and L4 follow from the colouring of the whole graph being proper.

In Lean, L5 is replaced by a simpler step, **adding one rung** (`glue_rung`): let a side S′ satisfy (H), with interface vertices p and q of degree 2; add new vertices p₀, q₀ and edges p₀p, q₀q, p₀q₀, with the whole colouring proper; then the new side satisfies (H). Proof. An unloaded p₀ (or q₀) has two edges of different colours, so both have weight 0. Both loads in S′: the edges at p₀ and q₀ vanish and we are in S′. Loads at p₀ and at w in S′: the edges at q₀ vanish, the balance at p₀ shows that p₀p has colour κ and weight 1, and S′ gets a (p, w, κ) stress; if w ≠ p, then pw is an edge of S′ of colour κ, which clashes with the edge pp₀ of colour κ at p. Loads at p₀ and q₀: S′ is unloaded, and summing over S′ shows that the contributions of pp₀ and qq₀ add up to 0; if their colours differ, both vanish; if both have colour c, S′ carries a multiple of a (p, q, c) stress, and a nonzero multiple would make pq an edge of S′ of colour c, which clashes with pp₀; so the balance at p₀ has the single term p₀q₀. Self-stresses as in the first case. ∎ A ladder side is an end block with rungs added one at a time. For a regular end, (H) for the closure gives (H) for the end block (`hh_of_closure`); for an exceptional end, L4 adds the first rung (the other side is a single edge, `hh_edge`). A disconnected side is handled by `glue_disj` (two parts with no edges between them, each with (H), together have (H)).

The D₄ symmetry, the choice of free colours at the interfaces and the exceptional blocks are formalized as well; see the end of Section 8.

---

## 8. Induction: all cubic graphs

**Theorem 2.** Every connected cubic simple graph G other than K₄ and K₃,₃ has a colouring satisfying (H); K₄ and K₃,₃ have faithful colourings.

Proof. Induction on the number of vertices n. For n ≤ 18 see Section 6. Let n ≥ 20 and assume the statement for fewer vertices.

1. **A triangle with distinct outer neighbours.** G' = G/T has n − 2 ≥ 18 vertices and is connected, simple, cubic, and neither K₄ nor K₃,₃, so it satisfies (H) by induction; by L6 so does G. From now on every triangle has two outer neighbours that coincide, so it lies in a diamond (K₄ minus an edge).
2. **G is 3-connected.** Theorem 1.
3. **G has a bridge ab.** Each side has at least 5 vertices. First, **each side of a bridge has a faithful colouring, and the free colours at its interface can be matched as needed** (induction on the size of the side). For side A (B is the same), let a₁, a₂ be the other neighbours of a. If a₁, a₂ are not adjacent, let G_A^s = G[A] − a + a₁a₂ (cubic, simple, connected, fewer than n vertices). If it is neither K₄ nor K₃,₃, it satisfies (H) by induction, and G[A] is obtained by inserting a in the edge a₁a₂, so it is faithful by L1; if it is K₄ or K₃,₃, G[A] is an exceptional block with a faithful colouring found by computer. If a₁, a₂ are adjacent, the triangle a a₁ a₂ has outer neighbours b, a₁', a₂', two of which coincide; b lies in B, so a₁' = a₂' =: z, {a, a₁, a₂, z} is a diamond, and the third edge zz'' of z is also a bridge. Then use the 2-edge cut {ab, zz''}: one side is the diamond (an exceptional block with pairs of both types), the other side consists of the two components G[B] and G[A − diamond], each faithful as a side of a bridge. A permutation from D₄ can be applied to each component separately, so the free colours at b and at z'' can be matched to the two colours of a pair of the diamond, and L4 shows that G is faithful without self-stress. (Here G[B] and G[A − diamond] are again sides of bridges, and their faithfulness is obtained in the same way: if the two neighbours of the interface vertex are not adjacent, by the closure and L1; if they are adjacent, the interface lies in a diamond whose other end carries another bridge, so the side is a diamond plus a bridge plus a smaller bridge side, which is faithful by L2 and induction on the smaller side; the diamond itself, with two interface vertices of degree 2, is faithful by computer.) Otherwise both sides are faithful and L2 shows that G is faithful without self-stress.
4. **No bridge, but a 2-edge cut.** Take a 2-edge cut {a₁b₁, a₂b₂} with the smallest possible side A. Then a₁ ≠ a₂ (otherwise the third edge of a₁ would be a bridge), and a₁, a₂ are not adjacent (otherwise consider their third neighbours a₁', a₂': if they coincide, the triangle a₁a₂a₁' has distinct outer neighbours b₁, b₂ and the third neighbour of a₁', which step 1 has excluded; if not, {a₁a₁', a₂a₂'} is a 2-edge cut with a smaller side). So the closure G_A is simple.
   - (4a) b₁, b₂ are not adjacent and neither G_A nor G_B is K₄ or K₃,₃: both closures satisfy (H) by induction; apply L3.
   - (4b) b₁, b₂ are not adjacent and one closure is K₄ or K₃,₃ (both cannot be, as then n ≤ 12): say A is the exceptional block and B is good. By L1′, G[B] is faithful, b₁ has the free colour k_B and b₂ the free colour m_B(b₂); the exceptional block has a pair of the same type as (k_B, m_B(b₂)); align them by a permutation from D₄ and apply L4 with (P3) on the side of the block.
   - (4c) b₁, b₂ are adjacent: follow the rungs until an end block C with non-adjacent interface vertices (the ladder cannot return to A, and the two interface vertices cannot coincide, as there is no bridge). Then G = A + rungs + C. The side B = rungs + C is a ladder side as in L5 (with a good or exceptional end), hence faithful, and the type of its free set F can be chosen. If A is good, L1′ gives faithfulness and (P3) for the pair (k_A, m_A(a₂)); if A is exceptional, use a pair of the block. Choose F of the same type, permute the colours of the ladder side so that F is exactly this pair, and apply L4.
   In all cases G is faithful without self-stress, that is (H).

For the faithful colourings of K₄ and K₃,₃ see Section 6. ∎

**Main theorem.** Every finite cubic simple graph can be realized by queens (aligned ⇔ adjacent, no three queens on a line).

Proof. Each component has a faithful colouring by Theorem 2; apply Lemma 1.1 and the remark at the end of Section 1. ∎

**Corollary.** Every graph of maximum degree at most 3 can be realized with the four basic slopes in the sense of the slope parameter (the slope of the segment between two vertices is one of the four iff they are adjacent), so its slope parameter is at most 4. Proof: every graph of maximum degree ≤ 3 is an induced subgraph of a cubic graph (attach a copy of K₄ with a subdivided edge for each missing edge), and faithfulness passes to induced subgraphs.


**The induction in Lean (`lean/Ind*.lean`, `D4.lean`, `Cert.lean`).** Theorem 2 and the main theorem are proved in Lean (`thm2`, `queens_all`). The only hypothesis is the computer check up to 18 vertices, stated as `BaseCase`: every connected cubic graph with at most 18 vertices, other than the one with 4 vertices (K₄) and the triangle-free one with 6 vertices (K₃,₃), has a proper colouring that is faithful and has no self-stress. The Lean proof differs from the text above in a few places:
- All graphs live on one vertex set, and the induction is on the number of vertices of the "support" (the vertices with an edge); connectivity is stated with cuts. "Not 3-connected ⇒ a bridge or a 2-edge cut" is proved in Lean (`cut3_closed`: for cubic graphs vertex connectivity equals edge connectivity).
- The exceptional blocks no longer use the computer: each comes with a small integer queens placement, and Lean checks with `decide` that it is aligned along the edges and has no other alignments (`Cert.lean`; all coordinates have absolute value at most 4). The faithful colourings of K₄ and K₃,₃ themselves are checked the same way.
- Bridges (step 3): induction on the size of a bridge side (`bridge_side`). If the other two neighbours of the interface are adjacent, the interface lies in a diamond whose other end is another bridge, so L2 is used inside this side (the diamond plus a smaller side) instead of switching to a 2-edge cut.
- Ladder sides ((4c)): induction on the size of the side (`ladder`), removing the outermost rung each time; the innermost end block only needs (H) (a regular end from its closure, an exceptional end from a certificate), not (P3); the free colours at the interfaces of a ladder side can be any two prescribed distinct colours.
- The D₄ symmetry (`D4.lean`): each of the three generators comes from a linear map of the plane and preserves proper colourings, (H) and (P3); transitivity on colours and on ordered colour pairs of the same type is checked with `decide`.
- The main theorem: each component is handled separately (K₄ and K₃,₃ by certificates, the others by Theorem 2); two parts with no edges between them, each faithful, are faithful together; Lemma 1.1 then gives the queens placement.

---

## 9. How each step was verified

| Part | Written proof | Computer | Lean |
|---|---|---|---|
| 1.1 faithful ⇒ queens (integer coordinates, no three on a line) | ✓ | | ✓ `Generic.lean` (`queens_of_faithful`) |
| 2.1 duality | ✓ | | ✓ `Dual.lean` (`stress_of_forced`) |
| 2.2 all or nothing (relation coefficients, independence) | ✓ | | ✓ `Core.lean`, `Stress.lean` (`aon`) |
| 2.3 support, 2.4 T ⇒ (H) (3-connected cubic graphs) | ✓ | compared with direct linear algebra during exploration | ✓ `Stress.lean` (`faithful_of_T`) |
| 3.1 vertex factor formula | | | ✓ `vertex_factor` |
| Lemma A: the colouring is valid and proper (any length) | ✓ | 197 370 random sequences | ✓ `LemmaA.lean` (`cyc_valid`, `cyc_proper`); on the graph `Main.lean` (`lemmaA_graph`) |
| Lemma A: exponent of 2 = number of axis blocks ≥ 1, cycle ratio ≠ 1 | ✓ | exhaustive for lengths 3–11 | ✓ `cyc_total`, `rho_seq_ne_one` (list version in `Count.lean`) |
| Three-cycle lemma (with the Moore bound and two disjoint cycles) | ✓ | construction run on many graphs | ✓ `ThreeCyc.lean` (`three_cycles`; `Moore.lean`, `Girth.lean`, `TwoCyc.lean`) |
| Lemma B | ✓ | construction run on many graphs | ✓ `LemmaB.lean` (`lemmaB`, by the other proof; `ColorB.lean`, `KempeB.lean`, `GoodB.lean`) |
| Theorem 1: 3-connected, ≥ 20 vertices ⇒ queens | ✓ | | ✓ `queens_of_large` |
| The 45 982 graphs with ≤ 18 vertices | | two independent methods | |
| The construction on large graphs | | 3-connected graphs with 100–1000 vertices: random point mod p via FLINT, every pair checked (independent code, probabilistic) | |
| Glued graphs with bridges, 2-edge cuts, ladders, several components | | 40 graphs, exact rational coordinates, every pair checked (independent code) | |
| Exceptional blocks | | ✓ | ✓ `Cert.lean`, `IndBad.lean` (integer queens-placement certificates) |
| Gluing lemmas L1–L6 (L5 via "adding one rung") | ✓ | each tested on dozens to over a hundred random constructions, all passed | ✓ `GlueSub.lean`, `GlueCut.lean`, `GlueRung.lean`, `GlueTri.lean`, `GlueSide.lean` |
| The case analysis of Theorem 2 | ✓ | | ✓ `IndMain.lean` (`thm2`; `IndTri`, `IndBridge`, `IndLadder`, `IndCut2` and others) |
| Main theorem (assuming the computer check up to 18 vertices) | ✓ | | ✓ `IndFinal.lean` (`queens_all`) |

Lean (`lean/`, Lean 4.36 with Mathlib): `lake build` succeeds, `leanchecker` replays every module, and the main theorems depend only on Lean's three standard axioms, with no `sorry`. Theorem 1 is fully formalized: every 3-connected cubic graph with at least 20 vertices is a queens graph (`queens_of_large`), including the duality, all or nothing, Theorem 2.4, Lemma A, Lemma B, the three-cycle lemma and the Moore bound. In Lean, property T is stated with closed walks, which is slightly more general than cycles, and the Lean versions of Lemmas A and B do not need induced cycles. The gluing lemmas L1–L6 are formalized as well (see the end of Section 7; L6 does not need ρ(T) ≠ 1). The case analysis of Theorem 2 and the main theorem are formalized as well (see the end of Section 8): the only hypothesis of the main theorem `queens_all` is the computer check up to 18 vertices (`BaseCase`, done by two programs that share no code), and this is the only part of the proof not checked in Lean.
