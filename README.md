# Every cubic graph is a queens graph

[中文说明](README.zh.md)

**Problem.** Draw a graph in which every vertex has degree 3. Can the vertices be placed as queens on a chessboard so that two queens attack each other (share a row, a column or a diagonal) exactly when the vertices are adjacent?

Erich Friedman asked this on his [Math Magic page of August 2005](https://erich-friedman.github.io/mathmagic/0805.html) and conjectured that the answer is always yes; Geoff Exoo had checked all 3-regular graphs with 14 vertices. In graph drawing the same question appears as the *slope parameter* with the four basic slopes: Mukkamala and Pálvölgyi asked at the end of [*Drawing cubic graphs with the four basic slopes*](https://arxiv.org/abs/1106.1973) whether the slope parameter of cubic graphs is four; the known bound was seven (Keszegh, Pach, Pálvölgyi and Tóth, *Cubic graphs have bounded slope parameter*; see also [arXiv 1009.4641](https://arxiv.org/abs/1009.4641), Section 7).

**Answer.**

> **Every finite 3-regular graph can be realized by queens**, and the queens can be chosen so that no three of them lie on a common line of attack.

Consequently every graph of maximum degree at most 3 has slope parameter at most 4, realized with the four basic slopes.

![The question, with examples](images/explain.png)

## How the proof works

1. **Directions first, positions later.** Give every edge one of the four directions (vertical, horizontal, two diagonals) so that the three edges at a vertex get different directions. The placements that respect these directions form a linear space; if no forbidden alignment holds on the whole space, a generic point is a valid placement (checked in Lean).
2. **Forbidden alignments are stresses.** A forbidden alignment of two vertices is equivalent to a system of forces on the edges that balances everywhere except at those two vertices. Three forces in different directions balance only if they are all zero or all nonzero, so such a stress fills whole regions, and on every cycle inside such a region a certain product of ratios must equal 1 (checked in Lean).
3. **A formula for that product.** The factor contributed by a vertex depends only on the three colours there, through a 4×3 table (checked in Lean). From it: if the edges leaving a cycle include both an axis direction and a diagonal one, recolouring the cycle's own edges makes the exponent of 2 in the product positive, so the product is not 1 (checked in Lean for cycles of any length, including that the recolouring is always possible).
4. **3-connected graphs with at least 20 vertices.** Find three disjoint cycles, colour the other edges by an Euler tour so that each cycle sees both classes, and make all three cycles non-trivial. Removing any two vertices leaves one of them intact, so no forbidden alignment is forced. All of this step is checked in Lean, including finding the three cycles (with a Moore bound) and the colouring.
5. **Graphs with at most 18 vertices.** All 45 982 connected ones were checked by computer with two methods that share no code.
6. **Low connectivity.** Cut along bridges, 2-edge cuts, ladders and triangles, and glue back with six gluing lemmas; the exceptional small pieces built from K₄ and K₃,₃ are handled by explicit queen placements.

The full proof is in [`PROOF.md`](PROOF.md) ([Chinese version](PROOF.zh.md)).

## What is new, and what is not

**Not new.** The four-slope drawing of every cubic graph (Mukkamala and Pálvölgyi, 2011) allows non-adjacent vertices to be aligned, so it does not answer this question. Friedman's page shows explicit queen placements for many small graphs, by Dave Langers, Daniele Degiorgi, Geoff Exoo and others.

**New, as far as we know.** The theorem itself; the stress formulation and the vertex factor table; the construction for 3-connected graphs; the computer check of all cubic graphs up to 18 vertices.

## Status

- The proof, the programs and the Lean files were produced by Claude, an AI model made by Anthropic, at the request of the repository owner.
- **No human mathematician has reviewed this work yet.** The whole proof is checked in Lean with Mathlib (`queens_all`: every finite cubic graph is a queens graph), except the computer check of the graphs with at most 18 vertices, which enters the Lean proof as an explicit hypothesis (`BaseCase`) and is done by two independent programs. What most needs review: whether the Lean statements say what is intended (the definitions of attacking, three queens on a line, cubic graphs, and the hypothesis `BaseCase`), and the computer check itself. Corrections are welcome; please open an issue.
- A search on 23 December 2026 (web, arXiv, GitHub, Math Magic) found no earlier solution. That does not rule out unpublished or unindexed work.

## Contents

| Path | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The proof ([Chinese version](PROOF.zh.md)) |
| [`lean/`](lean/) | Lean 4 with Mathlib: [`Core.lean`](lean/Core.lean) (finite tables), [`Dual.lean`](lean/Dual.lean) (duality), [`Stress.lean`](lean/Stress.lean) (all or nothing, Theorem 2.4), [`Generic.lean`](lean/Generic.lean) (faithful ⇒ integer queens), [`LemmaA.lean`](lean/LemmaA.lean) (Lemma A), [`Main.lean`](lean/Main.lean) (Lemma A on the graph; three cycles ⇒ queens), [`LemmaB.lean`](lean/LemmaB.lean) (Lemma B, with `ColorB`, `KempeB`, `GoodB`), [`ThreeCyc.lean`](lean/ThreeCyc.lean) (three-cycle lemma and Theorem 1, with `Cyc`, `Moore`, `Girth`, `TwoCyc`), [`GlueTri.lean`](lean/GlueTri.lean) and the other `Glue*.lean` files (gluing lemmas L1–L6), [`IndFinal.lean`](lean/IndFinal.lean) (the main theorem `queens_all`) with [`IndMain.lean`](lean/IndMain.lean) (Theorem 2), the other `Ind*.lean` files (the induction), [`D4.lean`](lean/D4.lean) (colour symmetry) and [`Cert.lean`](lean/Cert.lean) (certificates for the small exceptional blocks), [`Count.lean`](lean/Count.lean) (an earlier list version of the counting) |
| [`verify/cert_modp.cpp`](verify/cert_modp.cpp) | Method 1 for graphs up to 18 vertices: finds a colouring and certifies it modulo a prime |
| [`verify/exact_coords.py`](verify/exact_coords.py) | Method 2: exact rational arithmetic, integer coordinates, every pair checked |
| [`data/certs/`](data/certs/) | The colourings (`graph6` and colours), for 4 to 18 vertices; K₄ and K₃,₃ are absent, since they have no colouring satisfying (H) (their faithful colourings are in `construct/gadgets.py`) |
| [`data/coords/`](data/coords/) | Integer coordinates of the queens for 6 to 18 vertices (gzip) |
| [`construct/theorem1.py`](construct/theorem1.py) | The construction for 3-connected graphs |
| [`construct/`](construct/) | Checks of Lemma A, the exceptional blocks, the gluing lemmas, and large graphs |
| [`images/`](images/) | Figures and the scripts that draw them |

## Checking it yourself

**Lean.** This needs [elan](https://github.com/leanprover/elan); `lake exe cache get` downloads Mathlib's prebuilt files (several GB). `Check.lean` prints the axioms the main theorems use.

```bash
cd lean && lake exe cache get && lake build && lake env lean Check.lean
```

**Graphs up to 18 vertices.** This needs [nauty](https://pallini.di.uniroma1.it/) (`geng`).

```bash
cd verify && g++ -O2 -std=c++17 -o cert_modp cert_modp.cpp
nauty-geng -qc -d3 -D3 16 | ./cert_modp > certs_16.txt
python3 exact_coords.py certs_16.txt
```

**Construction and lemmas.** This needs `networkx`; `big_check.py` also needs `python-flint`.

```bash
cd construct
python3 lemA_construct.py
python3 gadgets.py
python3 test_lemmas2.py 1 30
python3 test_ladder_side.py 1 40
python3 theorem1.py 1 25
python3 big_check.py 1 500
```

## License

[Apache-2.0](LICENSE).
