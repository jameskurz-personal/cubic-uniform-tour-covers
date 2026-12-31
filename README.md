# Random Even Subgraphs and the Four-Thirds Conjecture for 2/3-Uniform Points

Suppose you plan delivery routes across a network where three roads meet at every junction and closing any two roads still leaves the network connected. You want a mix of round trips, each visiting every junction, that uses no road more than a small fixed fraction of the time on average, no matter what nonnegative prices each road later receives. A classic open question in combinatorial optimization, going back to Sebő, Benchetrit, and Stehlík (2014) and formulated as a conjecture by Haddadan, Newman, and Ravi, asks whether every such network admits a mix of tours using each road at most **8/9** times on average. Equivalently, does the long-standing **4/3 conjecture** for the Traveling Salesman Problem hold at every **2/3-uniform point** of the subtour polytope?

This paper proves that it does. Every simple 3-edge-connected cubic graph admits a probability distribution over tours (with each edge used 0, 1, or 2 times) whose average usage on every edge is at most **8/9**, and can be padded to **8/9** exactly without raising any multiplicity above 2. This removes the bipartiteness and laminar-cut restrictions of our [earlier cubic tour-cover paper](https://github.com/jameskurz-personal/uniform-tour-covers) (which reached 14/15, and 8/9 on bipartite graphs, under the hypothesis that nontrivial 4-edge cuts are laminar after splitting along nontrivial 3-edge cuts) and improves on the best prior unrestricted bounds of 18/19 (Haddadan, Newman, and Ravi) and 17/18 (Haddadan and Newman).

The proof starts from a two-line randomized procedure: pick a uniformly random subset of edges in which every junction has even degree, then connect its separate pieces by doubling a cheapest spanning tree between them for the given nonnegative prices (and convex separation then converts that cost bound into one common tour distribution working simultaneously for all prices). On any simple 3-edge-connected cubic graph of order `n`, that two-line rule alone already has expected cost at most `11/8 - 3/(4n)` times the cost of the `2/3`-uniform point, a ratio below **11/8** (`1.375`). Applied to the next major family in TSP rounding, half-integral points of order `n >= 5` whose only tight cuts are single junctions (quartic atoms), the exact same two lines give **`11/8 - 5/(8n)`** for both even and odd vertex counts, improving on earlier bounds of `31/21` (`1.4762`), `1.4671`, `187/128` (`1.4609`), and `5841/4000` (`1.46025`). For half-integral `s`-`t` paths of order `n >= 6` whose endpoint identification gives a quartic atom, the starting draw is instead a uniform `{s,t}`-join, an edge set whose odd-degree vertices are exactly `s` and `t`. The limit `11/8` is asymptotically sharp for uniform even sampling followed by doubled completion. To reach `4/3` (edge load `8/9`) on cubic graphs, we replace the uniform draw by a modified law that mixes in a structured 2-factor and toggles selected short circuits, then completes the pieces across three-edge cuts separately.

[Read the manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean 4.37.0 modules](lean/) · [Citation metadata](CITATION.cff)

## How the construction works

In any connected graph, the edge subsets with even degree at every vertex form a linear space over the two-element field (the binary cycle space). Drawing one uniformly at random takes polynomial time: flip an independent fair coin on every edge outside a spanning tree, then set the tree edges uniquely to restore even degrees. Contracting the connected pieces of this draw and doubling a minimum spanning tree turns any even subgraph into a valid tour whose edge multiplicities stay in `{0, 1, 2}`.

Two ingredients drive the results:

1. **The `11/8` uniform baseline.** By a partition test based on Kruskal's algorithm and convex separation, bounding the expected tour cost (and passing to one common distribution for all prices) reduces to bounding the expected number of nonempty components of a uniform even subgraph in every quotient of the graph. Vertex-splitting reductions and parity-coset comparisons establish exact component bounds in both cubic and quartic-atom settings, giving `11/8 - 3/(4n)` on simple 3-edge-connected cubic graphs, `11/8 - 5/(8n)` on half-integral degree-cut points of order `n >= 5`, and, starting from a uniform `{s,t}`-join, `11/8 - 5/(8(n-1))` on half-integral `s`-`t` paths of order `n >= 6` whose endpoint identification gives a quartic atom.
2. **Crossing from `11/8` to `4/3` on cubic graphs.** Prisms and squares of cycles show that uniform even sampling followed by doubled completion cannot have a limiting ratio below `11/8`. For cubic graphs, we decompose along proper three-edge cuts into capped blocks, construct a prescribed 2-factor in each block, mix that factor with a uniform even subgraph, and apply local toggle rules to short circuits of the factor before completing each block separately. A strict slack margin of `1/23040` below `8/9` (ratio `4/3 - 1/15360`) also supports a Las Vegas multiplicative-weights algorithm that certifies a simultaneous `8/9` tour list in expected polynomial time.

## Main results

- **8/9-uniform tour covers for all 3-edge-connected cubic graphs (Theorem 1.1).** Every simple 3-edge-connected cubic graph `G` admits a random tour `W` with `W_e in {0, 1, 2}` and `E[W_e] <= 8/9` simultaneously on every edge `e` (equivalently, `4/3 * x` lies in the tour polytope for every `2/3`-uniform point `x` of the subtour polytope). Unused edges can be padded to give exact equality `E[W_e] = 8/9` while keeping all multiplicities in `{0, 1, 2}`. Appendix A proves the strict target `w_* = 8/9 - 1/23040` (ratio `4/3 - 1/15360`) and gives an exact Las Vegas simultaneous sampler.
- **Cubic uniform baseline and prescribed odd vertices (Theorem 3.1, Corollary 3.5).** On any simple 3-edge-connected cubic graph of order `n`, a uniform even subgraph plus doubled minimum spanning tree has expected ratio at most `11/8 - 3/(4n)` (edge load `11/12 - 1/(2n)`). Corollary 3.5 extends the `11/12 - 1/(2n)` edge-load bound to every even subset `T` of prescribed odd-degree vertices (stated as an edge-load bound rather than an integrality gap).
- **Half-integral degree-cut points (Theorem 1.2).** For every `n >= 5` (even or odd) and every half-integral subtour point `x` whose only tight cuts are vertex degree cuts, the uniform even-subgraph experiment returns a tour of expected cost at most `(11/8 - 5/(8n)) c . x` in polynomial time, and there is a simultaneous tour law with `E[W_e] <= (11/8 - 5/(8n)) x_e` on every edge.
- **Half-integral `s`-`t` paths (Theorem 1.3).** For every `n >= 6` and every half-integral point `x` of the `s`-`t` path relaxation with `x(delta(X)) >= 3` for all `X subset V \ {s, t}` of size `2 <= |X| <= n - 3`, there is a random `s`-`t` tour, built from a uniform `{s,t}`-join and a doubled tree, with multiplicities at most `2` and `E[W_e] <= (11/8 - 5/(8(n-1))) x_e` on every edge.
- **Asymptotic sharpness of `11/8` for uniform even sampling (Proposition 1.4).** On prisms `C_k □ K_2` (`k >= 3`) and circuit squares `C_n^2` (`n >= 7`), every doubled completion of a uniformly random even subgraph has average edge load at least `11/12 - 2/(3k) - 2^(-k)/3` and `11/16 - 1/n`, respectively. Divided by `2/3` and `1/2`, these lower bounds tend to `11/8`, matching the upper bounds of Theorems 3.1 and 1.2 in the limit.
- **Reduction to 4/3 for optimal degree-cut points (Conjecture 1.5, Proposition 1.6, Proposition 6.4).** If every quartic atom of even order contains a perfect matching whose complement is 3-edge-connected (Conjecture 1.5), then every optimal half-integral degree-cut point, of even or odd order, admits a Hamiltonian cycle of cost at most `4/3` times the subtour LP optimum. (In the [companion paper on general half-integral subtour points](https://github.com/jameskurz-personal/half-integral-cycle-space-tsp), even the weaker bridgeless-complement matching conjecture, Conjecture 6.8, implies an edgewise `10/7` tour bound at every half-integral point, optimal or not, in Theorem 1.7.) Proposition 6.4 is the even-order case of a result of Wu and Peng (their Proposition 1.6(iv)), proved by a specialization of their two-gap argument: for every even square `C_{2k}^2` (`k >= 5`), no distribution over such matchings hits every edge with probability `1/4`, explaining why Proposition 1.6 targets a single matching at an optimal point.

## Scope and verification boundaries

- **Manuscript scope.** Theorem 1.1 bounds `E[c . W]` against `(4/3) c . x` at `x = (2/3) 1_E`, which gives the `4/3` integrality gap for metrics minimized over the subtour polytope at `x`; it is not a `4/3`-approximation for arbitrary costs where the relaxation optimum lies elsewhere. Theorem 1.2 applies to half-integral degree-cut points only and does not address half-integral points with nontrivial tight cuts. Better constants are already known on special subclasses (for example, unit costs and Hamiltonian cubic graphs, summarized in Section 1.4).
- **Lean 4.37.0 formalization.** Theorem 1.1's local block-switching proof (Sections 8 to 10) remains manuscript-only and does not yet have a complete end-to-end Lean formalization, though the author reports exact certificate checks of its switching law in exact rational arithmetic (`__int128`) across `33,715` simple 3-edge-connected cubic graphs through order `18`, with exhaustive connected-partition checks on selected blocks of order at most `12` ([`verifiers/switching_law/`](verifiers/switching_law/)). Alongside that check, the unified Lean 4.37.0 library over Mathlib `v4.37.0` ([`lean/`](lean/), `40,717` lines across `25` `module`-headed files, `245` declarations audited in [`lean/Audit.lean`](lean/Audit.lean) under standard axioms `[propext, Classical.choice, Quot.sound]` only, with zero `sorry`, zero `admit`, and zero `native_decide`) formally proves:
  - **Graph-level tour-cover and cost bounds of Theorem 3.1 (`CubicTSP/CubicC0*.lean`, `C0FourCut.lean`, `C0ShortCycle.lean`, `C0LongGirth.lean`):** unconditional proofs of Lemma 3.2 (`CubicTSP.Challenge.cubic_C0` / `Target_CubicC0`) and the graph-level tour-cover and cost bounds of Theorem 3.1 (`CubicTSP.Challenge.cubic_eleven_eighths` / `Target_CubicElevenEighths`, edge load `11/12 - 1/(2n)` and cost ratio `11/8 - 3/(4n)` for every 3-edge-connected cubic graph), built on labelled multigraph cycle space, Kruskal completion and Hahn-Banach separation, the Blackboard Cap Identity, cubic vertex-splitting expansion, base cases, 3-cut splicing, proper 4-edge-cut capping, pure-kernel short-cycle deletion for `k = 4..8`, and girth `>= 9` reciprocal-length charging;
  - **Graph-level tour-cover and cost bounds of Theorem 1.2 (`SmallBaseCasesAndK23.lean`, `EdgeDeletionAndSplice.lean`, `QuarticAtomC.lean`, `QuarticExpansionAndTheorem2.lean`, `CosetBridge.lean`):** unconditional proofs of Lemma 4.5 (`quartic_atom_C_bound`), the quotient bound in the proof of Theorem 4.1 after Lemma 4.7 (`quartic_quotient_C_bound`), Theorem 4.1 (`quartic_atom_uniform_partition_bound`), and the graph-level tour-cover and cost bounds of Theorem 1.2 (`CubicTSP.Challenge.quartic_eleven_eighths` / `Target_QuarticElevenEighths` and `quartic_atom_tour_cover_weight_bound`, giving simultaneous edge load `11/16 - 5/(16n)` and cost ratio `11/8 - 5/(8n)` for every finite simple quartic atom of order `n >= 5`), built on the `K_5 - e` base case, `K_{2,3}`-to-triangle replacement (`K23_vs_triangle_pointwise`, `K23_vs_triangle_excess`), cycle-space edge deletion (`edge_deletion_C_bound`), the smoothing lemma, Lovasz splitting-off preserving 4-edge cuts (`lovasz_splitting_off`), and heavy-vertex expansion;
  - **Asymptotic sharpness and the Wu-Peng parity obstruction (`UniformSharpness.lean`):** Proposition 1.4 lower bounds tending to `11/8` on prisms `C_k □ K_2` (`k >= 3`) and circuit squares `C_n^2` (`n >= 7`), plus Proposition 6.4 proving that no distribution over good perfect matchings on `C_{2k}^2` (`k >= 5`, including `C_{10}^2`) hits every edge with probability `1/4`;
  - **Exact `8/9` padding and matching-complement reduction components (`MatchingComplementReduction.lean`):** Section 1.1 exact multiplicity-2 unused-edge padding to `8/9`, plus the even-order lift given vertex potentials, a matching, and a complement cover, and the odd-order root-slack inequality used in Proposition 1.6;
  - **Three-edge-cut decomposition and block-gluing interface (`BlockGluing.lean`):** Section 7 three-edge-cut decomposition trees, exact cut-parity gluing, the tree-cut cap identity, Hahn-Banach Kruskal completion, and the full inductive block-gluing interface theorem instantiated at both `w = 8/9` and strict `w_* = 8/9 - 1/23040`;
  - **Coset domination, path transfer, exact rational budget ledger, and Las Vegas MWU (`FourTerminalCoset.lean`, `SubcubicAllT.lean`, `PathTransferAndCapIdentity.lean`, `PottsAndExactRationalLedger.lean`):** four-terminal and all-even-`T` subcubic parity-coset domination, Potts domination for every nonnegative integer `q`, merged-root path transfer (Lemma 5.1, used in Theorem 1.3), the complete exact rational budget ledger over `Q` at `8/9` and `8/9 - 1/23040`, and the real-valued Las Vegas multiplicative-weights simultaneous bound.
- **Empirical checks on Conjecture 1.5.** Section 6.4 reports `nauty`-based checks of Conjecture 1.5 (even orders) and of the prescribed unmatched vertex property of Lemma 6.2 (odd orders). They are exhaustive through order `12`: `1,409` even and `244` odd isomorphism classes, matching Bhattacharjee's published census. For larger orders the counts come from the author's own runs: `81,305` even atoms of order `14` (`82,714` total for `n <= 14`), `123` bipartite atoms of order `16` (archived) and `1,952` further author-reported order-`18` bipartite instances (without an archived log here), `36` structured even-order graphs up to `n = 216`, `100` random even-order atoms of orders `16` to `40`, and the `600`-vertex 120-cell logged separately (`84,926` even-order test instances in all, with some structured examples repeating census graphs). For odd orders, Lemma 6.2 held at every vertex of all `765,609` atoms through order `15` (`244` for `n <= 11`, plus `765,365` of orders `13` and `15`). On `33` additional odd-order instances up to order `225`, every tested vertex passed: all vertices were tested on `22` instances and `15` vertices on each of the other `11` (`765,642` odd-order test instances in all). No counterexample was found. [`verifiers/atom_census/`](verifiers/atom_census/) contains C++ source for both tests on graphs with at most `30` vertices together with archived run logs in [`verifiers/atom_census/logs/`](verifiers/atom_census/logs/) covering the `82,714` even-order (`n <= 14`) and `765,609` odd-order (`n <= 15`) censuses, the `123` order-`16` bipartite atoms, and the structured, random, and `600`-vertex summary log. No proof in the paper relies on these computations.

## Building and verifying locally

### Build the manuscript

With [Tectonic](https://tectonic-typesetting.github.io/):

```sh
tectonic main.tex
```

With TeX Live (`pdflatex` and `bibtex`):

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

### Build and audit the Lean 4.37.0 library

Requires [elan](https://github.com/leanprover/elan) (pinned to `leanprover/lean4:v4.37.0` and Mathlib `v4.37.0`):

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

### Run static hygiene checks

```sh
bash scripts/verify_opsec_and_hygiene.sh
```

## Repository layout

| Path | Contents |
|---|---|
| `main.tex`, `sections/`, `references.bib`, `main.pdf` | Complete 50-page manuscript, TikZ figures, bibliography, and compiled PDF |
| `lean/` | Unified Lean 4.37.0 library (`CubicTSP`, `Challenge`, `Audit`; `40,717` lines across `25` files, `245` audited declarations) proving the graph-level tour-cover and cost bounds of Theorems 3.1 and 1.2 (plus Lemma 3.2, Lemma 4.5, and Theorem 4.1), asymptotic `11/8` sharpness and the `C_{2k}^2` obstruction, exact `8/9` padding and the even-order lift and odd-order root-slack inequality used in Proposition 1.6, Section 7 block gluing, coset domination, merged-root path transfer, exact `Q` budget ledger, and Las Vegas MWU bound |
| `palomar/` | Metadata template (`formalization.yaml`) for Palomar Registry submission |
| `verifiers/switching_law/` | Independent clean-room exact rational (`__int128`) C++ verifier for Theorem 1.1's switching law |
| `verifiers/atom_census/` | C++ source and archived run logs for the Section 6.4 quartic atom checks (`n <= 30`) |
| `scripts/` | Automated static hygiene, citation integrity, and Lean source checks |
| `.github/workflows/ci.yml` | Continuous integration for LaTeX compilation, Lean 4.37.0 builds, and axiom audits |

## Related papers

This repository is part of **Program VI (Half-Integral TSP, 2ECSS & Subtour Rounding)** ([`program-tsp-2ecss`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-tsp-2ecss)) in the [independent mathematics research portfolio](https://github.com/jameskurz-personal/jameskurz-personal).

| Paper | Focus | Repository | Zenodo DOI |
|---|---|---|---|
| *Cycle-Space Couplings, Four-Cut Decompositions, and the Ten-Sevenths Barrier in Half-Integral TSP* | Half-integral TSP bounds of `1041/719` in general, `10/7` for planar supports, `7/5` for bipartite atoms, and conditional `10/7` from the bridgeless matching conjecture | [`half-integral-cycle-space-tsp`](https://github.com/jameskurz-personal/half-integral-cycle-space-tsp) | Preprint |
| *Uniform Tour Covers of Cubic Graphs and Laminar Four-Edge Cuts* | Deterministic `14/15` and bipartite `8/9` covers under laminar 4-edge cuts, NP-hardness, and Wagner obstruction | [`uniform-tour-covers`](https://github.com/jameskurz-personal/uniform-tour-covers) | [10.5281/zenodo.25736463](https://doi.org/10.5281/zenodo.25736463) |
| *Half-Integral Points of the Subtour Polytope: Rounding, Nested Minimum Cuts, and the Four-Thirds Conjecture* | Randomized rounding below `3/2` and `4/3` across nested half-integral families | [`half-integral-tsp`](https://github.com/jameskurz-personal/half-integral-tsp) | [10.5281/zenodo.25736459](https://doi.org/10.5281/zenodo.25736459) |
| *Below Three-Halves for Half-Integral Weighted 2-Edge-Connected Spanning Subgraphs* | Deterministic `126/85` rounding for weighted half-integral 2ECSS with Lean 4 proofs | [`half-integral-2ecss`](https://github.com/jameskurz-personal/half-integral-2ecss) | [10.5281/zenodo.25736458](https://doi.org/10.5281/zenodo.25736458) |
| *Explicit Rounding for Metric TSP on Subtour Points with a Cut Gap* | Direct deterministic rounding below `3/2` at arbitrary cut nesting depth | [`gapped-subtour-rounding`](https://github.com/jameskurz-personal/gapped-subtour-rounding) | [10.5281/zenodo.25736461](https://doi.org/10.5281/zenodo.25736461) |

## About

**Authorship and AI disclosure.** James Kurz, Independent Researcher ([ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675), [james.kurz@gmail.com](mailto:james.kurz@gmail.com)), is the sole author and takes responsibility for the content. AI systems were used extensively under the author's direction to explore proof strategies, check casework and rational arithmetic, develop Lean 4 modules, and draft the text. Proof verification during preparation was carried out largely with the same kind of tools and with the Lean 4.37.0 kernel for the formalized components; the manuscript has not undergone external human peer review, and Theorem 1.1's local block-switching proof does not yet have a complete end-to-end formal proof. Corrections and feedback are welcome at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Lean 4 formalization files, C++ verifiers, verification scripts, and CI configuration are released under the [MIT License](LICENSE). The manuscript (`main.tex`, `sections/`, `references.bib`, `main.pdf`), figures, and documentation are released under [CC BY 4.0](LICENSE-PAPER.md). Citation metadata is provided in [CITATION.cff](CITATION.cff).
