# Exact-Rational Switching-Law Verifier

`verify_switching_law.cpp` is a standalone, clean-room C++17 verifier for the cubic switching law, block condition `(R)`, and intermediate lemmas of Sections 7 through 10 and Appendix A of the manuscript. Every inequality, probability distribution, pattern frequency, and Kruskal primal-dual certificate is evaluated in exact 128-bit integer rational arithmetic (`__int128`) at both the base target `w = 8/9` and the strict target `w_* = 8/9 - 1/23040 = 20479/23040`. No theorem or proof in the manuscript depends on these computations.

## What is verified

1. **Three-edge-cut block decomposition (Section 7.1):** Enumerates all proper 3-edge cuts, confirms laminarity of shores avoiding the root `rho`, constructs the capped blocks `B`, and checks 3-vertex-connectivity and disjoint edge ownership `E(G) = bigsqcup_B E(H_B)`.
2. **Prescribed 2-factors and square merges (Section 8, Lemmas 8.2 and 8.3, Corollary 8.4):** Implements the recursive 4-port construction of Lemma 8.2 and top-down alternating-square merges avoiding the designated vertex `o`, confirming that each block factor and the spliced global factor omit the prescribed edge, meet every 3- and 4-edge cut, and avoid alternating squares off `o`.
3. **Global and block-local switching law (Sections 7.3 and 7.4, Table 1, Lemma 7.3):** Enumerates the binary cycle space exactly, checks every Table 1 pattern frequency against `2^(j-k)` (connected exterior) or `1/512` (disconnected exterior), verifies edge marginals `<= 21/32`, checks incoming trace uniformity on every child block (Lemma 7.3), and confirms exact rational equality between the projected global law and the block-local law.
4. **Dual-tier exact partition verification (Sections 7, 9, 10, Appendix A):**
   - **Exhaustive connected partitions (`n_B <= 12`):** Verifies Lemma 7.1 (Cap identity), Lemma 9.1 (Simultaneous reductions), Lemmas 9.2 to 9.4 (trail gains, heavy-visit loss, degree-4 returns), Proposition 10.1 (group credit at `w` and `w_*`), Lemma 10.2 (root `p >= 3` slack `>= 125/256`), Lemma 10.3 (inherited switch bound across all 4 traces), the child cap-group target `g(Gamma) >= 2*gamma`, and block condition `(R)`.
   - **Exact rational Kruskal primal-dual certificates (all `n_B <= 20`):** Certifies `Pr(e in A) + 2 * bar(y)_e <= w_*` in exact `__int128` arithmetic via quantized convex combinations of Kruskal completions, proving `L_A(P) <= w_* |delta_H P|` simultaneously over all connected partitions (plus all 5 extreme incoming trace distributions `q_inh in {0, (6/25) e_tau}` for adversarial child-block certification).

## Building and running

Requires a C++17 compiler (`g++` or `clang++`) with `__int128` support and, for full `graph6` sweeps, `geng` from [nauty](https://pallini.di.uniroma1.it/).

### Compile

```sh
g++ -O2 -std=c++17 verify_switching_law.cpp -o verify_switching_law
```

### Fast smoke test (< 2 seconds)

Tests `K_2^(3)`, `K_4`, `K_{3,3}`, `Prism_3`, Petersen, `K_4 + Petersen` (both shores rooted), Flower snark `J_3`, and Blanusa snark 1 at both `w = 8/9` and `w_* = 20479/23040`:

```sh
./verify_switching_law --smoke
```

### Full hostile and Table 1 coverage suites (40 families)

```sh
./verify_switching_law --all
```

Individual suites can also be run with `--hostile` (38 named families) and `--extra-rows` (dedicated Table 1 rows `(10,0)` connected and `(10,1)`).

### Reproduce the `n <= 18` cubic sweep

Syntax for `graph6` streams on `stdin`:

```sh
./verify_switching_law --g6 [n [exhaustive_max_n [all_roots:0/1 [all_omits:0/1 [nonham_stress:0/1]]]]]
```

Reproduce the `33,715` simple 3-edge-connected cubic graphs on `4 <= n <= 18` vertices (with exhaustive connected-partition checks on selected blocks of order at most `12`, all roots and omissions through `n = 10`, all roots through `n = 16`, and default root/omission exact certificate checks at `n = 18`):

```sh
# Exhaustive partitions + all roots + all omits + non-Hamiltonian adversarial child stress (n = 4..10)
for n in 4 6 8 10; do
  geng -d3 -D3 -c "$n" -q | ./verify_switching_law --g6 "$n" 12 1 1 1
done

# n = 12, 14 (all roots, exhaustive partitions on blocks <= 12, non-Hamiltonian adversarial child stress)
for n in 12 14; do
  geng -d3 -D3 -c "$n" -q | ./verify_switching_law --g6 "$n" 12 1 0 1
done

# n = 16 (non-Hamiltonian adversarial child stress + exhaustive blocks <= 12, and all 16 roots)
geng -d3 -D3 -c 16 -q | ./verify_switching_law --g6 16 12 0 0 1
geng -d3 -D3 -c 16 -q | ./verify_switching_law --g6 16 0 1 0 0

# n = 18 (all 30,468 3-edge-connected cubic graphs, optionally sharded with res/mod)
for r in 0 1 2 3; do
  geng -d3 -D3 -c 18 "$r/4" -q | ./verify_switching_law --g6 18 0 0 0 0
done
```

## Summary of the `n <= 18` and 40-family exact run

The author reports exact certificate checks across `33,715` simple 3-edge-connected cubic graphs through order `18` (out of `45,982` connected cubic graphs), with exhaustive connected-partition checks on selected blocks of order at most `12`, plus `40` separate hostile/snark/glued/Table-1 families, recording **0 violations**:

- **Total instances certified:** `86,204` rooted instances `(G, rho, e^*)`, `251,193` block instances (`164,989` child blocks), and `259,778` exact rational Kruskal primal-dual certificates (`251,193` block certificates plus `8,585` adversarial child certificates across all 5 extreme incoming trace distributions).
- **Exhaustive partitions checked:** `27,985,293` connected partitions in exact `__int128` arithmetic (`4,414,429` child partitions), verifying Lemmas 7.1, 7.3, 8.2, 8.3, 9.1 to 9.4, Proposition 10.1, Lemmas 10.2 and 10.3, and the child cap-group target.
- **Table 1 coverage:** All `14/14` rows of Table 1 were exercised and verified as both root blocks and adversarial child blocks.

### Tightest exact rational slacks observed

| Inequality / Lemma | Manuscript Bound | Tightest Observed Exact Value | Tightest Witness |
|---|---:|---:|---|
| Proposition 10.1 (`g(R) - 14/25` at `w = 8/9`) | `>= 0` | `1/2000` (`0.000500`) | Pure hexagon group (`n = 12`, `p = 12, q = 2`; matches Section 10.1) |
| Proposition 10.1 (`g_*(R) - 14/25` at `w_*`) | `>= 0` | `0` (exact tight) | Pure hexagon group (`n = 12`, `p = 12, q = 2`; matches Appendix A) |
| Child block `(R)` slack at `w = 8/9` (glued graphs) | `>= 0` | `31/384` (`0.080729`) | `K_4` child block with Hamiltonian parent (`p = 4, m = 6`; matches Section 10.3) |
| Child block `(R)` slack at `w = 8/9` (adversarial ancestor) | `>= 0` | `13/384` (`0.033854`) | `K_4` child block under extreme trace `q_inh = 6/25` (`259/7680` at `w_*`) |
| Lemma 9.1 (`C(J)` bound) & Lemma 10.3 (inherited switch) | `>= 0` | `0` (exact tight) | Achieved on `K_4` (Lemma 9.1) and child Petersen pentagon (Lemma 10.3) |
| Edge marginal `Pr(e in A)` | `<= 21/32` | `21/32` (`0.656250`) | Active `(5,0)` pentagon or `3/50` inherited cap circuit |
| Max root ratio `L_A(P) / card(delta P)` | `<= w_*` | `82181/98304` (`0.835988`) | `Prism_10` (`n = 20`) |
| Max child interior ratio `E[l_in] / card(delta_in P)` | `<= w_*` | `337/384` (`0.877604`) | Adversarial `K_4` child block (`10699/12288` on adversarial Petersen) |
