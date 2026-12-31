# Quartic Atom Census Verifiers and Archived Run Logs

This directory contains C++20 verification programs and archived run outputs supporting the empirical checks of Conjecture 1.5 (even-order quartic atoms) and the prescribed-unmatched-vertex property of Lemma 6.2 (odd-order quartic atoms) reported in Section 6.4 of the manuscript, together with companion exploratory programs. No theorem or proof in the manuscript depends on these computations.

## Scope and exhaustiveness

- **Exhaustive through order 12 (independently corroborated).** Using the `nauty` graph generator (`geng`), we enumerated all simple 4-regular graphs through order `n = 12` and filtered for quartic atoms (every proper cut of size at least 6). The counts up to isomorphism are:
  - Even orders `n <= 12`: `1,409` atoms (`n=6`: 1, `n=8`: 5, `n=10`: 49, `n=12`: 1,354).
  - Odd orders `n <= 12`: `244` atoms (`n=5`: 1, `n=7`: 2, `n=9`: 14, `n=11`: 227).
  - Combined `n <= 12`: `1,653` atoms, matching the published census in Bhattacharjee (Table 3). Every atom passed its test with zero counterexamples.
- **Larger orders from our own `geng` runs (`n = 13, 14, 15` and bipartite `n = 16`).** For `n >= 13`, the atom counts come solely from our own `geng` runs and have not been cross-checked against an independent published census:
  - Even order `n = 14`: `81,305` atoms generated (`82,714` total even atoms for `n <= 14`), all `81,305` passing Conjecture 1.5 (`ex_fail = 0`).
  - Odd order `n = 13`: `9,722` atoms generated, all passing Lemma 6.2 at every vertex (`weak_fail = 0`, `strong_fail = 0`).
  - Odd order `n = 15`: `755,643` atoms generated across 48 `geng` shards (`logs/odd15_shards/shard_0.out` through `shard_47.out`), all passing Lemma 6.2 at every vertex (`weak_fail = 0`, `strong_fail = 0`).
  - Total odd atoms across `n <= 15`: `765,609` (`244` for `n <= 11`, plus `9,722` for `n = 13`, plus `755,643` for `n = 15`), all passing at every vertex.
  - Bipartite even order `n = 16`: `123` atoms in `logs/bip16.out`, all passing Conjecture 1.5 (`ex_fail = 0`).
- **Additional larger and structured instances.** The file `logs/gate1_adv.log` records runs on `36` structured even-order graphs up to `n = 216`, `100` random even-order atoms of orders `16` to `40`, and the `600`-vertex 120-cell logged separately (confirming both that Conjecture 1.5 holds and that the uniform `1/4`-hull property fails on even circuit squares `C_{2k}^2` starting at `C_{10}^2`, as proved in Proposition 6.4). Note that the additional `1,952` bipartite order-`18` instances mentioned alongside the `123` archived order-`16` bipartite atoms in the manuscript are author-reported without an archived log file here, and combined totals across census and structured runs count test instances (some structured examples repeat census graphs). On `33` additional odd-order instances up to order `225` in `logs/gate1_adv.log`, every tested vertex passed: all vertices were tested on `22` instances and `15` vertices on each of the other `11`. One internal working instance label in `logs/gate1_adv.log` was normalized to `L_Pet_9Tri_1K33v_48_variant` for public release while preserving all graph sizes, counts, and outcomes verbatim.

## Log legend

- **`CONJ 2.2*` in `logs/gate1_adv.log` (lines 1–3):** Historical working label referring to the uniform `1/4`-marginal question disproved in Proposition 6.4 (starting at `C_{10}^2`, `UNIF=False`), which is distinct from the existence test of Conjecture 1.5 (`EX=True` / `ex_fail=0`).
- **`unif_unc` in `logs/even_n14.out`:** The `56` unresolved entries concern the same uniform `1/4`-marginal convex-hull check, not Conjecture 1.5 (`ex_fail=0` across all `81,305` order-`14` atoms).

## Summary of archived census counts

| Parity & order | 4-regular graphs scanned | Quartic atoms | Passed | Failed | Log file(s) |
|---|---:|---:|---:|---:|---|
| Even `n = 6` | 1 | 1 | 1 | 0 | `logs/even_n6.out` |
| Even `n = 8` | 6 | 5 | 5 | 0 | `logs/even_n8.out` |
| Even `n = 10` | 59 | 49 | 49 | 0 | `logs/even_n10.out` |
| Even `n = 12` | 1,544 | 1,354 | 1,354 | 0 | `logs/even_n12.out` |
| **Even `n <= 12` subtotal** | **1,610** | **1,409** | **1,409** | **0** | matches published census |
| Even `n = 14` | 88,168 | 81,305 | 81,305 | 0 | `logs/even_n14.out` |
| **Even `n <= 14` total** | **89,778** | **82,714** | **82,714** | **0** | `logs/even_n*.out` |
| Bipartite even `n = 16` | 123 | 123 | 123 | 0 | `logs/bip16.out` |
| Odd `n = 5` | 1 | 1 | 1 | 0 | `logs/odd_n5.out` |
| Odd `n = 7` | 2 | 2 | 2 | 0 | `logs/odd_n7.out` |
| Odd `n = 9` | 16 | 14 | 14 | 0 | `logs/odd_n9.out` |
| Odd `n = 11` | 265 | 227 | 227 | 0 | `logs/odd_n11.out` |
| **Odd `n <= 11` subtotal** | **284** | **244** | **244** | **0** | matches published census |
| Odd `n = 13` | 10,778 | 9,722 | 9,722 | 0 | `logs/odd_n13.out` |
| Odd `n = 15` (48 shards) | 805,491 | 755,643 | 755,643 | 0 | `logs/odd15_shards/shard_*.out` |
| **Odd `n <= 15` total** | **816,553** | **765,609** | **765,609** | **0** | `logs/odd_n*.out`, `logs/odd15_shards/` |

## Programs in this directory

All census binaries expect simple 4-regular `graph6` records on `stdin` of the parity indicated below.

- `gate1_even_exhaust.cpp`: Reads simple even-order 4-regular `graph6` records on `stdin` with `n <= 14` (`m = 2n <= 28 < 32`, 32-bit edge masks; rejects `n > 14`, odd `n`, non-quartic inputs, or `m >= 32`), filters for quartic atoms, enumerates perfect matchings whose complement is 3-edge-connected (Conjecture 1.5), and checks whether `1/4` lies in the convex hull of those matchings.
- `gate1_even_exhaust64.cpp`: 64-bit edge-mask version required for even orders `16 <= n <= 30` (`32 <= m <= 60`, up to 64 edges), including the bipartite `n = 16` run.
- `gate1_odd_exhaust.cpp`: Reads simple odd-order 4-regular `graph6` records on `stdin` (`n <= 30`), filters for odd-order quartic atoms, and verifies whether `H - M` is 3-edge-connected for some near-perfect matching `M` leaving `v` unmatched (Lemma 6.2). Pass second argument `1` (`./gate1_odd_exhaust <threads> 1`) to test every vertex `v`.
- `count_2factors.cpp`: Counts 2-factors in `atoms_n<n>.g6` files from a given directory (plus `C_{12}^2` and `L(Petersen)`).
- `lemma1_exact.hpp`, `lemma1_sep.cpp`: Standalone exact separation helper for rooted component-partition ratios.
- `gate2_hub_lemma_h.cpp`, `gate2_fix_prism_and_long.cpp`, `gate2_prism_fast.cpp`: Optional exploratory source harnesses (unrelated exploratory stdout logs are omitted from `logs/`).

## Building and running

Requires a C++20 compiler (`g++` or `clang++`) and, to regenerate `graph6` streams, `geng` from [nauty](https://pallini.di.uniroma1.it/).

### Compile the census verifiers

```sh
g++ -O2 -std=c++20 -pthread gate1_even_exhaust.cpp -o gate1_even_exhaust
g++ -O2 -std=c++20 -pthread gate1_even_exhaust64.cpp -o gate1_even_exhaust64
g++ -O2 -std=c++20 -pthread gate1_odd_exhaust.cpp -o gate1_odd_exhaust
```

### Reproduce even-order checks (`n = 6, 8, 10, 12, 14`)

Pass the desired thread count as `argv[1]` (for example `8`):

```sh
for n in 6 8 10 12 14; do
  m=$((2 * n))
  geng -c -d4 -D4 "$n" "$m:$m" -q | ./gate1_even_exhaust 8
done
```

For even orders `16 <= n <= 30` (for example bipartite atoms of order `n = 16`, which have `m = 32` edges), use the 64-bit mask binary `gate1_even_exhaust64`:

```sh
geng -cb -d4 -D4 16 32:32 -q | ./gate1_even_exhaust64 8
```

### Reproduce odd-order checks (`n = 5, 7, 9, 11, 13, 15`)

Pass thread count as `argv[1]` and `1` as `argv[2]` (required to check every vertex `v`):

```sh
for n in 5 7 9 11 13; do
  m=$((2 * n))
  geng -c -d4 -D4 "$n" "$m:$m" -q | ./gate1_odd_exhaust 8 1
done
```

For `n = 15`, `geng` supports splitting across `K` disjoint shards (`res/mod`):

```sh
for r in $(seq 0 47); do
  geng -c -d4 -D4 15 30:30 "$r/48" -q | ./gate1_odd_exhaust 8 1 > "shard_${r}.out"
done
```

### Optional exploratory programs

```sh
g++ -O2 -std=c++20 count_2factors.cpp -o count_2factors
./count_2factors path/to/g6_dir

g++ -O2 -std=c++20 -pthread gate2_hub_lemma_h.cpp -o gate2_hub_lemma_h
./gate2_hub_lemma_h gate2_hub_results.csv 8

g++ -O2 -std=c++20 -fPIC -shared lemma1_sep.cpp -o liblemma1_sep.so
```
