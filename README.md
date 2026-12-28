# A counterexample to the target pebbling conjecture

William Lundberg · Independent Researcher, Sweden

[Hexagon v2](https://hexagonmath.org/2612.08613v2) · [Paper (PDF)](https://hexagonmath.org/pdf/2612.08613v2) · [Lean proof guide](docs/guide-to-the-lean-proofs.pdf)

This repository contains the Lean 4.36.0 formalization of the counterexample and its generalizations. The proof guide maps the paper’s 21 numbered results to 266 public theorems in 50 modules.

Version 2 adds a drawing of the 92-vertex graph (Figure 5) and clarifies the construction and delivery argument. The same [Lean proof release v1.0.0](https://github.com/wlundberg/target-pebbling-lean4/releases/tag/v1.0.0) covers both [version 1](https://hexagonmath.org/2612.08613v1) and version 2.

On a finite connected graph, a pebbling move removes two pebbles from a vertex and places one on a neighbor. The threshold for a target is the least number of pebbles that guarantees success from every initial placement. Herscovici, Hester, and Hurlbert conjectured that for each positive target size, some target concentrated on one vertex attains the largest threshold. The conjecture fails for two pebbles.

On a connected simple graph $G$ with **92 vertices, 493 edges and diameter 10**, every configuration of 2,159 pebbles can deliver two pebbles to any prescribed vertex. Yet from a configuration of 2,160 pebbles, with 240 at each of nine sources, no sequence of moves can place one pebble on each of two specified vertices $X$ and $Y$ simultaneously. For the split target $D=e_X+e_Y$, this gives

$$\pi_2(G) \le 2{,}159 < 2{,}161 \le \pi(G,D) \le \pi(G,2).$$

Here $\pi_2(G)$ is the largest threshold for a stack of two pebbles on one vertex, $\pi(G,D)$ is the threshold for $D$, and $\pi(G,2)$ is the largest threshold over all two-pebble targets.

## Main Results

The theorem [`GP.Game.refutation`](Proofs/PTarget.lean#L56) uses this graph to refute four unrestricted statements. The [original equality](https://arxiv.org/abs/0905.3949), the [fixed-demand bound](https://arxiv.org/abs/2011.10623) and the [weak inequality](https://arxiv.org/abs/2504.10460) are equivalent. The strong inequality implies all three.

| Result | Lean theorem |
| :--- | :--- |
| The graph, its diameter and the configuration of 2,160 pebbles | [`GP.witness`](Proofs/GMain.lean#L18) |
| The two delivery bounds in the general pebbling game | [`GP.Game.example92`](Proofs/PTarget.lean#L34) |
| Equivalence of the first three statements and the implication from the strong form | [`GP.Game.equivalent`](Proofs/PNumbers.lean#L98) |
| The original 914-vertex counterexample | [`TP.counterexample`](Proofs/Final.lean#L254) |
| Two twelve-source families, including a 518-vertex example | [`FP.verified`](Proofs/FMain.lean#L9) |
| The nine-source family, exponential additive gap and asymptotic ratio bound | [`GP.verified`](Proofs/GMain.lean#L31) |
| Lower bound of $18/17$ for the supremum of $\pi(G,2)/\pi_2(G)$ | [`GP.Game.extremal_lower`](Proofs/PTarget.lean#L78) |

For the definitions of a move, a successful delivery and the pebbling thresholds, see [`PGame.lean`](Proofs/PGame.lean) and [`PNumbers.lean`](Proofs/PNumbers.lean). The nine-source construction is in [`GCore.lean`](Proofs/GCore.lean). [`GP.losing_board`](Proofs/GResults.lean#L67) applies the general obstruction in [`GLower.lean`](Proofs/GLower.lean) to the configuration of 2,160 pebbles. [`GUpper.lean`](Proofs/GUpper.lean) proves the delivery bound for stacks.

In the nine-source family, the lower limit of the ratio of the split and stacked thresholds is at least $18/17$. The minimum order, minimum diameter and exact supremum are left undetermined.

## Verification

Run the commands below from the directory containing this README.

### Files and Finite Examples

The offline check requires Python 3.10 or later and uses only the standard library.

```bash
python3 -B checks/check_release.py
```

This verifies [SHA256SUMS](SHA256SUMS), compares the recorded proof inputs with the sources and reconstructs the graphs on 92, 518, 854 and 914 vertices. The [finite checks](verification/graphs.json) cover distances, weights and all 3,412 pairs of possible last moves across the four graphs. The Lean proofs are independent of the Python calculations and the [graph data](data/graph.json).

### Lean 4.36.0 Formalization

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain file](lean-toolchain) selects Lean 4.36.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The initial setup requires network access.

```bash
lake exe cache get
lake build
lake env lean Proofs/PTarget.lean
```

The build treats Lean warnings as errors. The last command prints the axiom dependencies of the refutation and the extremal lower bound.

### Independent Proof Replay

The full audit requires the built Mathlib dependencies, Python 3.10 or later and four executables in the Lean toolchain’s `bin` directory or on `PATH`.

| Executable | Purpose |
| :--- | :--- |
| `leanchecker` | Replay `PTarget` in a fresh Lean kernel. |
| [`leanexport`](https://github.com/leanprover/lean4export) | Export the 266 theorems and their dependencies. |
| [`lean4lean`](https://github.com/digama0/lean4lean) | Check the exported proof terms in Lean4Lean. |
| [`nanoda_bin`](https://github.com/ammkrn/nanoda_lib) | Check the same export with [Nanoda’s axiom policy](checks/nanoda.json). |

```bash
python3 -B checks/verify_lean.py
```

The audit compiles the sources in a temporary directory, checks the theorem inventory and axiom dependencies, and runs all four tools. It writes a new record to `.lake/verification/lean.json` and preserves the [supplied record](verification/lean.json). To reuse an existing directory of built Lake packages, set `MATHLIB_PACKAGES` to its path.

The recorded proofs use only `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean and Nanoda count declarations differently but check the same export. Checking the formal definitions against the published conjectures remains a separate mathematical judgment.

## Layout

```text
Proofs/              Lean sources for the constructions and the general game
checks/              Lean audit, Python verification scripts and Nanoda settings
data/                Graph data for the 914-vertex example
docs/                Guide to the Lean proofs
verification/        Lean and finite graph verification records
lean-toolchain       Lean version
lakefile.toml        Library configuration and Mathlib revision
lake-manifest.json   Pinned dependency revisions
SHA256SUMS           SHA-256 digests of the other distributed files
CITATION.cff         Software citation metadata
LICENSE              License terms by file type
```

## Citation and License

If you use this formalization, please cite William Lundberg, *A counterexample to the target pebbling conjecture — Lean 4 formalization*, and include the commit identifier. See [CITATION.cff](CITATION.cff) for the citation metadata.

The [MIT License](LICENSE) covers the Lean sources, Python scripts and project configuration. [CC BY 4.0](LICENSE) covers the README, proof guide, graph data, verification records, citation metadata and checksums.

## AI Declaration

William Lundberg initiated and directed this research, with assistance from AI tools in developing the counterexample and its proof. The author takes full responsibility for this paper and its supplementary materials.
