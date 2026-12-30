# A counterexample to the target pebbling conjecture

William Lundberg · Independent researcher

[![Full Lean proof replay](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml)

[Hexagon v2](https://hexagonmath.org/2612.08613v2) · [Paper (PDF)](https://hexagonmath.org/pdf/2612.08613v2) · [Interactive graph](https://wlundberg.github.io/graphs/j9/) · [Lean proof guide](docs/guide-to-the-lean-proofs.pdf) · [Discussions](https://github.com/wlundberg/target-pebbling-lean4/discussions)

This repository contains a Lean 4 formalization disproving the target pebbling conjecture and its strong form. The results include a 92-vertex counterexample and three infinite families of counterexamples.

The formalization covers all 21 numbered results in the paper and contains 266 public theorems across 50 modules. The proofs were verified using Lean 4.36.0.

## The Counterexample

On a finite connected graph, a pebbling move removes two pebbles from a vertex and places one on a neighbor. A target specifies a minimum number of pebbles for each vertex. Its size is the sum of these requirements. To reach the target, all requirements must hold at the same time.

The threshold for a target is the least number of pebbles that guarantees success from every initial placement. Herscovici, Hester, and Hurlbert conjectured that for each positive target size, some target concentrated on one vertex attains the largest threshold. The conjecture fails even for targets of size two.

Let $G = J_9$ be the connected simple graph in Figure 5 of the paper. It has **92 vertices, 493 edges and diameter 10**. From every placement of 2,159 pebbles on $G$, two pebbles can be delivered to any prescribed vertex.

Now place 240 pebbles at each of the nine sources and none elsewhere. Even with 2,160 pebbles, no sequence of moves can place one pebble on each of the two specified vertices $X$ and $Y$ simultaneously. Guaranteeing delivery to this split target $E_9=e_X+e_Y$ therefore requires at least 2,161 pebbles.

$$\pi_2(J_9) \le 2{,}159 < 2{,}161 \le \pi(J_9,E_9) \le \pi(J_9,2).$$

In this inequality from Corollary 6.6, $\pi_2(J_9)$ is the largest threshold for a stack of two pebbles on one vertex, $\pi(J_9,E_9)$ is the threshold for the split target, and $\pi(J_9,2)$ is the largest threshold over all two-pebble targets.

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

**Paper versions.** Version 2 adds Figure 5 and clarifies the construction and delivery argument. The same [Lean proof release v1.0.0](https://github.com/wlundberg/target-pebbling-lean4/releases/tag/v1.0.0) covers both [version 1](https://hexagonmath.org/2612.08613v1) and version 2.

## Verification

To check the proofs directly, start with [the Lean build](#lean-4360-formalization). Table S2 in the proof guide maps the paper’s numbered results to their Lean declarations. Run all commands from the directory containing this README.

### Files and Finite Examples

The offline check validates the files, saved verification record and finite examples without running Lean. It requires Python 3.10 or later and uses only the standard library.

```bash
python3 -B checks/check_release.py
```

This verifies [SHA256SUMS](SHA256SUMS), compares the recorded proof inputs with the sources and reconstructs the graphs on 92, 518, 854 and 914 vertices. The [finite checks](verification/graphs.json) cover distances, weights and all 3,412 pairs of possible last moves across the four graphs. The Lean proofs are independent of the Python calculations and the [graph data](data/graph.json).

The [quick workflow](.github/workflows/verify.yml) runs these checks on pushes and pull requests. In a Git checkout, run `python3 -B checks/check_release.py --check-tracked` to reproduce the workflow locally. The extra flag checks that the manifest lists every tracked file except `SHA256SUMS` itself.

A separate [link check](.github/workflows/links.yml) validates file links, headings and theorem references on pushes and pull requests. It also checks external URLs every Monday and when you select **Actions → Check documentation links → Run workflow**.

### Lean 4.36.0 Formalization

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain file](lean-toolchain) selects Lean 4.36.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The initial setup requires network access.

```bash
lake exe cache get
lake build
lake env lean Proofs/PTarget.lean
```

`lake build` checks the proofs in all 50 modules and treats Lean warnings as errors. The last command prints the axiom dependencies of the refutation and the extremal lower bound.

### Independent Proof Replay

The [full replay workflow](.github/workflows/lean.yml) runs on the first day of each month at 04:37 UTC and on branch pushes and pull requests that change the proofs, verification scripts, Lean toolchain, Lake configuration, saved Lean record or workflows. Documentation-only changes run just the quick checks.

**All nine proof checks must pass, and comparator must match both headline statements.** The original six checks are the fresh Lean kernel replay, Lean4Lean, Nanoda, con-leche, con-ron and leanchecker-paranoid. The workflow rebuilds all 50 modules and checks the 266 public theorems and their dependencies against the [saved audit](verification/lean.json). It compares the export digest, dependency revisions, input hashes, theorem inventory and axioms.

On a native x86-64 Linux runner, the workflow builds the export again and requires the same SHA-256. It then runs three additional checkers and compares the two main statements.

| Tool | What the workflow requires |
| :--- | :--- |
| [con-agua](https://github.com/leanprover/con-agua/tree/112d3ecc89f88bc586ffc09609fdf22b7566983b) | Accept the proof export and match the comparison statements using its own comparison mode. |
| [Doppio](https://github.com/leanprover/doppio/tree/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47) | Return verdict zero on the proof export. This experimental checker implements a variant of the con-leche approach. |
| [soulgem](https://github.com/gonercat/soulgem/tree/aa76a851c3b12b4e6ff5a1d3d866914ebe295631) | Report acceptance with the correct byte and line counts and no `UNPROVED` entries. |
| [Lean comparator](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/) | Match `GP.Game.example92` and `GP.Game.refutation` to the [separate specification](.github/lean/Challenge.lean.in) and require all nine checks together. |

The specification imports only Mathlib. It states the 92-vertex example with the 2,159 and 2,160 bounds and the refutation of all four formulations. Its two proof placeholders define what comparator asks the solution to prove. They are isolated from the proofs in `Proofs/`. The comparison export appends required Lean declarations while preserving every original export byte. Several checkers share algorithms. Comparator checks the statements and is counted separately.

The [native checks](.github/lean/verify.py) also require rejection of deliberately corrupted or incomplete test cases, including a version of the challenge that changes 2,159 to 2,158. The [source manifest](.github/lean/sources.json) pins the additional checker inputs by revision and SHA-256. The fresh audit records their results and digests under `additional_checks`.

The [archive workflow](.github/workflows/archive.yml) records main-branch replays on the separate `verification-history` branch. Each completed attempt has a record in `runs/<run-id>-<attempt>.json`. Successful attempts include the fresh Lean audit. The file `status.json` tracks the latest run, including incomplete and failed attempts. The paper page cites the most recent successful verification, preserved in `last-success.json`.

To start a replay manually, open [Actions → Full Lean proof replay](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml), select **Run workflow**, choose the branch and confirm. This requires write access to the repository.

To run the original six checks locally, first build the Mathlib dependencies. Use the GitHub workflow above for the full native verification. The audit requires Python 3.10 or later and the following tools from Lean 4.36.0. The exporter prepares the input for five of the six checks.

| Executable | Tested build | Purpose |
| :--- | :--- | :--- |
| `leanchecker` | Lean 4.36.0 ([`611c117`](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)) | Replay `PTarget` in a fresh Lean kernel. |
| `leanexport` | lean4export 3.1.0, format 3.1.0 | Export the 266 theorems and their dependencies. |
| `lean4lean` | `lean4-bundle-4.35` ([`456abe5`](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f)) | Check the exported proof terms in Lean4Lean. |
| `nanoda_bin` | Nanoda 0.4.17 ([`4c544ed`](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27)) | Check the same export with [Nanoda’s axiom policy](checks/nanoda.json). |
| `con-leche` | [`b46cb0e`](https://github.com/leanprover/con-leche/tree/b46cb0e6138d975e657857526839a3c7d8a1df20) | Check the export in verified mode using a kernel written in Lean. |
| `con-ron` | [`cb54c9a`](https://github.com/leanprover/con-ron/tree/cb54c9a4e5f604a678b0230f96b8358b9fd73c82) | Repeat the check in verified mode with the Rust port of con-leche. |
| `leanchecker-paranoid` | Lean 4.36.0 | Replay the export with a hardened build of Lean’s kernel. |

The [Lean build configuration](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1043-L1151) specifies the bundled checkers. Each audit records the exact binaries in `tool_sha256`. The saved audit was produced on macOS (arm64) and GitHub Actions runs on Linux (x86-64).

```bash
python3 -B checks/verify_lean.py
```

The local audit compiles the sources in a temporary directory, checks the theorem inventory and axiom dependencies, and runs all six checks. It writes a new record to `.lake/verification/lean.json` and preserves the [supplied record](verification/lean.json). To reuse an existing directory of built Lake packages, set `MATHLIB_PACKAGES` to its path.

If Git or package metadata is unavailable, the audit warns and records `null` for each unconfirmed dependency revision. For packages it can check, the audit stops on a revision mismatch or a change to tracked Lean sources or build files.

The recorded proofs use only `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean and Nanoda count declarations differently but check the same export. Checking the formal definitions against the published conjectures remains a separate mathematical judgment.

## Layout

```text
.github/lean/        Native checker pins, comparison statements and tests
.github/workflows/   Quick checks, full Lean proof replay and documentation links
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

I initiated and directed this research. I used AI tools to help develop the counterexample and its proof. I take full responsibility for the paper and its supplementary materials.
