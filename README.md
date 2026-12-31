# A counterexample to the target pebbling conjecture

William Lundberg · Independent researcher

[![Full Lean proof replay](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml) · [Verification history](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml) · [Latest verification results](https://wlundberg.github.io/target-pebbling-conjecture/#verification)

[Hexagon v2](https://hexagonmath.org/2612.08613v2) · [Paper (PDF)](https://hexagonmath.org/pdf/2612.08613v2) · [Interactive graph](https://wlundberg.github.io/graphs/j9/) · [v1.0.0 proof guide](docs/guide-to-the-lean-proofs.pdf) · [Discussions](https://github.com/wlundberg/target-pebbling-lean4/discussions)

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

### Independent Proof Replay

A full verification requires **nine proof checks** and a separate [comparison of two theorem statements](#statement-verification) with Lean comparator.

The first check replays the compiled proofs in a fresh Lean kernel. The other eight check the same export of 266 public theorems and their dependencies. Several checkers share algorithms.

All nine checks passed on 30 December 2026 in [run #14](https://github.com/wlundberg/target-pebbling-lean4/actions/runs/52646488420) for [commit `6c27105`](https://github.com/wlundberg/target-pebbling-lean4/commit/6c271051f92fc2c0b21118b6942d5f9431e20062). Select a checker to see its implementation or **Passed** to see its result in the [public verification record](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json). An exit code of `0` means success.

| # | Checker | Role in verification | Run #14 |
| ---: | :--- | :--- | :--- |
| 1 | [Lean kernel](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | `leanchecker --fresh` replays `PTarget` with Lean 4.36.0. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1926) |
| 2 | [Lean4Lean](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f) | `lean4lean` checks the exported proof terms using the `lean4-bundle-4.35` build. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1924-L1925) |
| 3 | [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) | `nanoda_bin` 0.4.17 checks the export under [Nanoda’s axiom policy](checks/nanoda.json). | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1929-L1930) |
| 4 | [con-leche](https://github.com/leanprover/con-leche/tree/b46cb0e6138d975e657857526839a3c7d8a1df20) | A kernel written in Lean checks the export in verified mode. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1904-L1906) |
| 5 | [con-ron](https://github.com/leanprover/con-ron/tree/cb54c9a4e5f604a678b0230f96b8358b9fd73c82) | The Rust port of con-leche checks the export in verified mode. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1907-L1909) |
| 6 | [leanchecker-paranoid](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1043-L1151) | A hardened build of the Lean 4.36.0 kernel replays the export. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L1927) |
| 7 | [con-agua](https://github.com/leanprover/con-agua/tree/112d3ecc89f88bc586ffc09609fdf22b7566983b) | Checks the export and compares both theorem statements using its own comparison mode. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L8) |
| 8 | [Doppio](https://github.com/leanprover/doppio/tree/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47) | Checks the export with an experimental variant of con-leche. A verdict of zero indicates acceptance. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L9) |
| 9 | [soulgem](https://github.com/gonercat/soulgem/tree/aa76a851c3b12b4e6ff5a1d3d866914ebe295631) | Must accept the export with matching input byte and output line counts and no `UNPROVED` entries. | [Passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L14-L15) |

The recorded proofs use only `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean and Nanoda count declarations differently but check the same export.

### Statement Verification

[Lean comparator](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/) matches two theorems against a [separate specification](.github/lean/Challenge.lean.in) that imports only Mathlib. In run #14, [both statements matched](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L7) and the [rejection tests passed](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json#L11).

- [`GP.Game.example92`](Proofs/PTarget.lean#L34) gives the 92-vertex example with the 2,159-pebble delivery bound and the 2,160-pebble obstruction.
- [`GP.Game.refutation`](Proofs/PTarget.lean#L56) refutes all four formulations of the conjecture.

The two proof placeholders in the specification identify what the solution must prove. They are isolated from the proofs in `Proofs/`. The comparison step appends required Lean declarations while preserving every byte of the original export.

The [verification script](.github/lean/verify.py) also tests that corrupted or incomplete proofs are rejected and that comparator rejects a specification with 2,159 changed to 2,158. Checking the formal definitions against the published conjectures remains a separate mathematical judgment.

### Automated Verification

**Earlier records.** The [v1.0.0 proof guide](docs/guide-to-the-lean-proofs.pdf) describes the original three checks. The [saved macOS audit](verification/lean.json) covers checks 1–6. The [full Linux record for run #14](https://github.com/wlundberg/target-pebbling-lean4/blob/37ee7a7cebb51699bf987f7b8977d78ecc8f1bf2/runs/52646488420-1.json) includes all nine checks and the separate statement comparison. All three cover the same Lean proofs.

The [full replay workflow](.github/workflows/lean.yml) runs on the first day of each month at 04:37 UTC and on branch pushes and pull requests that change files in `Proofs/`, `checks/`, `.github/lean/` or `.github/workflows/`, or change the Lean toolchain, Lake configuration or saved Lean record. With write access, you can also open [Actions → Full Lean proof replay](https://github.com/wlundberg/target-pebbling-lean4/actions/workflows/lean.yml), select **Run workflow** and choose a branch.

On native x86-64 Linux, the workflow rebuilds all 50 modules. It compares dependency revisions, input hashes, the theorem inventory, axioms and the proof export’s SHA-256 with the [saved audit](verification/lean.json). It then reproduces the export and requires the same digest before completing the checks and statement comparison.

The [archive workflow](.github/workflows/archive.yml) has saved completed attempts on `main` since 29 December 2026. [Browse the records](https://github.com/wlundberg/target-pebbling-lean4/tree/verification-history/runs) by run ID and attempt. Successful records include the full audit for that run. [Current status](https://github.com/wlundberg/target-pebbling-lean4/blob/verification-history/status.json) tracks the latest attempt from the start of execution, including failures. [Last success](https://github.com/wlundberg/target-pebbling-lean4/blob/verification-history/last-success.json) identifies the latest archived pass. The [paper page](https://wlundberg.github.io/target-pebbling-conjecture/#verification) links to the saved record and the run log. GitHub requires sign-in to view detailed logs.

Two shorter workflows run on every push and pull request. Documentation-only changes trigger just these two.

- [Verify files and finite examples](.github/workflows/verify.yml) checks the manifest, saved proof record, four finite examples and archive handling.
- [Check documentation links](.github/workflows/links.yml) validates file links, headings and theorem references. It also checks external URLs every Monday and on manual runs.

### Running Locally

Run these commands from the repository root. Start with the [Lean build](#lean-4360-formalization) to check the proofs directly. Table S2 in the [proof guide](docs/guide-to-the-lean-proofs.pdf) maps the paper’s numbered results to their Lean declarations.

#### Lean 4.36.0 Formalization

Install [elan](https://github.com/leanprover/elan) and Git. The [toolchain file](lean-toolchain) selects Lean 4.36.0, and the [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The initial setup requires network access.

```bash
lake exe cache get
lake build
lake env lean Proofs/PTarget.lean
```

`lake build` checks the proofs in all 50 modules and treats Lean warnings as errors. The last command prints the axiom dependencies of the refutation and the extremal lower bound.

#### Local Proof Replay

The local script runs **checks 1–6** with the Lean toolchain. The [full workflow](.github/workflows/lean.yml) also runs checks 7–9 and Lean comparator on native x86-64 Linux.

Use Python 3.10 or later and build the Mathlib dependencies first. The six checkers and `leanexport` must be in the Lean 4.36.0 toolchain’s `bin` directory or on `PATH`. The exporter (lean4export 3.1.0, format 3.1.0) prepares the input for checks 2–9 and does not count as a proof check.

```bash
python3 -B checks/verify_lean.py
```

The local audit compiles the sources in a temporary directory, checks the theorem inventory and axiom dependencies, and writes a new record to `.lake/verification/lean.json`. It preserves the [supplied record](verification/lean.json), which was produced on macOS (arm64). To reuse an existing directory of built Lake packages, set `MATHLIB_PACKAGES` to its path.

If Git or package metadata is unavailable, the audit warns and records `null` for each unconfirmed dependency revision. For packages it can check, the audit stops on a revision mismatch or a change to tracked Lean sources or build files.

The [Lean build configuration](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1043-L1151) specifies the bundled checkers. The audit records their binary digests in `tool_sha256`. For checks 7–9, the [source manifest](.github/lean/sources.json) pins inputs by revision and SHA-256. The full workflow records those results and digests under `additional_checks`.

#### Files and Finite Examples

The offline check validates the files, saved verification record and finite examples without running Lean. It requires Python 3.10 or later and uses only the standard library.

```bash
python3 -B checks/check_release.py
```

This verifies [SHA256SUMS](SHA256SUMS), compares the recorded proof inputs with the sources and reconstructs the graphs on 92, 518, 854 and 914 vertices. The [finite checks](verification/graphs.json) cover distances, weights and all 3,412 pairs of possible last moves across the four graphs. The Lean proofs are independent of the Python calculations and the [graph data](data/graph.json).

In a Git checkout, run `python3 -B checks/check_release.py --check-tracked` to check that the manifest lists every tracked file except `SHA256SUMS` itself.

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

The [MIT License](LICENSE) covers the Lean sources in `Proofs/` and `checks/`, the Python scripts and Nanoda configuration in `checks/`, and the project configuration files listed in the license. [CC BY 4.0](LICENSE) covers the README, proof guide, graph data, verification records, citation metadata and checksums.

## AI Declaration

I initiated and directed this research. I used AI tools to help develop the counterexample and its proof. I take full responsibility for the paper and its supplementary materials.
