# De-obfuscation and Compaction of the Extended Riemann Hypothesis Proof in Lean 4

This repository is a live-updated workspace refactoring the Lean 4 proof of the Extended Riemann Hypothesis (`ERH`) from the December 2026 Alpöge-Anonymous-Claude `project-zeros` archive.

We seek to:

- Make the Lean 4 proof of `ERH` transparent and navigable.

- Isolate the underlying "Shukta" tensor-filtration theory behind clean, reusable module seams.

- Compact the codebase aggressively without altering the published theorem statement or standard axioms.

---

## Status (`r61`)

| Milestone | Files | Lines | Tokens | Compaction | Scrambled IDs |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Original `ERH` import cone (baseline) | 3,707 | 513,631 | 8,765,469 | 0% | 41,506 |
| After dead-code liveness prune (`r02`) | 3,266 | 423,715 | 7,133,577 | -18.6% | 35,962 |
| **Current tree (`r61`)** | **113 named modules** | **258,259** | **4,086,271** | **-53.4%** | **0\*** |

*\*`0` `M#####` shard filenames remain. One 1-line alias (`w493061.w765667`) stays in [`src/Statements/ExtendedRiemannHypothesisProvedB.lean`](src/Statements/ExtendedRiemannHypothesisProvedB.lean) for upstream checker compatibility.*

### Key Takeaways

- **Scope selection vs. real compaction:** The full upstream `project-zeros` archive is `15.88M` tokens (`6,525` files) because it also proves `ArtinHolomorphy` and `DedekindConjecture`. As we are focused on isolating Shukta theory and making `ERH` transparent, we import only the `8.77M`-token `ERH` cone and measure compaction strictly from `8.77M` (`-53.4%` so far), not from `15.88M`.

- **Ripe for compaction:** Even inside the `8.77M` `ERH` cone, dead-code liveness pruning immediately dropped `1.63M` unreachable tokens (`441` dead modules and `3,294` dead declarations) before touching a single proof tactic.

- **Parallel, synergistic passes:** De-obfuscation and compaction reinforce each other in alternating passes. Pruning deletes thousands of hashed symbols before naming, readable names expose duplicate structures to collapse, and smaller modules set up the next consolidation pass.

- **Verified at every step:** Every pushed milestone preserves [`src/Statements/ExtendedRiemannHypothesis.lean`](src/Statements/ExtendedRiemannHypothesis.lean) byte-for-byte (`SHA-256 3825ef20...`). Every build compiles from scratch on Lean `v4.34.1` (`Mathlib d13f23b7`) using only `[propext, Classical.choice, Quot.sound]`, and passes a fresh 144,286-constant empty-kernel replay.

![Token Burndown](assets/burndown.png)

*(Milestone log: [`history/burndown_curve.csv`](history/burndown_curve.csv).)*

---

## Isolating the "Shukta" Core

- The tree is split into two Lake libraries: `Shukta` (67 modules under [`src/Shukta/`](src/Shukta), importing only `Mathlib` and `Shukta.*`, with zero occurrences of `NumberField`, `dedekindZeta` or L-functions; `lake build Shukta` builds it standalone) and `ERH` (43 modules under [`src/ERH/`](src/ERH)), with no imports from `ERH` into `Shukta`.

- The `Shukta` chapters (mapped in [`ARCHITECTURE.md`](ARCHITECTURE.md)) build a universal continuous-rank subspace geometry over `Spec Z`.

- The construction starts from a 4-cycle tensor-restriction lower bound (`TensorRestriction`) and takes CAT(0) Gaussian ultralimits to construct `ArithmeticShukta` ([`src/Shukta/PolynomialFiltration/DivisorFiberConvolution.lean`](src/Shukta/PolynomialFiltration/DivisorFiberConvolution.lean)) and `ShuktaDegree`.

- That entire theory crosses into number theory through a single 5-field interface, `ArithmeticShuktaHypotheses` ([`src/ERH/NumberFieldTransfer/InvariantFiltrationDecomposition.lean`](src/ERH/NumberFieldTransfer/InvariantFiltrationDecomposition.lean)).

- Above that seam, the `ERH` library (number-field transfer, amplification, Chebotarev grids, the prime estimate, the zero-free theorem and Hecke/Artin theory) proves `(s - 1) * dedekindZeta K s ≠ 0` on `Re(s) > 1/2` and deduces `ERH` via the functional equation.

- **Architectural split, not a size discount:** Unlike factoring out classical textbook background, `Shukta` (`~69%` of tokens) is newly invented mathematical machinery required by the proof itself. Compaction is therefore measured strictly on the combined `Shukta + ERH` total, while the library split exists to expose the clean mathematical seam and enable reuse across sibling Diophantine targets.

---

## Roadmap

- Done: first-pass whole-file refactors and compiler-guided sweeps of every module; a global liveness prune and import trim; the two-library `Shukta` / `ERH` split; a second-pass consolidation into balanced modules with mathematical names.

- Next: further proof compaction toward `~4.0M` tokens, standalone external kernel replay scripts (`leanchecker --fresh`, `nanoda`), and a Lean-anchored PDF exposition.

- Package `Shukta` for reuse across Diophantine targets (such as `abc` and `EffectiveRoth`) that consume the same `ArithmeticShukta` interface.

---

## Build and Verification

Requires Lean `v4.34.1` and `Mathlib d13f23b7` (managed via `elan` and `lake`):

```bash
lake exe cache get
lake build Shukta                                   # standalone Mathlib-only library
lake build Statements.ExtendedRiemannHypothesisProvedB
```

---

## Realities

- **LLM token burn:** Refactoring and compacting an `8.77M`-token formal proof has already consumed tens of millions (`50M+`) of frontier LLM input, reasoning, and output tokens. At present that token volume is unavoidable and is part of the working currency of the problem.

- **Compute and "Lean Machines":** Lean 4 elaboration, WHNF reduction, and `.olean` graph traversal are heavily bound by L3 cache capacity and single-core clock alongside core count. This workspace runs on a 32-core `Threadripper PRO 7975WX`-class machine (`128 MiB` L3); purpose-built high-cache `EPYC 9575F / 9684X / 9755` "Lean Machines" (`512 MiB` to `1.1 GiB` L3) are a major hardware TODO pending funding (open to sponsorship or compute grants).

- **KV-cache prefill and LSP methods:** To cut LLM decode/reasoning cost and improve first-shot Lean elaboration without model weight access, we use `.olean` type front-loading, `§k` prefill-bound macroification designed around transformer KV-cache induction heads, and fingerprint-gated compiler salvage. Measured ablation results and compiler passes are documented in **[`docs/KV_PREFILL_AND_LSP_METHODS.md`](docs/KV_PREFILL_AND_LSP_METHODS.md)**.

---

## Attribution

All mathematical proofs and original formalizations are the work of **Levent Alpöge, Anonymous, and Claude**.

Derived from `project-zeros` of the December 2026 verification archive hosted and independently checked by Andrew Sutherland at MIT: <https://math.mit.edu/~drew/alpoge-anon-claude/index.html>.
