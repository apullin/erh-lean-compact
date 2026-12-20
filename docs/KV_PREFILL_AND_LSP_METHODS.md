# Compiler-Assisted Prefill, KV-Cache Macroification, and LSP-Guided Compaction

This note documents the prefill-shaping and Lean compiler techniques developed and measured during `erh-lean-compact`.

## 1. Overview: Treating Parallel Prefill as a Compiler Pass

Large Lean 4 refactors hit two hard bottlenecks: LLM autoregressive decode and reasoning token burn, and Lean elaboration latency.

Even with black-box model APIs that expose no weight or tokenizer access, parallel input prefill is roughly 10x to 15x faster and cheaper than serial output decode. That asymmetry makes prefill a viable target for static compiler passes.

Before invoking a model, we run fast `.olean` and `.ilean` passes to reshape the prompt. The goal is to let transformer induction heads bind compact handles to full semantic names and exact Lean types inside the KV cache, shifting work from serial decode into parallel prefill.

## 2. Empirical Baseline: Why Hash Obfuscation Fails Even as Token Compression (`r02` vs. `r03`)

We measured a 650-file sample of the ERH cone before (`r02`, containing 35,962 `w######` hashes) and after (`r03`, restored to full Mathlib-style camelCase English names with docstrings stripped):

| Metric | `r02` (Hashed `w######`) | `r03` (English Identifiers) | Delta |
| :--- | ---: | ---: | ---: |
| Characters | `4,212,334` | `5,580,989` | `+32.5%` (`1.325x`) |
| BPE subword tokens (`o200k_base`) | `1,596,998` | `1,687,399` | **`+5.7%` (`1.057x`)** |

Hash obfuscation fails as compression because random 6-digit identifiers (`w748590`) are absent from BPE vocabularies. Each hash shatters into 3 subword tokens (`w` + `748` + `590`), nearly matching a 3-word English identifier (`joint` + `Slope` + `Measure`).

Worse, stripping semantic names forces the model to reconstruct meaning during reasoning. In controlled runs, hashed identifiers increased hidden Chain-of-Thought (CoT) reasoning tokens by `+78%` while saving almost nothing in BPE token count.

## 3. Controlled 4-Arm Ablation: Prefill-Bound `§k` Macroification & `.olean` Type Front-Loading

### Experimental Setup

We evaluated single-shot compaction with zero tool retries across 4 AST-identical, proof-heavy ERH modules (~210-250 lines each) on a frontier reasoning model with separate hidden CoT and visible output token counters.

Four prompt representations were tested:

- **`A1` (Obfuscated `w######`)**: Raw hashed identifiers.
- **`A2` (Verbose English)**: Full restored English identifiers inline.
- **`A3` (Prefill Name Codec)**: Repeated long constants and namespaces aliased to `§1..§64` in a `@[PREFILL_SYMBOL_TABLE]` header (`§k := Name`). The model emits `§k` directly, and a deterministic post-processor expands `§k` before `lean` runs.
- **`A4` (LSP Name + Type Codec)**: Same `§k` body compression as `A3`, plus a Lean `Environment` pass that attaches each constant's pretty-printed type signature and `{}`/`[]`/`()` binder order (`§k := Name : <Type>`) in the prefill table.

### Results

| Arm | 1st-Shot Compile | Mean Wall Time | Hidden CoT Tokens | Visible Output Tokens | Output Bytes |
| :--- | :--- | ---: | ---: | ---: | ---: |
| `A1` (Obfuscated `w######`) | 3/4 (timid `-1.2%` edits) | `214.8s` | `4,991` | `5,473` | `12.0 KB` |
| `A2` (Verbose English) | 1/4 | `179.4s` | `2,805` (`-43.8%`) | `5,950` | `17.6 KB` |
| `A3` (`§k := Name`) | 1/4 | `164.1s` (`-23.6%`) | `2,804` (`-43.8%`) | `5,135` (`-13.7%`) | `11.4 KB` (`-35.5%`) |
| `A4` (`§k := Name : Type`) | 2/4 (2x English) | `175.5s` | `3,395` (`-32.0%`) | `5,100` (`-14.3%`) | `11.2 KB` (`-36.2%`) |

### Key Findings

- **100% lossless roundtrip:** Across 8 codec runs, the model emitted `2,769` `§k` macro tags with `0` unexpanded or hallucinated tags.
- **KV induction preserves reasoning while shrinking decode:** `A3` matched full English's `-43.8%` drop in hidden CoT tokens while cutting output bytes by `-35.5%` and recording the fastest mean wall time (`164.1s`).
- **Front-loaded `.olean` types improve 1st-shot elaboration:** `A4` doubled the 1st-shot `lean` compile pass rate over verbose English (`2/4` vs. `1/4`) by preventing implicit/explicit binder and numeric-cast mismatches.
- **Whole-chapter context packing:** On `NumberFieldTransfer/` (22 modules), `§k` macroification compressed a `1.38 MB` architectural digest down to `962 KB`. This fit the entire interconnected subsystem under a `1M`-character context ceiling and surfaced 4 module-disjoint duplicate-interface collapses (`-39.7K` tokens).
- **Threshold rule:** Alias only long constants and namespaces (`>= 5` BPE subwords or `>= 20` characters). Never alias Lean tactics or local `have` binders.

## 4. Compiler-Side Levers (`NumberFieldTransfer/` 953.7K-Token Benchmark)

Beyond LLM refactoring, four deterministic Lean `v4.34.1` compiler passes were benchmarked sequentially on the 22-module `NumberFieldTransfer/` subset, reducing total size from `953,709` to `774,198` tokens (`-18.8%`).

Key compiler passes in the pipeline:

- **Zero-build `.ilean` elaboration liveness:** Unioning kernel `Expr.getUsedConstants` with Lean `v4.34` `.ilean` per-declaration elaboration references eliminated `1.63M` dead tokens repo-wide (`r02`) with no extra builds.
- **Fingerprint-gated bulk delta salvage (`-DmaxErrors=1000000`):** Applying syntactic and type-stripping candidates in bulk, gated by an `#eval` declaration-type and value fingerprint dumper, removed `-52.1K` tokens (`-5.5%`) in 1 to 4 compile cycles per module.
- **In-process `MetaGolfer` suffix truncation:** Testing 1-line tactic closers (`grind`, `nlinarith`, `simp_all`, `aesop`, `omega`) across proof suffixes directly inside `MetaM` accepted `1,588` command rewrites (`-88.8K` tokens, `-9.85%`) with zero LLM calls.

## 5. Full-Repo Zero-LLM Compiler Suite (`r70` to `r80`: `-105,792` Tokens, `0` LLM Calls)

After LLM refactoring reached diminishing returns at `r69` (`3,926,767` tokens across `113` modules), we shut off all LLM workers and ran a pure compiler-driven suite across the entire repository (`~360` CPU core-hours, `0` LLM tokens), landing 11 gated commits (`r70` to `r80`) down to **`3,820,975` tokens (`-105,792` tokens / `-2.69%`)**:

| Pass | Deterministic Compiler Tool | Accepted / Tested | Delta Tokens | LLM Tokens |
| :--- | :--- | ---: | ---: | ---: |
| `Z1` | Linter auto-strip, inferable named-arg drops (`-19.6K`), arrows & scopes | `5,642 / 20,607` | `-34,482` | `0` |
| `Z2a` | Same-module single-caller `have`-hoister | `342 / 605` plans | `-6,401` | `0` |
| `Z2b` | Cross-module single-caller hoists + callee deletions | `41 / 162` plans | `-932` | `0` |
| `Z3` | Kernel + `.ilean` liveness fixpoint & dead-binder slicer | `43` decls + `9` binders | `-5,170` | `0` |
| `Z4` | In-process `MetaGolfer v4.34.1` across all `109` proof modules | `~3,638 / 3,767` | `-58,807` | `0` |
| **Total** | **11 gated commits (`r70` to `r80`)** | - | **`-105,792`** | **`0`** |

Takeaway on division of labor: deterministic AST/compiler passes cleanly harvest a one-shot `-2.7%` to `-18.8%` structural/syntactic sweep at zero API cost, whereas ~`85%+` of single-caller inlines and deeper mathematical merges in dependent type theory require small local coercion/scope adaptations where reasoning models compound across dozens of waves.
