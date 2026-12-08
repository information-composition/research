# Verification receipt

**Release 007, version 1.1.** This is the machine-checked supplement to the paper [Finite quantum catalysts give no exact advantage in positive classical statistical comparison](https://doi.org/10.5281/zenodo.24978050).

## Immutable scope

Every source file in `Release007/` and every original build/audit input is byte-for-byte identical to its verified source. The canonical source manifest [evidence/SOURCE-SHA256SUMS](evidence/SOURCE-SHA256SUMS) has SHA256:

```text
5b4713f2762e23609d80905c9915fd511da26d97abe2783cf75c5d685d6ab0e1
```

The manifest lists 414 canonical inputs: 407 project library modules, their umbrella, the two initial audits, the import-coverage checker and the three lock/build files. The subsequently tested `KernelReplay.lean` and `run_kernel_replay.py` are pinned by the recorded hashes in [evidence/one-pass-times.log](evidence/one-pass-times.log). The public-source byte check runs against both sources. This package contains exactly these proof and original checker inputs and adds only reader documentation, licenses, checksum verification, citation metadata and evidence.

### Counts (not counts of new scientific claims)

- 407 library modules; 37,581 physical Lean source lines, including comments and blank lines.
- 411 Lean files / 37,821 lines including the original four top-level Lean files (umbrella and audit/replay drivers).
- 6,631 declaration records in the full library environment, including **4,608 theorem declarations**.
- 6,618 logical declarations were independently replayed. The other 13 records are compiler-generated runtime recursion entries, all individually named in the replay logs. No logical declaration references them.

The build used Lean 4.28.0, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and Lake 5.0.0. The public Mathlib v4.28.0 dependency is locked to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The [manifest](lake-manifest.json) locks all nine dependency commits, verified separately in [evidence/DEPENDENCIES.txt](evidence/DEPENDENCIES.txt).

## Tests performed 8 December 2026 (UTC)

| Test | Result |
|---|---|
| Windows x86-64 developer build | Pass, 3,434 jobs (incremental). |
| Linux x86-64 clean project build | Pass, 3,434 jobs in 20m39s. Project directory initially contained **zero compiled project files**; only pinned official public dependencies were cached. All 407 project library modules built from source. [Full build log](evidence/clean-build.log). |
| Import coverage | Pass, all 407 library source files reachable from the default umbrella. |
| Full transitive trust audit | Pass on both platforms. 6,631 declarations from the project; 4,608 theorem declarations. Every reachable axiom belongs to `propext`, `Classical.choice`, or `Quot.sound`, and any project-declared axiom is refused. [Linux log](evidence/clean-full.log), [Windows log](evidence/windows-full-axioms.log). |
| Selective theorem probes | Pass on both platforms: the three theorem statements, unconditional conjunction, both joint-channel adapters, the native finite classical strict large-sample theorem, and both operational iffs. [Complete selected output](evidence/clean-selected.log). |
| Negative controls | Pass: a fabricated custom axiom and a fabricated admitted theorem were rejected in separate temporary packages; neither is shipped as proof code. [Exact rejection messages](evidence/negative-controls.log). |
| Fresh logical-environment replay | Pass on both platforms. The official LeanChecker kernel replay code is used in one pass, beginning with the pinned external libraries and zero loaded project declarations. Every one of the 4,608 theorem declarations is accepted; every one of the 6,618 logical declarations is present afterward. [Linux](evidence/linux-kernel.log), [Windows](evidence/windows-kernel.log). |

The independent Linux source build and audits ran from 08:29:33 UTC through 08:55:27 UTC. Its proof inputs were validated by SHA256 before compilation. The [start record](evidence/start-receipt.log) retains the original compiler, cache-free project start and elapsed build values; one irrelevant hash of an intermediate source-transport archive is omitted from the public record. The [completion record](evidence/finish-receipt.log) retains the original build/audit digests and timings. A successful second replay of the logical proof environment ran on Linux from 10:28:25 to 10:30:52 UTC. The equivalent repeat ran on Windows in about 74 seconds.

## Second kernel check

The installed stock Lean checker can be run one module at a time; this can repeatedly load a large public dependency environment. The supplementary whole-project [driver](KernelReplay.lean) uses the official Lean 4.28.0 [LeanChecker.Replay library](https://github.com/leanprover/lean4/blob/7e01a1bf5c70fc6167d49c345d3bf80596e9a79b/src/LeanChecker/Replay.lean), applying its same kernel replay operation once to all new logical declarations. The driver checks that **no project declaration is already available**, refuses any project axiom, enumerates the 13 nonlogical compiler entries and asserts no logical declaration references them, then verifies all 6,618 logical records are present in the kernel-checked result. This is not an independent implementation of Lean's kernel. It independently rechecks compiled proof terms against external-only library state.

Run the commands in [README.md](README.md#reproduce). The [runner](run_kernel_replay.py) uses a temporary directory and verifies the original upstream replayer's blob hash and SHA256 before using it; no dependency source is vendored. The negative controls verify the fail-closed trust audit rejects nonstandard assumptions, rather than merely searching source text for forbidden words.

These results establish machine-checked proof of the original theorem statements under their exact hypotheses. Theorems 1–3, the converse, and the full-register corollaries use no extra unresolved mathematical premise. They do not establish the novelty of the contribution or validate every prose lemma. No claim of an external human referee or journal acceptance is made.
