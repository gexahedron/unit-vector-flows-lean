# Portable compiler progress checkpoint 5

This checkpoint preserves expensive completed compiler work. It does **not** close the cylindrical comparison action. The complete common fresh check of the 39 implementation modules and exhaustive Audit, followed by independent original-contract acceptance, remains pending.

## Contents and status

The seven ordered binary parts reconstruct `fresh-progress-106.tar.gz`:

- Archive size: **38,597,524 bytes**.
- Archive SHA-256: **33460c985391bbb38618510bc58891c8f2fe87c8259ea6fa5c9de89809547b95**.
- Completed strict diagnostic receipts: **106**.
- Fresh compiler artifacts: **636**, totaling **99,641,385 uncompressed bytes**.
- Current-source owned implementation modules with passing diagnostics: **8**.
- Independently checked archive members: **1,026**.

`parts.json` gives the exact order, lengths and hashes of the parts, each at most 6 MiB. The external manifest and summary describe the archive without requiring extraction. The archive contains only the fresh outputs backed by passing, input-stable receipts, their sources/logs, preserved failed or interrupted attempts, qualification metadata, configuration identities and diagnostic tooling. It contains **no** native donor, external-package or runtime binary payloads. The compatible baseline must be recovered separately and checked before these incremental outputs can be reused.

The eight owned diagnostic passes are FiniteHEndFrames, FiniteHPhysicalFrame, FiniteHRoundReadback, FiniteHPairedRoundEnds, FiniteHPrism, FiniteHPrismClass, FiniteHPrismClosedDifference and FiniteHNativePhase. A diagnostic pass is not the complete contribution acceptance gate.

The archive also preserves the finite-H analytic-loop process killed by signal 9 without any Lean diagnostic, the earlier tool interruption with no completed compiler receipt, and the subsequent driver kill while compiling an existing predecessor. These are not mathematical counterexamples or proved theorem failures. The later import-only resource probe is described in the accompanying probe evidence, separately from this frozen archive.

## Verify without extraction

From the repository root, run:

```sh
python docs/validation/continuation-actual-index-1d3d/checkpoint-5/replay_fresh_progress.py \
  --parts-manifest docs/validation/continuation-actual-index-1d3d/checkpoint-5/parts.json
```

The verifier checks every part, the concatenated archive hash, every archive member's size and hash, and exact member coverage. It rejects links, special files, duplicate names and unsafe paths. It does not execute the archived Lean sources or tooling.

Add `--extract-to /absolute/path/to/a-new-directory` to unpack after verification. The extraction directory must not already exist. Keep the reconstructed raw tar outside the repository; only the bounded parts belong here.

## Source-qualified replay

Replay requires a private destination namespace containing the exact compatible baseline, the current source checkout, the pinned external package sources and the pinned official runtime. Supply the corresponding absolute paths:

```sh
python docs/validation/continuation-actual-index-1d3d/checkpoint-5/replay_fresh_progress.py \
  --parts-manifest docs/validation/continuation-actual-index-1d3d/checkpoint-5/parts.json \
  --extract-to /absolute/path/to/a-new-directory \
  --replay \
  --repo /absolute/path/to/checkout \
  --namespace /absolute/path/to/private/lean/namespace \
  --runtime /absolute/path/to/pinned/toolchain \
  --packages /absolute/path/to/pinned/packages
```

Before installing anything, replay verifies the compiler and all three configuration files, package revisions, every baseline module source, all six recorded baseline artifacts per module, and every recorded present runtime member. Each fresh module then requires its current source hash, original successful strict receipt, already-qualified fresh dependencies, and every relocated imported-artifact hash to match. Existing different artifacts are never overwritten. Source or dependency mismatches remain blocked and require rebuilding. `replay-result.json` reports admitted and blocked modules and supplies source/output-bound entries for the private diagnostic qualifier.

Replay is an acceleration mechanism. It must not be counted as a fresh owned-root check. The final unchanged `tools/lean/ci.py _strict` gate must exclude all contribution implementation and Audit outputs before compiling them again. The shared local admission path agreed for this workspace is `/home/agent/jain-shared-lean-slots/0`, with one worker; `lean_gate.py` uses the containing directory through `JAIN_LEAN_SLOTS`.
