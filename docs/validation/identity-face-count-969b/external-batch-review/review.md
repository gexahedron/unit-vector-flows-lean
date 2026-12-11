# External bounded batch: source and provenance review

Date: 2026-12-10. This is an independent read-only review of the external batch associated with the identity-face-count work. It adopts no source file and supplies no action acceptance.

**Conclusion:** the four diagnostic rounds are bound to immutable source/control commits under fixed execution code and the unchanged common Lean controllers. The two reviewed differing proof files preserve the original source-level contracts and geometric objects. However, **no round reached the full fresh contribution build or exhaustive Audit**. The batch completed with failure. It provides diagnostic and potential cache progress only; there is no accepted external proof source to reuse.

## Immutable producer and scope

The producer is [run 48567373167, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48567373167/attempts/1), a push run in `gexahedron/unit-vector-flows-lean` on `codex/pr262-bounded-check-20261210-codex`, pinned to helper `d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519`. Provider metadata independently confirmed the repository, attempt, workflow, branch, head SHA and final failure. The reviewed immutable execution files are the [workflow](https://github.com/gexahedron/unit-vector-flows-lean/blob/d3f10a9b12f9b9e7b6347babf1a33c2dfcab2519/.github/workflows/identity-face-check-969b.yml), batch supervisor, batch rules, original checker, original restorer, and batch policy at that same commit. Their exact Git blobs and SHA256 hashes are in `source-and-fixed-code-review.json`.

The fixed workflow permits at most four rounds. Later controller-branch changes supply data only. Before a round, the supervisor verifies that the six executed code/policy files still equal the initial event snapshot; reads the candidate control at a full immutable data-commit SHA; requires its proof SHA to equal the then-published proof-branch tip; fetches that exact proof SHA; and validates the control and Git source tree. It permits edits only to the 12 owned implementation files. Audit, the contribution manifest, all nonowned project Lean sources, donor records, compiler/configuration/controller pins and the bounded warmup scope remain fixed. The only possible import additions are three explicitly named dependencies already present in the authenticated baseline import closure.

Each round has a new private state/evidence directory and an exact source/control binding. A source switch is permitted only after the previous invocation and its marked child processes have stopped. The same native content-addressed cache may persist across rounds. The supervisor neither edits proof source nor executes newly downloaded controller code. The workflow token has read permissions; the helper's provider requests are GET-only.

## Diagnostic receipt checks

The accompanying `mechanical-round-review.json` records the immutable source/data commits, control hashes, ZIP digests, exact passed/failed/blocked root lists and pending fresh status for every round. Independent checks rehashed every exported evidence member, every source snapshot, every common plan/build log and each boundary-probe log. All 45 source records and six configuration/controller files match their control and guard for each round. The Audit and one-action manifest match our reference source `ca7a7e930b42391daf79fd7d9987f4921ec5a34c` exactly.

| Round | Proof source | Passed implementation roots | Failure | Full fresh / Audit |
| --- | --- | ---: | --- | --- |
| 1 | `2f7187a1825d7c1b7873320e54c588c0022dcfb8` | 9 | ExactConjugacy; two later roots blocked | Not run |
| 2 | `3e28ae2682eea44da09b49ae79a5f8bef5114c64` | 10 | RetainedComparison; NativeCount blocked | Not run |
| 3 | `6a8d202edc79aafcee1747f189e2fcb58385b55f` | 11 | NativeCount | Not run |
| 4 | `c5ba40bce6b3f93b05260a40cb236c13dc41cff9` | 11 | NativeCount | Not run |

The four ZIP byte counts/digests match the independently fetched GitHub artifact metadata: artifacts 16416089680, 16417311030, 16415464962 and 16416664620 respectively. The exported evidence inventories contain 89, 95, 101 and 101 rehashed files. Every round honestly records `incremental-feedback-only-full-action-unchecked`, `compiler_success: false`, and `full_fresh.status: not-run`.

## Mathematical comparison of the two differing implementations

The source comparison uses our immutable `ca7a7e930b42391daf79fd7d9987f4921ec5a34c` and external round-3 source `6a8d202edc79aafcee1747f189e2fcb58385b55f`.

For **ExactConjugacy**, our blob is `8cc86b5b7b3cc371c5493fb596ff6489617b1b4d`; the external blob is `fdbd4c8dec65f9d2983c79a817f188cf7aaa5e8f`. All four public theorem statements and the surrounding geometric variables/hypotheses are unchanged. The external variant adds `import all` exposure for Real basics, manifold tangent-space definitions and the already imported fixed-boundary retraction module. It proves an elementary private closed-strip-neighborhood fact in place of calling the equivalent public fact. Its affine-jet proof, residual additivity, compactified frame-point expressions and variation beta reduction are equivalent formulations of the same operations. The exact source gauge, full product-rule jet, original zero-H strip equation and same-normalizer premise are retained. The final simplification unfolds the actual ambientFrameGauge composition; it does not replace the operator.

For **RetainedComparison**, our blob is `fe58123242aba951032f325aff46fffa54bf6562`; the external blob is `bd812d7745280aef2e7ee9122aaca8419ef55c24`. The only differences are `(v).map` and `(v).Nonstationary` in place of the literal full application defining the local notation `v`. They denote the same `zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀`. All three public conclusions and their original packet, derivative, weight, endpoint, selection and parameter inputs are preserved.

These reviewed differences add no axiom declaration, theorem assumption, replacement selector or numerical index premise. This is a source-level mathematical judgment, not a substitute for the missing exhaustive recursive-axiom and closed-public-type audit. A future source adoption must include the complete exact checked files and review the actual elaborated public types and all private/generated origin records. Round 4 also changes NativeCount; that additional file is not accepted by this two-file comparison and still failed compilation.

## Common controller, fresh-build and cache boundaries

The six pinned files include the toolchain/Lake configuration and `tools/lean/ci.py`, `local_ci.py`, and `lean_gate.py`; their source hashes equal our reference exactly in every round. The fixed checker uses the common local driver. Before compiling any allowed module, it runs native `lake --wfail --no-build` import-boundary probes. It checks planned source commits, requested roots and Audit scope, and rechecks input/compiler stability around each build.

Only after all 12 implementation roots and the complete external boundary pass can it invoke the common driver with the full contribution and `--fresh`. A success then requires exactly 13 fresh strict records, each with a zero exit code, stable source/compiler bindings, rehashed output files and matching imported-artifact receipts. The supervisor additionally requires the fixed checker to report all 13 fresh roots before setting its compiler-success flag. Independent exhaustive axiom and original-contract review are still explicitly required afterward. These gates are unchanged; none was reached in this batch.

The restorer remains pinned to the same authenticated V2 failed producer used by our checks: it verifies the producer run/attempt/helper, outer and inner cache hashes, exact diagnostic artifacts, the 32 successful dependency warmups, the failed full-action boundary and the common checkpoint marker. It invokes the unchanged common restorer, then verifies package revisions against the Lake lock. Failed-producer progress is never relabeled as proof acceptance.

The final native checkpoint artifact (16417518341; 3,663,787,255 bytes; provider SHA256 `00eb9513c7af7bc3d49a10241911b15a475f5856a9b07604719c94b78da78bfe`) was observed in provider metadata but not downloaded or independently restored during this review. Any future cache reuse must perform the authenticated restore and native source-boundary checks. The final status artifact was also observed, not used as a substitute for fresh/Audit receipts. No helper code was added to the proof contribution by this review.
