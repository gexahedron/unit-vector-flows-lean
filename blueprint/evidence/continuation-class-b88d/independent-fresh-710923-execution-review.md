# Independent fresh-execution and exhaustive-origin acceptance review

## Decision and exact scope

**PASS for the reviewed contribution at source commit `710923956d1daf71755b34d132931872e7fbaf4d`.** The successful fresh phase compiled all 28 implementation modules and their exhaustive audit, then emitted the complete 55-head public contract inventory, one public definition body, and recursive axiom records for all 498 declarations whose actual source module is in the reviewed owner set.

This review covers execution, source identity, actual-origin coverage, closed elaborated types, full required definition-body output, and recursive Std3 dependencies. The separate semantic review of every compiled public statement and the definition body is `8c95eaebd95357545fa5af0244891bb65b7abd18` from `/root/paper_audit`. Both reviews agree on the accepted scope.

The full action `continuation-maps--level-class-conservation` remains **Open**. These results establish the stated no-bubble and actual graph-leaf contracts. They do not establish the final class identity for a complete bubbled forest. Later isolated junction drafts are outside this acceptance scope.

Reviewer: `/root/claims_audit`. Date: 2026-12-10. No branch or source mutation was performed for this review.

## Exact evidence bindings

| Item | Binding |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Source commit | `710923956d1daf71755b34d132931872e7fbaf4d` |
| Source tree | `efd33f3c429219b0a0d90e2e02bd59efce730b53` |
| Workflow | [run 48577258015, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48577258015) |
| Job | [149261025426](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48577258015/job/149261025426) |
| Trigger and branch | `workflow_dispatch`; `codex/continuation-level-class-b88d` |
| Audit source Git blob | `129f2230a5a973ab508323ed2588f49c1ac2811b` |
| Contribution manifest Git blob | `4abf202bc3ab2b31c56cfc43d79f4a16f439f066` |
| Independent structured verification | `f479366d7d01ff6145c9232e9de5c71f72cb2ccf` |
| Complete lossless fresh audit packet | `75a6dcb9a4128092eb0c5e7efe2346388a29b3dc` |
| Root's standalone validator | `76ed304f8f9d5c9a9bd985bf5e4a57fa562267fe` |
| Semantic public/body packet | `f9d46e3b6e6494f0ebf633c084fd700e2eb63136` |

I independently fetched the complete terminal job log through the GitHub job-log API, read the run/job metadata, and fetched the reviewed sources from the exact source commit. The retrieved raw log contains 1,728,509 characters and 2,974 lines. Its independently computed UTF-8 SHA256 is:

`85a3f2d2d7c9cb7f9c38e48d03ead52d12bd906af53b11096ee8d5090a2a09a2`.

Its Git content address, independently reported by the root and bound to the same bytes, is `71533b71d27d58aa03d1297949ed5a0b789d2d82`. Canonical raw-object storage is managed separately by the build agent. This review binds the directly retrieved content and its hashes; it does not depend on, or assert completion of, that upload.

GitHub metadata identifies the exact source commit, the same repository and branch, attempt 1, and terminal `completed/success` states for both run and job. Step 11, `Incremental build and scoped fresh checks`, completed successfully. Packaging and upload also completed successfully. The pinned full dependency checkpoint step was skipped in this run; the ordinary compatible incremental cache restore succeeded.

## Isolation of the fresh compiler phase

The log contains two complete audit outputs. I used only the second output, after the unique actual `+ lake env ... _strict` driver command. The source of this distinction is the executable command line, not an audit count or an arbitrary timestamp.

| Fresh-phase boundary | One-based raw-log line |
|---|---:|
| Unique `lake env ... _strict` invocation | 1793 |
| First direct Lean compiler invocation | 1794 |
| Last direct Lean compiler invocation, for the audit | 1822 |
| First fresh audit record | 1823 |
| Fresh `TOTAL` record | 2405 |
| Following cache-save action group begins | 2406 |

There are exactly 29 direct compiler commands and 583 audit records between that driver and the terminal fresh `TOTAL`: 612 classified lines. The independent parse found no unclassified lines, Lean errors, or Lean warnings in this phase.

Every direct compiler command:

- names an absolute source path belonging to exactly one of the reviewed 28 roots or the audit;
- uses the same pinned compiler wrapper;
- passes `-DwarningAsError=true -j1 -M10000`;
- writes both `.olean` and `.ilean` to the same private fresh namespace under `.lean-ci/runs/1796915860700662967/strict`;
- occurs exactly once for its owned module.

The complete command strings and paths are preserved in the structured verification and full lossless packet. The earlier incremental Lake phase reported 24,363 successful jobs. That number is not used as a claim of 24,363 freshly compiled modules: the independently verified fresh owned scope is the 29 direct commands above.

A Node.js deprecation warning appears later in a post-job action. It is outside the compiler phase and is not a Lean source warning.

## Exact source and configuration identity

All 29 source files were fetched independently at the exact source commit. I computed their UTF-8 SHA256 hashes and compared each hash with the source map printed in the job's plan. Every hash matches. The owner modules, audit module, source paths, and root sets also match the reviewed manifest exactly. The structured verification contains all 29 Git blob identities and computed/expected SHA256 pairs.

| Configuration/source component | Git blob |
|---|---|
| `lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `lakefile.toml` | `8ca984471b85e5b56644f7aa12d55f988beb7f58` |
| `lake-manifest.json` | `91cb985e775b02a98ea5f72c4c696893702c6e03` |
| `tools/lean/ci.py` | `e54aab6a61d786c96d0ea94301f92240e4296ae5` |
| `tools/lean/lean_gate.py` | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` |
| `.github/workflows/lean-ci.yml` | `e0b977163e7c0807ed16a601cce58e8fb57b4c06` |

The exact toolchain file specifies Lean `v4.36.0`. The installed compiler log identifies commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The package lock binds Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and TauCeti to `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`.

I independently read the controller and compiler gate at the source commit. The contribution path enables fresh checking after a successful ordinary Lake build. The fresh namespace excludes every owned module's existing outputs and companion artifacts, fails if such an output leaks in, places the fresh namespace first in `LEAN_PATH`, and compiles owned roots in import order. Source hashes are checked against the plan, source/import artifacts are checked for stability around compilation, and borrowed artifacts are checked for stability after the phase. The compiler gate forwards the actual Lean arguments and adds resource limits only. The controller propagates a nonzero fresh result.

These source mechanisms, the 29 logged direct invocations, their private output paths, the complete subsequent audit, and the successful step jointly establish fresh scoped acceptance. I did not independently download and re-hash the compiler binary or checkpoint archive in the offline local environment.

## Exhaustive actual-origin and Std3 audit

The accepted audit source uses the full Lean environment with exporting disabled to enumerate constants. It selects a declaration by `getModuleIdxFor?` and the actual source module, rather than a declaration-name prefix. Each of the 28 owners is imported directly both publicly and with `import all`.

For each required public declaration, the audit checks actual owner, declaration kind, exported visibility, and absence of a private name. For every actual-origin declaration, including private and generated declarations, it invokes `Lean.collectAxioms` recursively through proof/definition dependencies. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

The audit checks every elaborated type for metavariables, free variables, and loose bound variables. It also checks the sole required public definition body for those closure conditions. Its pretty-printer settings enable deep terms and proof output with a large step budget, and it rejects omission markers. I checked the actual emitted strings as well: no required type or body is empty or contains an omission marker, and no forbidden axiom is present.

The final record counts are:

| Record kind | Count |
|---|---:|
| `PUBLIC` | 55 |
| `CONTRACT` | 1 |
| `AXIOMS` | 498 |
| `ORIGIN` | 28 |
| `TOTAL` | 1 |

The required public declarations consist of 54 theorems and one definition. The 498 actual-origin declarations consist of 155 theorems and 343 definitions. The required definition is `JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding`; its complete elaborated body is present in the `CONTRACT` record.

I independently checked:

- uniqueness of all 498 actual-origin declaration names and all 55 required public names;
- exact equality of the actual-origin module set and the reviewed manifest owner set;
- every required head's owner, kind, visibility, and required-public flag;
- equality of each `PUBLIC` type and fingerprint with the corresponding required `AXIOMS` record;
- every declaration's recursive axiom list against Std3;
- per-owner counts and recursive axiom unions recomputed from the individual records;
- aggregate counts and axiom unions recomputed from those owner records;
- exact lossless equality of every independently parsed fresh record with packet `75a6dcb9a4128092eb0c5e7efe2346388a29b3dc`.

The independent parser preserved numeric JSON lexemes as decimal strings before comparing fingerprints. It stripped only ANSI escapes and the GitHub timestamp prefix, selected the phase from the actual driver command, and parsed only anchored audit-record prefixes. It did not use the root validator to determine the acceptance result.

### Counts by actual source module

All module names in the table have prefix `JainFirst.Unconditional.ContinuationLevelClass.`.

| Module | All declarations | Private | Exported | Required public |
|---|---:|---:|---:|---:|
| CompactReferenceSquareHomotopy | 4 | 2 | 2 | 2 |
| EmbeddedBoundaryNodeContraction | 7 | 6 | 1 | 1 |
| BoundaryDiscContinuousExcision | 9 | 7 | 3 | 2 |
| BoundaryDiscUpperExcision | 6 | 5 | 1 | 1 |
| ConfinedBubbleFreeMatchedClass | 16 | 9 | 7 | 2 |
| MovingCoefficientRetracts | 34 | 15 | 19 | 6 |
| MovingBubbleFreeClassReadout | 41 | 40 | 1 | 1 |
| ActualParentReadbackAfterApproximatePatches | 11 | 9 | 2 | 2 |
| NativeBoundaryDiscLeaf | 15 | 8 | 7 | 2 |
| ActualForestSlowRadiusDiagonal | 20 | 17 | 3 | 3 |
| InteriorLeafHomotopy | 1 | 0 | 1 | 1 |
| InteriorLeafActualSurgery | 9 | 8 | 1 | 1 |
| InteriorFixedSphericalLeaf | 6 | 5 | 1 | 1 |
| InteriorActualForestSphericalLeaf | 7 | 5 | 2 | 1 |
| OriginalMovingVacantPaddedMass | 48 | 46 | 2 | 2 |
| OriginalMovingOccupiedUniform | 37 | 35 | 3 | 2 |
| OriginalMaximalAttachmentCoverage | 4 | 3 | 1 | 1 |
| OriginalMaximalAttachmentAtom | 33 | 32 | 2 | 1 |
| OriginalNoAtomSmallMass | 17 | 14 | 3 | 3 |
| OriginalForestNearestRetention | 37 | 32 | 5 | 5 |
| OriginalOccupiedExceptionSources | 5 | 2 | 3 | 3 |
| OriginalNearestProbeGeometry | 15 | 12 | 3 | 2 |
| OriginalNativeInteriorDiscWholeMark | 12 | 11 | 1 | 1 |
| OriginalInteriorUnrepresentedWholeMark | 24 | 23 | 2 | 1 |
| OriginalBoundaryAttachmentFill | 31 | 28 | 5 | 3 |
| OriginalPlaneAttachmentFill | 14 | 12 | 2 | 2 |
| NativeBoundaryGraphLeafExcision | 17 | 15 | 2 | 2 |
| NativeInteriorGraphLeafExcision | 18 | 17 | 1 | 1 |
| **Total** | **498** | **418** | **86** | **55** |

Private and exported flags are not disjoint. Six private generated equation theorems are also present in the exporting environment. This explains why 418 + 86 exceeds 498; it is not an inventory mismatch. There are 80 nonprivate declarations. The six overlapping declarations, each included in the recursive audit, are:

- `_private.JainFirst.Unconditional.ContinuationLevelClass.BoundaryDiscContinuousExcision.0.JainFirst.StripCompactness.complexStrip.eq_1`
- `_private.JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform.0.JainFirst.StripCompactness.affineFootprint.eq_1`
- `_private.JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom.0.JainFirst.StripCompactness.complexStrip.eq_1`
- `_private.JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark.0.JainFirst.StripCompactness.affineFootprint.eq_1`
- `_private.JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill.0.JainFirst.StripCompactness.affineFootprint.eq_1`
- `_private.JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill.0.JainFirst.StripCompactness.complexStrip.eq_1`

## Checkpoint artifact and evidentiary limits

GitHub artifact metadata identifies [`lean-checkpoint-1`, artifact 16420379706](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48577258015/artifacts/16420379706), attached to this exact run and source commit. The API reports an outer ZIP size of 3,871,617,192 bytes and SHA256 `40d922a43cdedc5685b3636d7ec606633d1d11d27a95e62e1812620e7d0da6fd`. The logged inner checkpoint pack contains 106,869 files, has 3,871,616,834 bytes, and SHA256 `c22d11a6aa2c08079cbff7f8776bf89b2adc55a7f9ef5403e0a17bf5f54b91b4`.

Those archive figures are independently read API metadata and logged pack results. They are not a claim that I downloaded or re-hashed the archive. The source-bound execution review stands on the complete independently retrieved terminal log, exact source/controller inspection, hash-matched plan, direct fresh compiler commands, and complete executed audit.

The acceptance conclusion applies to the actual compiled statements and their explicit hypotheses. It does not erase the remaining full-forest recursion and junction-accounting obligations, and it does not include subsequent isolated draft modules.
