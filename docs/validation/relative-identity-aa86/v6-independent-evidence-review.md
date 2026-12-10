# Independent review of v6 bounded compiler evidence

## Verdict and exact scope

The reviewed evidence is genuine incremental compiler feedback for proof source `193c60d08219743fc2ba860c5f354a3ea880b15f`. It is not a fresh acceptance of the adopted or consolidated contribution.

The completed helper run [48464064591](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48464064591), attempt 1, used helper commit `676a443ffa956315c089ea9ee7aa2ce52ee5dba7` and concluded **failure**. Its immutable proof scope was the original nineteen implementation roots plus the requested Audit. The three bounded dependency stages passed. Five owned modules passed incremental checks, five failed, and nine were blocked by their import boundary. The complete external boundary did not pass, so the full fresh contribution check and exhaustive Audit were not run.

The later active adoption at `576335567cfbab6c7ae0edb553759626f8b4b704` and source-preserving consolidation at `0cce87a1722ee14416f90dee1ae68d68a1dd68fc` are separate source states. Their target is fifteen implementation origins, 89 public heads and thirteen expanded definitions, with Audit as a sixteenth root. This v6 run does not certify that target. The original blueprint action remains Open.

## Authenticated status packet

The independent review re-fetched live GitHub metadata, hashed the complete small ZIP, checked its member inventory and confirmed that the extracted bytes match the ZIP members.

| Item | Identity |
| --- | --- |
| Status artifact | `16364361517` |
| Artifact name | `identity-cache-aa863-checkpoint-status-48464064591-1` |
| ZIP bytes | `11129` |
| ZIP SHA256 | `d2e9c352e49241a539d34e483f9ff125ca5e0005bf3fe1ab747791140e8e90b5` |
| Guard SHA256 | `e789e30e47ec0e3fd5fe17ef50caecdd48d50cc856cbcb2a4f599d354783e6d7` |
| Checkpoint-pack JSON SHA256 | `b92e41f5ea04d5393ae9daa82d2dfba80461a9c576172b35c61655a790b0c840` |

The ZIP contains exactly `guard.json`, `checkpoint-pack.json` and `checkpoint-pack.log`. The guard binds the proof source, compiler identity, complete reviewed source set, requested roots, exact plans and diagnostic-log hashes.

## Source and common-controller binding

The independent review compared the guard with the v6 helper's immutable control data and recomputed all 49 reviewed project-source Git blobs and SHA256 digests. The records comprise nineteen implementation modules, Audit, and the 29 bounded dependency roots. Sources now archived after consolidation were compared with their preserved original bytes; the original Audit was compared with its earlier committed snapshot.

All 49 records agree. The five pinned project/controller files also agree:

- `lean-toolchain`
- `lakefile.toml`
- `lake-manifest.json`
- `tools/lean/ci.py`
- `tools/lean/local_ci.py`

The compiler identity reports Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and compiler SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. Its three-file project-configuration dictionary is consistent with the project subset of the five-file control dictionary. The common controller identity was not changed to obtain these results.

## Selected diagnostic files and their integrity boundary

The large proof-evidence artifact is `16364148010`, named `identity-cache-aa863-bounded-evidence-48464064591-1`, with GitHub-reported size `946488609` and SHA256 `08191f7cee3c50efc3165542eeaf63efbfcd328e6d69933e9fc55be5008e9ef6`.

The complete large ZIP was **not** downloaded and hashed locally. Selected reports and diagnostics were extracted by bounded range reads. Their ZIP member CRC checks were performed during extraction; this review additionally bound every relevant selected build log, plan and probe log to the hashes in the fully authenticated small guard.

Specifically, all thirteen executed build-plan/build-log pairs and all 23 native no-build probe logs match the guard. For each of the thirteen builds, the common run's `plan.json` and the plan embedded in its `summary.json` agree exactly with the guarded plan. Their source commit, requested roots, absence of an incremental Audit, compiler/configuration identity and status agree with the guard.

This is a per-file, authenticated-guard integrity claim. It is not a whole-large-ZIP digest claim.

## Actual compiler results

| Bounded dependency stage | Explicit roots | Common result |
| --- | ---: | --- |
| readout-radius | 5 | incremental-build-passed |
| moving-readout-gauge | 16 | incremental-build-passed |
| relative-section | 8 | incremental-build-passed |

The five successful owned incremental checks were:

| Module | Common run |
| --- | --- |
| IdentityNative | `1796873852193405415` |
| ReferenceGauge | `1796873869500222590` |
| ReferenceReadout | `1796873878105129405` |
| ReferenceRadius | `1796873888559438591` |
| SameTube | `1796873899287259729` |

The five failures were:

| Module | Common run | Relation to consolidated route |
| --- | --- | --- |
| CertifiedTransfer | `1796873708595458145` | Retained implementation |
| IdentityCoefficientFeatures | `1796873844961277342` | Preserved research source, outside active route |
| IdentityNormalization | `1796873859498714590` | Preserved research source, outside active route |
| MovingIdentity | `1796873909360543209` | Retained implementation |
| ReferenceMoving | `1796874297727091362` | Retained implementation |

Nine other old owned roots were blocked before compilation. The guard reports `inputs_stable: true`, `complete_non_owned_boundary: false`, `status: compiler-failed`, and `acceptance: incremental-feedback-only-full-action-unchecked`. Its `full_fresh` field explicitly says `not-run`.

A successful incremental result may reuse an admitted native artifact; it is not evidence that an owned module was freshly compiled in an isolated namespace. That distinction is preserved here.

## Diagnostics supporting the current repairs

The authenticated CertifiedTransfer build log has SHA256 `bd5c9f9ad2361123b744220151515277f77ffad08d76d3be9234bcdf02b0fc66`. It reports six unused section assumptions on the first residual theorem, deterministic heartbeat exhaustion in `realizedRestriction_of_certifiedSection`, an unqualified `nativeLiftedCollarForm.prod`, and unknown `D` references in a later dependent variable block.

The ReferenceMoving log independently reports the same later-variable dependent-notation problem without the form-name error. Therefore the variable-block problem is not dismissed as only a cascade from the form name.

The authorized source repairs remove only the compiler-listed unused assumptions from that theorem's elaboration scope, increase one local elaboration budget, qualify the existing form owner, and expand dependent local notations to their original explicit indexed types. No Jets instance change is justified by the actual Transfer log, and none was made. These repaired bytes require a new pinned compiler run; the old failures do not establish that the repairs pass.

## Native checkpoint is dependency progress

The independent review also re-fetched live GitHub metadata for native artifact `16364940064` and confirmed its exact helper/run, completed-failure producer, size `3607579943`, and GitHub digest `ad3eb1cb812755e7649541979d64c5239bae600a32b7092849ccebedd3ee7bb3`.

The authenticated small pack report records inner checkpoint size `3607579585` and SHA256 `1a76ea1f1d73b6a5bfbc4da70dd49f69fe4c9ba6a0c5ed038fe8c7bd3aff0251`. The native checkpoint was not downloaded or admitted by this reviewer. A later receiver must verify the complete outer and inner archive digests, exact producer marker, source and compiler/configuration identity, and the unchanged common restorer's member checks. Its admissible role is preserved dependency progress from a failed diagnostic run, never proof acceptance.

## Remaining acceptance work

Acceptance of the repaired consolidated source requires a new immutable source pin, qualified external imports, all fifteen owned incremental checks, the unchanged common fresh run for exactly fifteen implementation roots plus Audit, and current-head source/output/import receipts. The exhaustive Audit must cover the actual fifteen origins, all 89 public types, all thirteen expanded definitions, every generated/private declaration assigned to those origins, and recursive axioms limited to `propext`, `Classical.choice`, and `Quot.sound`.

Independent transcript, source-provenance and original local-section contract review remain separate from the runtime consistency verifier. This document does not alter blueprint status or replace any original prerequisite.

## Reviewer boundary

This review is independent of the cache retrieval and helper implementation. Its author previously implemented supporting CertifiedTransfer and CertifiedIdentity code, so it is not presented as an independent mathematical review of those original proofs. Independent sibling review of their diagnostic repairs is recorded separately.
