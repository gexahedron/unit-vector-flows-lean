# Independent review of the three-root core retry packet

## Decision

**Accept this immutable packet as compiler progress for exactly
`LocalDimension`, `StratumTransport`, and `OpenChart`.** All three successful
records bind the unchanged source to the pinned compiler, actual imported bytes,
complete six-output tuples, and successful logs. The packet also preserves both
earlier failed invocations. Sixteen of the contribution's nineteen owned roots
still have no successful record in this packet, including `AuditD032`.

This is not acceptance of the complete native interior-stratum action. The
remaining native geometric implementations and exhaustive audit still require
fresh successful checks. The original seven prerequisite edges remain intact;
the open trine-selection prerequisite is not discharged by these topological
lemmas. See `original-contract-review.md` for the separate mathematical review
and `progress-localdimension-review.md` for the original one-root packet.

Reviewer: independent `math_scout` agent, which authored none of these Lean
implementations, the audit, the compiler driver, or the exporter. Review date:
2026-12-09. I inspected the archive with independent `tarfile`/`hashlib` code and
compared it with Git, actual raw-run bytes, and two read-only Lean dependency
probes. I did not invoke the exporter as its validator or rerun proof elaboration.

## Exact packet and source identity

| Item | Identity |
| --- | --- |
| Archive | `progress-core-retries-1796833235598429913.tar.gz` |
| Archive length | 145,182 bytes |
| Archive SHA-256 | `bcdfe940a7d565aec67fe15df222ffb2f5899f4289b7faeb8fa575f16d48a2ae` |
| Sidecar SHA-256 | `fd7092f034b22a53fa8a1781416c0c1f5a9487100f8885067f4346067a9ff337` |
| Export snapshot / HEAD at review | `bae16df8dcd1e173ed39fc311b23a9b0e53f109e` |
| Exporter SHA-256 | `9b0fb7b78b743bbf71c245740b166d396db2be75bb4f8cae5d8cf600b6f03fc0` |
| Successful retry driver SHA-256 | `4f061451e0f13068e691258df9758f4fd7680f71612e53222a11028c02bddb80` |

There are exactly forty-five unique, safe regular-file archive members: the
forty-four hash-listed payloads and `index.json`. Every payload hash matches;
the sidecar's archive size/hash matches the actual archive; and removing only
its outer archive fields gives exactly the embedded index. The contribution
manifest matches the current manifest byte-for-byte. The three distinct
successful owned modules and sixteen remaining modules are the exact set
difference computed from its eighteen implementation roots plus one audit.

All three archived Lean sources and the five configuration/checker files match
their working-tree bytes and Git blobs both at the export snapshot and at the
original baseline `b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd`.

| Source basename | SHA-256 |
| --- | --- |
| `LocalDimension.lean` | `8083a8234f7f403e039d1b402e62ebee8a66e4fa0628ca1c61a4dedf755f1fd9` |
| `StratumTransport.lean` | `5bb8c12d942ad330a3d84c04622d80354c408f4c2d3cf60ef383db4f49f38c9d` |
| `OpenChart.lean` | `45ce4039a487bc921cfa699562ef076138292a3cbb2663f6b40aa99310b7397c` |

The source directory is `JainFirst/Unconditional/NativeInteriorCharts`. No
mathematical source or theorem assumption changed to obtain either retry pass.

## Successful invocations and preserved failures

Raw runs are under `/home/agent/jain-d032/build/`.

| Module | Raw run | Outcome | Resource flag | Recorded seconds |
| --- | --- | --- | --- | ---: |
| LocalDimension | `1796831012238506705` | passed, exit 0 | `-M4000` | 551.7351245880127 |
| StratumTransport | `1796831012238506705` | failed, exit 247 | `-M4000` | 682.6167685985565 |
| OpenChart | `1796831012238506705` | failed, exit 247 | `-M4000` | 664.187507390976 |
| StratumTransport | `1796832555398691812` | passed, exit 0 | `-M2000` | 643.8314027786255 |
| OpenChart | `1796833235598429913` | passed, exit 0 | `-M2000` | 200.49520635604858 |

Each archived plan, qualification, driver, and complete result file is exactly
equal to its originating raw-run file. All five records report stable inputs.
The two failures have empty logs and no output companions; they are represented
as failures, never counted as completed roots. Their exit code alone is not a
diagnosis of the underlying resource or process event. The later successful
checks establish success for the unchanged sources without erasing that history.

The exporter change explicitly carries failed owned records and distinguishes
failed dependencies from successful owned roots. This packet has two failed
owned records and no failed dependency record. Its three success summaries and
two failure summaries are exact projections of the raw result records. It makes
no full-action, all-roots, or completed-audit claim.

## Compiler, imports, and output verification

The executable is the pinned Lean 4.36.0 compiler at
`/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain/bin/lean`, SHA-256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The result, qualification, packet index, and independently hashed executable
agree. Every invocation contains `-DwarningAsError=true` exactly once and the
literal source and private output paths for its own run. The gate preserves
these arguments and applies the same recorded resource limit. Its bytes and
the common checker bytes are unchanged from the baseline.

I independently rehashed every recorded import in all five invocations: 132
recorded import-artifact checks in total. Both successful retries have exactly
twenty-five recorded direct-import artifacts. Running the compiler's read-only
`--deps` probe in each archived environment and independently enumerating the
resolved companions reproduced each complete twenty-five-entry map. These
consist of the actual `LocalDimension` outputs, `Init`, and the corresponding
Mathlib homeomorphism module's companions.

The six imported `LocalDimension` hashes in each retry equal the six successful
outputs in the original run, which are also included in this packet. Thus the
new checks consume the very `LocalDimension` result reviewed earlier. This is
reuse of an unchanged checked dependency; each newly requested root was compiled
fresh in its own run.

I also rehashed all seventy-two inherited-artifact/source expectation entries
in each retry qualification. Their one inherited project module is exactly
`LocalDimension`. No peer diagnostic candidate was used. The recorded private
package views supply three previously authenticated external modules without
writing the shared package trees. Both raw retry summaries report exit zero and
stable inherited inputs. This small packet records the external qualification
bindings; it does not embed or claim to freshly compile the complete transitive
package environment.

All five archived logs equal their raw logs and are empty, with the standard
empty-file SHA-256. The successful compiler records, complete outputs, and
source `#guard_msgs` checks provide the relevant evidence; an empty log by itself
would not establish success.

Each successful output key set is exactly `.olean`, `.olean.private`,
`.olean.server`, `.ilean`, `.ir`, and `.ir.sig`. For all eighteen successful
outputs, the archived bytes, raw bytes, and result hashes agree. The twelve new
output hashes are:

| Root | Suffix | SHA-256 |
| --- | --- | --- |
| StratumTransport | `.olean` | `5858c9e252fe18cba14d73b908cebcaa8e072facca48eb9cc004e8f7e305c867` |
| StratumTransport | `.olean.private` | `88c9532244a7d185983ce8aaef7a9efaaa29b87384dbda795854ee8c75957ef7` |
| StratumTransport | `.olean.server` | `f2a025101524ba19969d43bf0f93fbb699dc8a7d7602b30ab6d4c82fbad8488e` |
| StratumTransport | `.ilean` | `95dc4cd43ebfd1743dd9ab8043f55c725566b5f87d90553771419097e78ca3ec` |
| StratumTransport | `.ir` | `2a6692fe79e5a9629a49ac6f95222f45add4f86056410228fb39843b0cbb5428` |
| StratumTransport | `.ir.sig` | `adaf4cca7234fdfd6da6d69f01797862c39fd432d6e6405d62b9020fb15517f1` |
| OpenChart | `.olean` | `42be97b1aeabb02283676b7c7f106e0bf91d2af11f8dad7d34c742a6b45c41ec` |
| OpenChart | `.olean.private` | `3e58bf3beccc9dae199a17e636b827e2eb0061317f37d99a720960cf004524ae` |
| OpenChart | `.olean.server` | `277d5cb1cedfcb065db6214d6be30e4d6e3391c680a8bbfcae81e0e671ef4c06` |
| OpenChart | `.ilean` | `521d32b159ae9af955ca3d5ac34e622ed7aeaa6f8297a4f19ac7a7b3516dafee` |
| OpenChart | `.ir` | `60cbc1fdc0b12b2fe12488aeb6c897e448fee04a9f0cfcf6b6269d1db7476a6f` |
| OpenChart | `.ir.sig` | `5661f4678388545de266aa8392a871534780d617478e9f659c7c7f13d9917513` |

## Mathematical types and scope of the new passes

I reread the exact source declarations and bodies. This is source-type review;
the comprehensive elaborated-type/body inventory still belongs to the pending
`AuditD032` check.

`localOpenModel_homeomorph` proves invariance of `LocalOpenModel` under the
given homeomorphism. Its neighborhood may be non-open, as allowed by the
original definition. The private forward lemma transports that actual
neighborhood through the homeomorphism rather than changing the predicate.

`classwiseLocalIntervalHomeomorph` takes the original homeomorphism `e : X ≃ₜ Y`,
a class map `g : X → C`, and a class `B`. Its codomain class predicate is literally
`g (e.symm y) = B`. Given the explicit equivalence between the local interval
predicate and a predicate `P` on that class fibre, it restricts the same
homeomorphism first to the class and then to the stratum. Both restrictions use
`Homeomorph.subtype`, so the maps and induced subspace topologies are retained.
The equivalence supplied as `hP` is a hypothesis of this generic transport
helper; the native index-two equivalences needed to instantiate it are separate
implementation roots, not consequences newly asserted by this packet.

`localOpenModel_of_actual_chart_composite` takes two actual
`OpenPartialHomeomorph`s `f : X ⇌ Y` and `g : X ⇌ K`, a common source point `x`,
and an open class subset `B` of `Y` containing `f x`. It composes the inclusion
of that open subset with `f.symm.trans g` and obtains the local model on the
subtype `B` with its induced topology. Its hypotheses require both source
memberships and openness of `B`; it neither assumes a finished local model nor
proves native class openness by itself. That latter fact remains the role of
the independently source-reviewed class-openness roots.

All three public declarations just discussed have source-local guarded axiom
reports listing only `propext`, `Classical.choice`, and `Quot.sound`; the successful
warnings-as-errors compilations check those guards. They do not replace the
pending exhaustive actual-origin scan, full definition-body inventory, or the
fresh native geometric checks. The packet is a concrete, reusable advance in
the core topological portion of the action, with the remaining acceptance gates
preserved.
