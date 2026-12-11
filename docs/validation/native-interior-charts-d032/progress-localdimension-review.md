# Independent review of the first LocalDimension compiler progress packet

## Decision and scope

**Accept this packet as exact, narrowly scoped local compiler progress for
`JainFirst.Unconditional.NativeInteriorCharts.LocalDimension`. It does not
establish completion of the native interior charts action.** The immutable packet
contains one successful compilation record, its source, command, empty successful
log, and all six compiler outputs. Every checked byte and binding described below
matches. The contribution has eighteen implementation roots and one audit root;
the packet correctly lists eighteen owned roots still without a successful record
in this packet. In particular, `AuditD032` has not been compiled by this evidence.

Reviewer: the session's independent `math_scout` agent, which authored neither
the implementation, `ConsumerD032`, `AuditD032`, the compiler driver, nor the
progress exporter. This review used an independent Python `tarfile`/`hashlib`
inspection and direct comparisons with Git and raw run files. It did not invoke
the exporter as its validator and did not rerun proof elaboration. The read-only
Lean dependency-discovery probe described below was run separately.

This document reviews compiler evidence, separately from
`original-contract-review.md`. Neither document alone is action acceptance or
authorization to call the theorem unconditional. No blueprint metadata, paper,
implementation, or audit was changed during this review.

## Exact evidence identity

Review date: 2026-12-09.

| Item | Exact identity |
| --- | --- |
| Action | `ordinary-low-dimensional-compactification--boundary-interior-charts` |
| Archive | `progress-localdimension-1796831012238506705.tar.gz` |
| Archive length | 64,052 bytes |
| Archive SHA-256 | `b3791e59a1fa486164e24e0bedb43532cfbd108205764b1d62d7b5c2f5ae904c` |
| Sidecar receipt | `progress-localdimension-1796831012238506705.tar.gz.json` |
| Sidecar SHA-256 | `212124b32c97832d711d5c4823f614ed8f8e27ab67c7727ef288c5a11d71678f` |
| Raw run directory | `/home/agent/jain-d032/build/1796831012238506705` |
| Plan source commit | `b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd` |
| Export snapshot commit | `7db3736d5173ddd647dcea77ec7c99486326985a` |
| Durable source/evidence commit | `9c37083428643bedb3416bcb1e46137ddbb0c618` |
| Checkout HEAD at review | `b4fefc19db376bf5eac3f073d6968cba7a2b9c99` |
| Exporter SHA-256 | `ca25ba135b548a6a6850f11583db3100dcf8db7e13f5a7486ed7a23da756ab9a` |

The archive, sidecar, and exporter bytes agree exactly with their tracked files
at the durable evidence commit and the checkout HEAD. Each of the six archived
source/configuration/helper files also agrees exactly with its current working
tree file and its Git blob at the plan, snapshot, and durable evidence commits.
The differing commits therefore do not hide a change to the checked source or
configuration. The exporter is
`tools/lean/native_interior_charts_evidence_d032.py`.

## Archive and ownership checks

The archive contains exactly nineteen unique regular-file members. There are no
absolute paths, parent traversals, symbolic links, or duplicate names. Eighteen
members are listed in `index.json` under `files_sha256`; the nineteenth is
`index.json` itself. Independently hashing every listed payload reproduces all
eighteen hashes. The sidecar's archive length/hash are correct, and deleting only
its three outer archive fields gives exactly the embedded index. Thus the outer
archive hash binds the index as well as the payload.

The eighteen hashed payloads comprise the contribution manifest; raw driver,
plan, qualification, and result snapshot; one log; six output companions; the
Lean source; and five configuration/checker files. `contribution.json` agrees
byte-for-byte with
`ci/lean/contributions/native-interior-charts-d032.json` in the working tree and
at the export snapshot. Its nineteen distinct owned modules consist of eighteen
implementation roots plus `AuditD032`.

The embedded result snapshot has exactly one record and no completed audit
record. Its module is the owned implementation root `LocalDimension`, its
status is `passed`, its exit code is zero, and `inputs_stable` is true. The index's
one summary record is exactly the projection of that raw record onto module,
run, source hash, and elapsed time. The index's eighteen remaining modules are
exactly the manifest's owned set minus that one module. Neither a requested root
in the plan nor a qualified dependency is counted as a successful compilation.

The raw plan requested `LocalDimension`, `StratumTransport`, and `OpenChart`.
These are also exactly the qualification's `fresh_modules` and
`requested_roots`. The qualification reports no inherited project source,
project artifact, or project dependency-origin entry for this small run. The
other sixteen contribution roots were not requested by this plan; their
absence from this progress packet is explicit.

## Source, configuration, and compiler binding

The source hash agrees in the actual archived bytes, current source, result
record, plan, and qualification:

| File | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/NativeInteriorCharts/LocalDimension.lean` | `8083a8234f7f403e039d1b402e62ebee8a66e4fa0628ca1c61a4dedf755f1fd9` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |

The driver bytes have hash
`d80aee26a92a5675fbada2cbd6a8273edd38895844b7c78a0f0610f23c2fb9f3`,
equal to `qualification.json`'s driver binding and the raw run's driver. The
plan and qualification also match their raw run bytes exactly. The driver's
configuration checks compare the three configuration files and both checker
helpers against its checkpoint provenance. I independently checked these same
five comparisons. I also rehashed the six referenced source-graph, inherited
inventory, supplemental qualification/index, and current-packet
authentication/index files against the hashes in this qualification. All match.
This confirms the referenced qualification inputs presently available in this
environment; those external packet files are not included in this small archive.

All ten package revisions in the archived `lake-manifest.json` agree with the
qualification's revision map and the actual package checkout HEADs. In
particular, the two packages directly imported by `LocalDimension` are TauCeti
at `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` and mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The actual compiler executable is
`/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain/bin/lean`.
Its independently computed SHA-256 is
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`,
matching the result, qualification, and packet index. Its version probe reports
Lean 4.36.0, x86_64 Linux, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release.

The recorded invocation is the unchanged `lean-gate` executable with
`-DwarningAsError=true -j1 -M4000`, the exact current source path, and explicit
`-o`/`-i` paths under this run's private `strict` directory. Its argument vector
after the executable is identical to the recorded `compiler_command`. The gate
bytes equal the archived helper, and its environment points `JAIN_REAL_LEAN` at
the pinned compiler. Inspection confirms that this gate preserves proof options
and appends the same `-j1`/`-M4000` resource limits when it launches Lean; no
warning, kernel, or proof-check option is weakened. The required
`-DwarningAsError=true` occurs exactly once in the recorded command.

## Imported bytes, log, and all six outputs

The record binds thirty-two imported artifact files. I rehashed every actual
file at its recorded path without trusting cached digest results. I then ran the
pinned compiler with `--deps` on the exact `LocalDimension.lean` source and the
qualification's environment. This read-only probe resolved `Init` (reported
twice by Lean),
`TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`, and
`Mathlib.Topology.Algebra.Module.FiniteDimension` to the recorded paths.
Independently enumerating each resolved dependency's artifact companions and
hashing them reproduced the exact thirty-two-entry map, with no omission or
extra path. These are the compiler's recorded direct dependency artifacts;
this packet does not contain or claim to freshly compile the whole transitive
package closure.

The successful log is a zero-byte file whose SHA-256 is
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
The archived log, raw log, and result hash agree. The successful record reports
551.7351245880127 seconds. An empty successful log is consistent with the
source's `#guard_msgs` check consuming its expected axiom message; the record's
zero exit code and output companions provide the compilation evidence.

For each output below, the archived bytes, raw run bytes, and result-record hash
all agree. The output key set is exactly the six required companions, all under
`strict/JainFirst/Unconditional/NativeInteriorCharts/LocalDimension`.

| Suffix | Bytes | SHA-256 |
| --- | ---: | --- |
| `.olean` | 16,096 | `8a33d59cacfd745b43d15ff6fae203e90cb7df41d0d17019c02095b6a37e71be` |
| `.olean.private` | 95,568 | `6bd3dc482520cee5af25d9878330c36af115d963fb6dd894beebabeeea67bf54` |
| `.olean.server` | 2,768 | `06b5e69598b872611d7f94f511e81cf62c0cc3e0306f3b86323fab5f5366986c` |
| `.ilean` | 11,425 | `7b01428dc1223d73e231d679795e333b4086b715edb6594ac293e716ef32588e` |
| `.ir` | 1,952 | `9e93b2a2701a55734c375a8899a53da54fdf9950f8c1d3aacdb9f1afa41c4e1d` |
| `.ir.sig` | 176 | `849812a409c343a275d0090448c6e2864140e2b9a6cef50290d392f6873bd7ab` |

## The live run advanced after the immutable snapshot

At review time the raw run's `strict-results.json` had acquired a second record:
`StratumTransport` failed with exit code 247. Its first `LocalDimension` record
is still structurally identical, field for field, to the archived record. The
live result file as a whole is therefore no longer byte-identical to the earlier
snapshot. This is an append of later execution state, not a discrepancy in the
accepted `LocalDimension` record. The archive's nineteen members and original
result snapshot remain hash-bound and immutable.

This review makes no diagnosis of exit code 247 and grants no success to
`StratumTransport`, `OpenChart`, the other implementation roots, or `AuditD032`.
The failed later record must remain visible in subsequent run reporting until a
separate successful fresh check supersedes it. The successful source-local
`#guard_msgs` axiom check does not substitute for the contribution's exhaustive
actual-origin audit.

## Reusable acceptance procedure and remaining gates

For later progress/full packets, repeat these independent predicates on the
new immutable bytes:

1. Rehash the whole archive and all indexed members; require a unique, safe,
   regular-file inventory and exact sidecar/index agreement.
2. Read the actual contribution manifest and derive the successful and remaining
   owned sets. Require each claimed success to have a zero exit code and stable
   inputs. Do not equate requests, qualification, or cached presence with a pass.
3. Compare archived source/configuration/helper bytes with the current source
   and relevant Git blobs. Bind the plan, driver, qualification, compiler, gate,
   environment, and literal warnings-as-errors command.
4. Rehash the recorded imported bytes; reproduce actual dependency resolution;
   compare the exact six-output key set, every output byte, and the complete log.
   Recheck referenced qualification inputs when using external caches.
5. Compare immutable records with their originating raw records. If a live run
   advanced, require exact preservation of each reviewed record and report later
   failures separately; never rewrite an older packet to erase them.
6. For full action acceptance, additionally require fresh successful evidence
   for all eighteen implementation roots and `AuditD032`, inspect the exhaustive
   audit output and complete source/body inventory, and combine that evidence
   with the independent original-contract review and current prerequisite status.

The last step is outstanding. The seven original prerequisite edges must remain
intact, and the open trine-selection prerequisite remains relevant even after
all owned modules pass. This packet warrants saving and reusing the completed
`LocalDimension` result, while preserving the explicit incomplete status of the
overall action.
