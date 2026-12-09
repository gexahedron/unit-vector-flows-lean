# Independent read-only review of PR 119 prerequisite evidence

## Scope, attribution, and conclusion

Reviewer: `/root/trine_equation`, 8 December 2026, working on the separate
`face-pregluing--disc-equation-continuity` action in PR 124. The reviewer did not
author or modify PR 119's mathematical implementation, contribution manifest,
workflow, exporter, original-contract review, claim, or blueprint status.

This report reviews the completed raw evidence supplied for the prerequisite
action `face-pregluing--disc-scale-continuous-frames`, the committed independent
original-contract review, and the subsequent source/control increment. It was
performed read-only with respect to the prerequisite lane. It does not merge,
release, take ownership of, or change the status of that action.

**Finding:** the supplied completed packet already contains successful fresh
checks of all fifteen implementation roots and the audit root, together with a
successful exhaustive Std3 audit of 397 originating declarations, including
152 private declarations and all 120 required public heads. The source,
import, log, and output bindings checked below are consistent. The prerequisite's
committed original-contract review is favorable and covers the full action,
but it is still explicitly stamped as source review at `fb66c98b`, with formal
acceptance pending. This report checks the increment through `7c543751` and the
completed raw receipts; it finds no missing Lean root or unexecuted exhaustive
audit in that packet.

The outstanding distinction is therefore between **available successful
compiler/audit evidence** and **the prerequisite owner's final recorded
acceptance**. This report supplies findings for that owner to incorporate; it
does not itself mutate the prerequisite's acceptance record.

## Immutable execution and transport identities

| Item | Observed identity |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Pull request | `119` |
| Original action | `face-pregluing--disc-scale-continuous-frames` |
| PR source head | `7c5437510c8e23d97f8fcff31157587dfa9e7c5c` |
| Executed integration commit | `8d7c92793c2cdb32e3654ae0fea3f22507e66087` |
| Checked integration base | `d8dd62302ee83fb0e9c72648119048fa10d132b2` |
| Event base | `1b600651636d01100578d5cb33d41c2c0622703d` |
| Workflow run / attempt | `48146402132` / `1` |
| Hosted job | `147761454531` |
| Artifact ID | `16209155971` |
| Artifact name | `disc-scale-frames-check-2b0b-48146402132-1` |
| ZIP size | `6455072` bytes |
| Inner archive size | `6424944` bytes |
| Manifest payload size | `30205875` bytes |

Hosted references:

- Run: <https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48146402132>
- Artifact: <https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48146402132/artifacts/16209155971>
- Source head: <https://github.com/gexahedron/unit-vector-flows-lean/commit/7c5437510c8e23d97f8fcff31157587dfa9e7c5c>

The inspected extraction was
`/workspace/scratch/2b0b0222c4aa/cache-transport/fast-48146402132-complete`.
The outer ZIP was `fast-48146402132.zip` in the same transport directory. The
saved hosted-job log was `ci-48146402132-job147761454531.log`.

| Object | SHA256 |
| --- | --- |
| Outer ZIP | `03c42fa37297002de978f1d30be3535d80ce50c8d8f7b02d3097b2a6191600fc` |
| `evidence.tar.gz` | `0c677b577625001b4f0b8d2872e2d6e290f51a377aab77ce3c6fa361b3c1ed9b` |
| `manifest.json` | `513c27085e385caa9fa76fef35bc0a31402ae1df7e02419903b20a867ac75dcb` |
| `run/summary.json` | `701c1ac4ab1380dbaa17006bf938b936a9b012662a9231c05bf312bd4c04b019` |
| `run/plan.json` | `34d58b289d13e718275cfeb06cc5e143329d7c7c3e6b21b46e9b5f46a93c3118` |
| `run/strict-results.json` | `7729fcfce0bf8fa66dea7b56e06e877c204276f3b9e3382b3cd69d04249e78f2` |
| `run/strict-inherited.json` | `f055ce1e28d16ef18f4a9f4f9edeb118a9cd9c4b31787358e342c4a9337693a9` |
| Fresh `DiscScaleFrames.Audit` log | `b3e6f9782c1a3677e3c92e65300e933c7c4c0cac5d2558a904414b9e86cd9d0f` |
| Saved hosted-job log | `0bd73c1e1180232358c3015e20e08d9a2dd35bf739b14ff87113b40528191a81` |
| Committed contract review at source head | `f1fb4b2098f7f17818353dedbee85a72c8bdef3ecdc559db2485eb6be7bc49c1` |

The ZIP's digest agrees with the upload digest recorded in the saved hosted-job
log. Its three members are exactly `evidence.tar.gz`, `evidence.sha256`, and
`manifest.json`; ZIP integrity checking reported no bad member. The inner
archive digest agrees with `evidence.sha256`. The outer and inner manifest bytes
are identical.

The tar has exactly 143 regular members: the 142 payload paths in the manifest
and the manifest itself. There are no additional or repeated member names.
Every member matches the corresponding extracted bytes. Every payload's actual
size and SHA256 matches the manifest. The extraction's complete file inventory
also matches this set.

## Source, configuration, and compiler bindings

All 24 exported source/control/configuration files were compared byte-for-byte
against `git show 7c5437510c8e23d97f8fcff31157587dfa9e7c5c:<path>` and match.
These are the sixteen owned Lean files, the contribution manifest, the three
configuration files, the two common gate scripts, the scoped workflow, and its
exporter. Thus the successful owned outputs are tied to the exact PR-head Lean
sources, even though the hosted runner executed the integration commit.

The execution identity records Linux `x86_64`, Lean `4.36.0` at compiler commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake `5.0.0-src+611c117`, and compiler
SHA256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The manifest and summary identities agree; all configuration digests agree
with the exported, source-bound bytes; all strict records use that compiler
digest.

| Configuration or control | SHA256 |
| --- | --- |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| Scoped workflow | `2db949e214741fb45ae7f9e173940f127c4f0c221b7508794a030a3f540d495d` |
| Scoped exporter | `144ada669477b62a40bffabc66d50dfc54894fbb8a7a9f781cfba2d6b9dd660e` |

The full workflow path is
`.github/workflows/disc-scale-frames-check-2b0b.yml`; the exporter is
`tools/lean/disc_scale_frames_evidence_2b0b.py`.

The saved job log records successful execution of the checked-in gate that
verifies a two-parent integration, checks its second parent against the PR head,
and checks that the event base is an ancestor of the actual first parent. It
reports the integration and both base identities listed above. The plan's
`base` and `comparison_base` both equal `CHECKED_BASE_SHA`; its source commit
agrees with the manifest and recorded `GITHUB_SHA`.

This review did not newly query GitHub's run, commit, or artifact APIs. The
historical integration object was absent in both available local repositories,
so its parent relationship was not independently reconstructed from a local Git
object here. The evidence for that relationship is the saved executed gate log
and source-bound gate semantics. The local Git comparison independently binds
all exported source bytes to the immutable PR head. This report makes no claim
about a later PR head or the current overall workflow status beyond the
successful build and upload records inspected.

## Fresh-root and import/output verification

The contribution, plan, manifest, inherited inventory, and strict-result module
sets agree exactly: fifteen implementation roots plus `Audit`. Their audit
lists also agree exactly. The summary contains that same plan and records exit
code zero with status `strict-roots-passed-review-required`.

Every one of the sixteen strict records has `status = passed`, `exit_code = 0`,
and `inputs_stable = true`. Each records the real compiler invocation with
`-DwarningAsError=true` and `-j1`. All sixteen source hashes agree with both the
plan and the exported source bytes. All sixteen log hashes and all 96 fresh
output hashes were recomputed and match their records.

The inspected unchanged common gate excludes every owned module's existing
outputs from its fresh private namespace, orders owned dependencies, invokes
the native compiler, and checks inputs again after each invocation. Its
inherited inventory is separate from fresh owned outputs. The reviewed packet
contains no owned basename among the 31,785 borrowed files, and the inherited
input-stability field is true.

The per-root input reconciliation checked 198 references to earlier owned fresh
outputs and 442 references to inherited project files. All hashes match. The
remaining 258 references are external toolchain/package artifacts; their hashes
agree whenever the same path occurs across records. They comprise 102 toolchain
references and 156 package references, with 77 distinct external files in total.

Borrowed project and external dependency bodies are intentionally absent from
this small artifact. This review checks their recorded hashes, internal
consistency, and the unchanged gate's before/after stability results; it does
not claim a second local compilation or independent byte rehash of bodies that
were not supplied. Fresh owned-import links and every supplied owned output
were directly rehashed.

The incremental log separately ends with a successful build. The fresh audit
output is present in its own hash-bound log and in the full fresh-driver log.
Packaging success is not being used as a substitute for these successful
compiler records.

## Executed exhaustive audit

`Audit.lean` at the source head directly publicly imports and directly imports
all declarations from each of the fifteen implementation origins. Its guard
checks the exact explicit public inventory for existence, exported visibility,
actual origin, and declaration kind. It enumerates declarations by actual module
ownership, including private and generated heads, and calls recursive
`collectAxioms` for each one. An unexpected axiom causes the command to fail.

The parsed fresh log contains 397 distinct declaration rows, fifteen distinct
origin summaries, and one aggregate summary. All row-to-origin and aggregate
counts reconcile. Every observed recursive axiom belongs to the standard three,
and the aggregate distinct set is exactly
`{propext, Classical.choice, Quot.sound}`.

| Origin in `JainFirst.Unconditional.DiscScaleFrames` | Declarations | Private | Required public |
| --- | ---: | ---: | ---: |
| `CompactCoordinate` | 16 | 7 | 7 |
| `LocalChart` | 42 | 8 | 10 |
| `Main` | 17 | 3 | 5 |
| `OrdinaryFeatures` | 20 | 13 | 7 |
| `OrdinaryProjection` | 60 | 32 | 17 |
| `OrdinaryProjectionSmooth` | 3 | 2 | 1 |
| `OrdinarySourceGauge` | 25 | 17 | 3 |
| `PhysicalTubeOrdinary` | 27 | 16 | 10 |
| `PhysicalValues` | 52 | 10 | 13 |
| `SourceActual` | 24 | 3 | 12 |
| `SourceDiagonal` | 29 | 15 | 4 |
| `SourceFamily` | 28 | 9 | 11 |
| `SourceTransport` | 20 | 6 | 5 |
| `TargetTransport` | 19 | 4 | 10 |
| `TubeTrine` | 15 | 7 | 5 |
| **Total** | **397** | **152** | **120** |

## Committed original-contract review and final source increment

The inspected committed document is
`blueprint/evidence/disc-scale-continuous-frames-20261208-2b0b-contract-review.md`
at `7c5437510c8e23d97f8fcff31157587dfa9e7c5c`. Its independent reviewer is
`/root/independent_referee`. Its stated reviewed implementation revision is
`fb66c98bceb4e9c8c68374700e16905de894af03`.

That review addresses the full original action: the same retained W and weight,
all ordinary stages including the empty stage, complete original ordinary and
local-S carriers, every fixed node and positive base scale, actual completed
source/target identifications, base identity, local forward/inverse bounds,
genuine boundary traces, literal physical values, full compactified tubes,
common regional source ball, and retention of the named maps for consumers.
It also explains that the parameter neighborhood is genuinely open in positive
scale and that no uniform conclusion at scale zero is asserted.

The following complete increment from `fb66c98b` to `7c543751` was independently
inspected for preservation of that contract:

- `LocalChart.lean` omits unused completeness instances from three statements
  and makes operator-norm nonnegativity, norm continuity, and strict base
  membership explicit. The maps, ball, neighborhood construction, and
  conclusions are unchanged.
- `OrdinaryProjection.lean` makes a local definitional equality explicit and
  proves equality of the same exterior projectors through equality of their
  original spanning-map ranges. No projection, plane, or extra equality premise
  is introduced.
- `PhysicalValues.lean` expands the norm-distance calculation using explicit
  `dist_eq_norm_sub` equalities and omits unused instances from the compact-value
  comparison. The actual operators and the inequality are unchanged.
- `Main.lean`, `OrdinarySourceGauge.lean`, and `SourceActual.lean` increase
  elaboration heartbeat budgets. These changes do not modify theorem premises
  or selected witnesses.
- The workflow verifies the exact checked integration and plans against its
  actual first parent. The exporter requires and records that checked base.
  These changes strengthen provenance binding; they do not relax fresh checking
  or the exhaustive audit.

The common `ci.py` and `lean_gate.py`, normal Lean workflow, contribution
manifest, and `Audit.lean` are unchanged in this increment. The additional
contract-review text remains explicitly source-only; it does not purport to
consume the now-available final receipts.

No changed W, weight, frame family, original carrier, geometric premise, or
weakened conclusion was found in the increment. No manuscript amendment is
indicated. The action supplies local positive-scale comparison of retained
completed sections and physical realizations. It does not itself prove the
nonlinear equation continuity pursued by PR 124, a right inverse, a correction,
a zero-scale collar, compactification, or the differential-square identity.

## Exact remaining acceptance distinction

The prior independent original-contract review explicitly asks for a final pass
on the exact implementation increment, all sixteen fresh-root receipts, the
executed exhaustive audit, and their source/run/attempt identities before
recording the action as proved. The final increment and supplied raw packet have
now been inspected in this separate report, with the provenance limits stated
above. The successful compiler and audit data must no longer be described as
missing from the supplied packet.

The prerequisite owner still needs to incorporate or independently reconcile
these findings with its final original-contract/evidence acceptance record,
confirm any additional current hosted-run or integration metadata required by
its acceptance process, and publish its own narrowly scoped evidence/status
update. This report leaves that owner and action untouched. A later source or
integration change must be assessed against the repository's normal gates;
this evidence is identified with the immutable source and execution above.

## Owned Lean source digests

All paths below are under `JainFirst/Unconditional/DiscScaleFrames/` and were
verified both against the payload and the PR source head.

| Source | SHA256 |
| --- | --- |
| `Audit.lean` | `95c6058a3efa7e29ad73b6b0e71e85c92b73dbef09123e42f5013ebeed803240` |
| `CompactCoordinate.lean` | `e606f7282b3e296787f49f24fea8629a037b068c9249563434ee4830c85e1148` |
| `LocalChart.lean` | `430e71aa47d314289fbe53fb8092be80dab9f7b728e9bb628ce237331fe43757` |
| `Main.lean` | `f4c2237029d5e627726b543a29944dadd43f6c6b8f8c75cc214ccdccdb35ba1a` |
| `OrdinaryFeatures.lean` | `cdaed3cab67c87d7ed56595e53aefd7b2f0bb1045acf079c597a8e2943f2c051` |
| `OrdinaryProjection.lean` | `03d76ee0e20a7251cff019163a3d06b3d896952168da7c5ac95ed157e5b27c35` |
| `OrdinaryProjectionSmooth.lean` | `0df0260d445e29b4c65d041736fb379e9e2e5629551f02b51ce023717d802e20` |
| `OrdinarySourceGauge.lean` | `461c4eace14e203ca0284b9db794382b6a44984e957173b8dccff101491cc23f` |
| `PhysicalTubeOrdinary.lean` | `bd54155919d72628e3bcf8a6b8bfff22e6043bcc94c78c72185055e8f6cf3938` |
| `PhysicalValues.lean` | `1b2198c72809780f36a99f6c8a0d1b49630c71b46e33bd3b04c0aa1e7e15b0a7` |
| `SourceActual.lean` | `a6d91a2dfaea45377c1e20bf99ea32043ba8d299723232d18f9f663a55be272a` |
| `SourceDiagonal.lean` | `de3b9cd3a68893c093df71d290f184b50cf1815be117e082d229606a131589b3` |
| `SourceFamily.lean` | `3892129da7a99fa349a138a7d01637e2a9cb0ce3f4d92c976535a6e3c9cbed0e` |
| `SourceTransport.lean` | `24f6958b2c9cf1d7d03cb2b3790caded3b5f1ebce1f9bbe9ec48380f916ac17b` |
| `TargetTransport.lean` | `0a448a05813b5a9251fd88e8303d6c89bb44545b20b5a22918bf58f667127b29` |
| `TubeTrine.lean` | `cfdb2dd3e0c9e7a8dfc5cc04313d9e2b90fbd36caae641a7c23b4c4f737c0eca` |
