# Independent original-contract and evidence review

**Status: ACCEPTED for the original action at proof commit
`f02f13163d0743de61a7ad85c40cfc55db97dc4c`.**

Final review completed on 2026-12-09 UTC. The complete original hosted
packet passed the independent executable review, and all 58 printed full
types and five printed contract bodies were personally inspected against
the original action, inherited interfaces, and manuscript. The acceptance
is specific to the snapshot and conditional boundaries recorded below.

This review concerns only `continuation-maps--breaking-preglue-error`, whose
verbatim starting contract is in `original-action.json`. It does not promote
the action or certify any other continuation construction. The reviewer did
not author the implementation and is editing only this report, the
separate executable evidence reviewer, and its independent result file.

## Review target and evidence boundary

The declared implementation consists of the eleven modules listed in
`ci/lean/contributions/continuation-preglue-residual-20261209-39a2.json`, plus
its one audit root. The initial source inspected is proof commit
`804bd3bfcb4e96560a10115512de775ca4e94565`, with the separately reviewed local
`Compact.lean` repair whose SHA-256 is
`e69932fd17ba1d3bceaff36a21a6aee688abc321077e1bef830674e6d9b310a4`.
That initial mixed local inspection was not evidence for a single compiled
snapshot. The final accepted snapshot is now bound to the following complete
hosted run; the later repair history remains recorded below.

| Binding | Accepted value |
| --- | --- |
| Proof commit | `f02f13163d0743de61a7ad85c40cfc55db97dc4c` |
| Proof tree | `a5aca1d2b5dee986f2672cae2fd6166b4bff7cb3` |
| Controller commit | `399abc9d6dca5c268b15f92975cb2b77b5c3da51` |
| Controller tree | `3a799b9a7d124e4a992bede7134f0cfdd6a08106` |
| Provider run / attempt | `48248844443` / `1` |
| Provider strict job | `148113938160` |
| Provider artifact | `16258454438`, `continuation-residual-raw-39a2-1` |
| Original ZIP bytes | `11710249` |
| Provider ZIP SHA-256 | `99c216b746d6330488417c00e2e4b48080676b5dae0c9d28c9b40a31ff463a9d` |
| Inner evidence archive SHA-256 | `8d4cc13e99b3caf5e200a559e47158f00057c55649028356e97a893ec76c0140` |
| Verbatim original-action SHA-256 | `dcf3a1cbffa2da455e3dedb27dbfa8b2520b8cc146851fc048fc277aa13b6c93` |

The earlier run `48236704589` is diagnostic only: some roots failed and
downstream roots were blocked. No partial compiler receipt, source review,
cache hit, transport authentication, or success flag closes the action.

## Original contract review

The original action requires the L4 norm of the value at zero of the
retained restored completed continuation equation to decay exponentially,
for every required continuation problem and allowed breaking. Its positive
rate, nonnegative constant, and threshold must be fixed before the neck
length. The selected problem, original positive weight, full endpoints,
preglue, frames, phase, and correction family must be retained.

### Quantifiers and the literal equation

`ResidualDecay` in `Main.lean` has the order

```text
for the supplied T:
  exists κ > 0, exists C > 0,
    eventually R at +infinity, for every hR : T.start ≤ R,
      norm ((T.frames R hR).sectionMap 0) ≤ C * exp (-(κ * R)).
```

`CentreEstimate` in `Consumer.lean` converts this to an explicit real threshold
`R₀ ≥ T.start`, followed by `∀ R ≥ R₀` and `∀ hR : T.start ≤ R`.
This establishes the requested nonnegative constant, with the stronger
strict positivity available upstream. The proof takes `max T.start R₁`,
so the admissibility implication cannot make the final assertion vacuous.
The rate and constant can depend on the fixed problem, breaking, and retained
family, as the original contract permits; they do not depend on the neck.

The target of `FramedSectionAt.sectionMap` in the inherited
`ContinuationBreakingFrames/Interfaces.lean` is literally `StripLp 4`.
`ContinuationBreakingFrames/Restored.lean` proves that its value at zero is
the retained offset and, almost everywhere on the open strip, equals

```text
exp (δ * |s|) • tube.frame 0 (s,t)
  (continuationNativeResidual K centre (s,t)).
```

Thus the norm in the new conclusion is the L4 norm of the restored physical
equation at its preglue, with the weight centred at the original `s = 0`.
It is not the norm of the offset-subtracted completed section, which would
vanish at zero by definition. The source proof explicitly uses
`FramedSectionAt.sectionMap_zero_ae`.

### Retained witnesses, full ends, and nonvacuity

`paperResidualBounds` takes an arbitrary supplied
`T : RetainedPaperFrames ... δ problem`. It never constructs a replacement
family. Its compact and moving definitions quantify every input/output path,
both matched Hamiltonian chords, the continuation component, and the ordinary
strip component, for both signs. The negative inherited family is about
`negativeBreakingPreglue C w u`, with full ends `input` and `y.val`; the positive
one is about `positiveBreakingPreglue C w u`, with full ends `y.val` and
`output`. The matching chord is the same full path `x.val` throughout.

The inherited `RetainedPaperFrames` definition uses the original branch's
data, tracks, branes, and prescribed `stageCoordinates`, `cylCompactCoordinates`,
`cylFinalCoordinates`, or `movingCollarCoordinates`. The existing
`retainedPaperFrames` supplies an inhabitant for every original problem at
`0 ≤ δ`. `retainedPaperResidualBounds` specializes the new general theorem to
that exact published choice. Consequently this is not merely an implication
about a newly introduced, potentially uninhabited collection of frames.

`ResidualDecay.mono` uses the inherited `BreakingFrameFamily.mono`, whose
coefficients remain `T.coefficients` and whose sections are the literal old
`T.frames R (...)`. Only the admissible threshold changes. Any phase or
correction choices already encoded in the retained tube/section remain fixed.
No assertion of neck continuity is added; the bound applies to each admissible
family, including one retained later by a continuity construction.

### Coverage of the original nine constructors

The original `PaperContinuation` inductive is in
`Pairwise/NativeSelectedContinuationRegularityPaper.lean`. Both
`PaperResidualBounds` and the proof by cases have exactly its nine branches.
Every branch further quantifies every member of its stored family; the
compact and moving conclusions each contain both breaking signs.

| Original constructor | Original ordered endpoint suppliers |
| --- | --- |
| `ordinary` | The two stored ordinary stage families, at the same stage |
| `compactPhysical` | The literal original physical endpoint on both ends |
| `compactFinal` | The original final-time endpoint and its moved lower brane |
| `ordinaryToIncoming` | Ordinary stage, then original physical incoming end |
| `incomingToOrdinary` | Original physical incoming end, then ordinary stage |
| `selectedCompact` | `Q.data pminus i` and `Q.data pplus i` |
| `ordinaryToSelectedIncoming` | Ordinary stage, then `Q.data p (s,false)` |
| `selectedIncomingToOrdinary` | `Q.data p (s,false)`, then ordinary stage |
| `selectedMoving` | The same `retainedData hQ W p s b` on both ends, with the original forward/backward tracks and buffered profiles |

The moving proof splits the original `forward : Bool` in both endpoint
suppliers. The outgoing and incoming rate witnesses are assigned according
to the existing `track_start_eq` and `track_finish_eq` identities. The
`edge ∉ s` premise used for the incoming profile is the one already stored in
the original constructor. No branch or direction is discarded.

### Where the rate and bound come from

`paperRateSuppliers` extracts the rate suppliers from the supplied original
`OriginalPacketCylindricalWeight`. That inherited predicate already contains
the ordinary, original cylindrical, selected compact, and selected moving
end-rate clauses. Its positive-weight clause supplies `0 < δ`; the final
paper theorem does not ask for a new residual estimate, coordinate-tail
estimate, rate gap, or uniform-frame estimate.

For a fixed breaking, `negative_matchedEndJets` or `positive_matchedEndJets`
applies the same endpoint supplier to the continuation component and to the
ordinary strip viewed by `Strip.toContinuation`. Taking the minimum of the
two positive rates preserves a strict gap `δ < rate` without changing δ.
`CoordinateJets` transfers the full-chord relative first jet to the exact
retained inverse-flow chart. Its comparison map is the whole chord graph
`t ↦ (t, i (γ t))`, including its time derivative. The auxiliary smooth cutoff
extends a readout that agrees with those exact coordinates near the full
chord; it does not replace the coordinates or endpoint path.

`Core` proves Hamiltonian cancellation using the original flow equation,
then bounds the physical ambient residual by the first derivative of the
same coordinate field on a fixed compact coordinate ball. `Compact` applies
the existing fixed-width splice estimate and the physical germ at both seam
endpoints. The compact set is in finite-dimensional coordinate space, so the
argument does not assume compactness of the moving target.

`Frame` differentiates the actual retained readout/tube equality and obtains
a uniform frame bound from the fixed compact feature set and injectivity of
the vertical derivative. This constant precedes every neck and every section
of the same coefficient family. The final norm transfer therefore bounds
the original frames, including arbitrary per-neck choices allowed by the
inherited interface.

The two residual support windows are centred at `-R/2` and `R/2` and each
has strip measure two. On either window, `|s| ≤ R/2 + 1`; hence the original
weight consumes `δ R/2`, with a fixed factor `exp δ`. The resulting rate is
`κ = (rate - δ)/2 > 0`, and the L4 volume factor is `2^(1/4)`. These constants
are chosen before R. The inherited preglue theorem supplies exact zero
residual off the splice. This establishes the intended analytic estimate
at source level. The final exact-source elaboration and audit described below
now verify the complete implementation together.

### Manuscript and conditional boundaries

The manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`
requires fixed boundary structures for compact continuation problems,
retention of selected endpoint equations in the moving comparisons,
auxiliary Hamiltonians vanishing on endpoint collars, and the full selected
almost complex structure. Its common-weight discussion chooses one positive
δ below the gap and end-decay bounds and fixes it for the whole family.
The reviewed source uses those original exact collars and weight; it does
not replace the selected equation by a stationary or constant-chord model.

The remaining hypotheses are the original geometric/problem parameters,
`EndMembers`, the original test window, and the already supplied original
packet weight. Their construction is an inherited prerequisite of this
action. This theorem does not independently establish a global selection
of all such data, gluing existence, inverses, neck continuity, regularity,
orientations, or counting identities. Those conditional boundaries must
remain visible when the action is summarized.

**Source and elaborated-contract assessment:** no mismatch with the original
residual contract was found in the complete implementation sources,
inherited interfaces, all 58 actual printed full types, or the five actual
printed definition bodies. The final transcript preserves the same
quantifiers and witnesses inspected in source; it supplies no new residual
or rate premise at the paper-level theorem.

## Evidence acceptance criteria

Final acceptance requires independently authenticated provider artifact
metadata and digest, exact proof/controller/configuration bindings, the
unchanged common checker gates, source-qualified native inherited caches
with no builds, all twelve owned roots freshly elaborated, stable sources
and imports, and all six owned output companions for every root. The raw
audit must cover exactly eleven implementation origins and fifty-eight
required public heads, print all their complete types and all five contract
definition bodies, and recursively restrict every actual-origin declaration
(including private/generated declarations) to `propext`,
`Classical.choice`, and `Quot.sound`, with all row counts reconciled.

The executable reviewer is intended to reject absent or incomplete evidence.
It cannot replace the mathematical review of actual types and bodies.

## Independent executable review and diagnostic trial

`verify-original-evidence.py` reads the provider ZIP directly, verifies its
authenticated SHA-256, rejects duplicate/unsafe members and duplicate JSON
keys, and checks every inner inventory byte. It optionally verifies that a
previous extraction is byte-for-byte identical. It performs no extraction
or evidence rewriting, and any requested report is created exclusively in a
separate new file.

The verifier pins the inspected common checker, worker gate, three build
configuration files, native-cache helper, and complete Audit source. It
permits the reviewed controller/workflow to vary only by the literal exact
proof SHA. All evidence source and controller files are compared with the
specified committed git blobs. Every inherited project source is also
compared with its exact proof blob and the unchanged inherited source at
the initial review baseline `804bd3bf...`. This guards against changing a
source-selection premise while retaining the same theorem names.

The native-cache checks recompute the exact inherited dependency closure
from all seven declared roots, verify a closed inherited source graph, locked
package revisions, the exact `lake --no-build --rehash --wfail` command,
complete inherited companions, stable borrowed files, and no owned cached
companions. These records are interpreted through the separately pinned
controller and common checker. The packet intentionally omits borrowed
binary bodies, so their post-run hashes are checked through the native
qualification/stability receipts, rather than misrepresented as a second
independent local binary replay.

Every owned receipt must have the exact common fresh command with warnings
as errors, the pinned compiler, stable source/import hashes, all six fresh
companions, and a matching raw log. Owned imports must use the earlier fresh
owned outputs. Every directly imported inherited project module must have
all six qualified companions in the compiler input receipt. The final Audit
must independently reconcile each public row,
contract body, actual-origin declaration row, per-origin summary, and total.
The 58-head inventory is separately enumerated in the reviewer rather than
accepted from the artifact's own count.

The Lean 4.36.0 implementation of
[`collectAxioms`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/CollectAxioms.lean)
was independently retrieved from official blob
`e789f33849debe5cc1f1d9bc60aa3e54a56df0d9`. It sets the private environment
internally and uses the checked kernel environment, recursively inspecting
types/bodies or the recursively precomputed imported axiom entries. Thus the
Audit's call does not lose private declarations merely because its command
environment has an exported view. The actual-origin enumeration uses all
eleven direct public/import-all implementation modules.

The authenticated diagnostic packet for proof `804bd3bf...`, controller
`bf932841971bac22f0f1ce7a0d6f2555eb5f419f`, run `48239230268`, attempt 1,
artifact `16253653034`, was independently checked with outer digest
`bd0e3c4696444ab7238055b5c536f0193431f405c46516800fa11c84ee66e8a7`.
Transport, committed source/controller bindings, and the 3,084-module /
40,092-companion inherited graph passed. The verifier **rejected** the
packet: `Norm`, `Compact`, and `Paper` failed; `Moving`, `Main`, `Consumer`,
and `Audit` were blocked; the complete Audit transcript was absent. Its
five passed roots and thirty fresh output companions do not meet the
twelve-root / seventy-two-companion acceptance requirement.

## Later source repair review

The next reviewed source snapshot is proof
`26d4bdbf3910b87d6f689ae93766ea8416e66732`, reported pinned by controller
`b52502bcab9c114909860a860246eda7e17661da`. Relative to the initial `804bd3bf`
review, only three owned implementation files changed:

| File | Independently inspected repair | SHA-256 |
| --- | --- | --- |
| `Compact.lean` | Explicit derivative-expression reductions and product-coordinate notation in the same splice proofs | `e69932fd17ba1d3bceaff36a21a6aee688abc321077e1bef830674e6d9b310a4` |
| `Norm.lean` | Explicit equality transport through the same retained `hFrame`, replacing unsuccessful simplifier transport | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` |
| `Paper.lean` | Existing `track_start_eq` / `track_finish_eq` identities for the original selected moving tracks | `8a5bd38ee35f08fbc8b3d7d666bf3d462347c4a84f02fefb0425d4e82acff972` |

The reviewed changes preserve all mathematical statements and original
witnesses. Their independent source assessment does not establish fresh
compiler or Audit success. Exact commit/body binding for this or a later
snapshot will be repeated against the final authenticated artifact.

### Frozen snapshot `8a43a9a3`

The subsequent frozen proof is
`8a43a9a3d150649dc636e93790e9895efd23fc7b` (tree
`17a5a38a5980645cd6280f8248015345bf841b2d`), pinned by controller
`08ea96ecf64c40b0ec434b9d6762cb7b7ab4b622`. I independently compared its
committed implementation sources with the previously inspected `26d4bdbf`
snapshot. The only further implementation changes are:

| File | Further repair | Current SHA-256 |
| --- | --- | --- |
| `Compact.lean` | Replaced the two obsolete `<;> ring` tactic sequences by `; ring` after the same product-coordinate simplification | `75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497` |
| `Moving.lean` | Opened the existing `NativeInterface.V2.BraneData` name and used `div_nonneg hR two_pos.le` to prove the same nonnegativity of `R / 2` in both sign branches | `a87145c7bf3ddcd2ef3319dc1578ee1e052b7f9f5cccbe02a412a975b3a1b051` |

Neither repair changes a theorem statement, the chosen family, the weight,
the splice location, the residual norm, or the quantifier order. The exact
committed Audit source retains SHA-256
`cf741344e3c1553ce7ba6b2d710c9d8a22548d868cd6cfc2e35de3964f88e61b`.
I also checked the new committed controller and workflow: after replacing
their literal proof pin by `<PROOF>`, their SHA-256 values are exactly the
independently reviewed verifier pins. All executable gates are unchanged.

Run `48244323802`, job `148098913419`, was still in strict checks when this
source addendum was written. Earlier partial passed roots are not combined
into a final acceptance claim.

### Main elaboration repair for snapshot `5b234e24`

The next reported proof snapshot is
`5b234e24444658770fbecf57268788764d5467c2`. I independently inspected its
Main repair against `8a43a9a3` and the inherited
`ContinuationBreakingFrames/Paper.lean` declarations. The repaired Main
source has SHA-256
`0dd114746ea21f9bf57e8de8d90a397a4bbbd79bdfcceb1bcceb4a2fe98e0374`.

Four occurrences of the ambiguous `closedStrip` name in intermediate
first-jet estimates now explicitly name `Floer.closedStrip`, the same
domain used by the original tail and splice theorems. The moving variable
declarations write out the original product model and
`CobordismFixedBoundaryAmbient (D → UnitSphere)` instead of referring to
local notation that captured an inaccessible section variable. Those
literal types agree with the inherited `RetainedMovingBreakingFrames`
interface. No theorem conclusion, logical assumption, branch, family
parameter, endpoint, or weight was changed.

The prior `8a43a9a3` hosted run subsequently reached nine passed supporting
roots, but Main failed and Consumer/Audit were blocked. A focused local
check of the repaired Main ended with resource exit 247 and an empty log;
this is not an elaboration verdict. Complete fresh hosted elaboration and
the actual Audit transcript remain required.

### Consumer unused-instance repair

Hosted run `48246471134` subsequently passed Main and all nine supporting
implementation roots. Consumer failed the unchanged warnings-as-errors
gate because `[I.Boundaryless]` and `[FiniteDimensional ℝ A]` were unused
section instances in its two corollaries; Audit was consequently blocked.
I independently inspected the diagnostic and the repair with source SHA-256
`cf8cd20786a0f597a3d40748d25919b49fcfa8336e00421115a7cd07f66695c6`.

The repair removes exactly those two unused declarations from Consumer's
variable header. `CentreEstimate`, both corollary conclusions, and both
proof bodies are unchanged. The generic threshold and threshold-monotonicity
corollaries now require fewer ambient assumptions; no residual bound or
analytic step has been assumed or weakened. The original paper specialization
is retained. The linter and warnings-as-errors gate remain enabled. This
source assessment still awaits a complete fresh check and Audit transcript.

## Complete original hosted evidence review

I independently re-fetched the provider artifact list, strict jobs, and
workflow runs for the exact controller commit using authenticated GitHub
access. The live artifact response binds the same repository ID
`1477884363`, run, controller SHA, artifact ID, byte size, and SHA-256 stated
above. The independently fetched run and job report completion and success;
every exposed strict-job step succeeded, including native qualification,
the unchanged common owned check, packaging, and upload. The connector's run
and job views normalize some fields. The full provider JSON supplied with
the packet is also checked by the executable reviewer, while the independent
live responses corroborate every corresponding field they expose.

The executable reviewer was run directly on the untouched original
`/home/agent/jain-39a2/cache-recovery/hosted-f02f.zip`, with the full provider
metadata, exact proof and controller commits, run and attempt, and original
extracted tree supplied explicitly. It returned exit code **0**,
`mechanical_checks_passed: true`, and an empty error list. Transport,
provider binding, committed source binding, provenance, inherited cache
qualification, fresh owned checks, and exhaustive Audit reconciliation all
passed. The separate result is `independent-final-evidence.json`; neither
the original ZIP nor its extracted evidence was transformed or edited.

The verifier used for this decision has SHA-256
`ca09e825471032512ffc6a11bf67642c24f61ba9fbd4a9e538fc130703a71c6f`.
The independent result file has SHA-256
`663f2c3fa39f53db9484b59a2a3082ef64a47e00c0eaa04764386f3f3b7c45e8`.
The result intentionally leaves mathematical acceptance to this separate
human-readable review; its successful mechanical status alone is not the
decision.

All 120 inventoried inner files match their original archive bytes. All
3,084 inherited project source blobs agree with the exact proof and the
reviewed unchanged baseline, and the 40,092 borrowed companion records pass
the source-qualified native closure and stability checks. The native command
uses the seven original declared roots with `--no-build`, `--rehash`, and
warnings as errors. No owned companion was borrowed from that namespace.
The common checker, worker gate, pinned toolchain/configuration, native
helper, and Audit source are unchanged. The controller and workflow differ
from their independently pinned normalized versions only in the exact proof
SHA. These are provenance and native-cache checks, subject to the binary
replay boundary stated earlier in this report.

Every owned implementation root and Audit was freshly checked successfully
in this one run. Sources and imports remain stable across each check, and
owned dependencies use the preceding fresh outputs. Each of the twelve
roots has all six output companions: `.olean`, `.olean.private`,
`.olean.server`, `.ilean`, `.ir`, and `.ir.sig`, for 72 fresh companions.
Earlier diagnostic runs contribute no missing success receipt to this
acceptance.

### Complete printed-type and recursive Audit inspection

I read all 58 complete `PUBLIC` type strings and all five complete `CONTRACT`
body strings from the original Audit log. The executable reviewer separately
checks the exact required-name inventory, absence of omitted output, actual
origin and declaration kind, type/body fingerprint links, every recursive
axiom row, and all per-origin/global cross-counts. The following table records
the full inspected public-type coverage alongside the reconciled declaration
counts; required heads are a subset of the full actual-origin audit.

| Implementation origin | Full types inspected | Actual declarations | Private | Exported |
| --- | ---: | ---: | ---: | ---: |
| Window | 8 | 17 | 7 | 10 |
| Frame | 2 | 4 | 2 | 2 |
| Norm | 4 | 11 | 6 | 5 |
| Core | 4 | 12 | 8 | 4 |
| Compact | 9 | 22 | 12 | 10 |
| Moving | 2 | 8 | 5 | 3 |
| EndJets | 5 | 5 | 0 | 5 |
| CoordinateJets | 3 | 10 | 7 | 3 |
| Paper | 8 | 49 | 31 | 18 |
| Main | 10 | 89 | 42 | 47 |
| Consumer | 3 | 16 | 4 | 12 |
| **Total** | **58** | **243** | **124** | **119** |

The 58 required heads consist of 45 theorems and 13 definitions. All 243
actual-origin declarations, including every private and generated
declaration, have recursive axiom dependencies contained in exactly the
allowed set `{propext, Classical.choice, Quot.sound}`. The union is that
same set; there is no additional axiom or omitted implementation origin.

The five body inspections establish the points a success flag or bare
theorem name could not establish:

| Printed definition body | Directly inspected mathematical content |
| --- | --- |
| `ResidualDecay` | The supplied `T` remains fixed; `∃ κ > 0, ∃ C > 0` precedes eventual real neck length, followed by every admissibility proof and the actual `sectionMap 0` norm. |
| `CompactResidualBounds` | Both signs quantify every full outer path, matched pair of chords, continuation component, and ordinary strip, and apply the estimate to exactly `T.negative` or `T.positive`. |
| `MovingResidualBounds` | The same two complete breaking quantifiers apply on the original moving ambient target, using the supplied window, direction, tracks, and retained family. |
| `PaperResidualBounds` | The dependent match explicitly contains all nine original constructors and quantifies every member of each stored family; the selected moving branch retains its original stage, edge exclusion, parameters, and direction. |
| `CentreEstimate` | `∃ κ > 0, ∃ C ≥ 0, ∃ R₀ ≥ T.start` precedes every `R ≥ R₀`; the same retained `sectionMap 0` is bounded for every admissibility proof. |

The final printed type of `paperResidualBounds` takes only the original
geometric/problem parameters, `EndMembers`, test window, and
`OriginalPacketCylindricalWeight`, then quantifies every original problem
and every supplied original `RetainedPaperFrames`. The printed type of
`retainedPaperResidualBounds` applies it to the exact inherited
`retainedPaperFrames` choice using the nonnegative weight proof derived
from that original packet. The printed consumer types add no ambient
boundaryless or finite-dimensional-target premise after the unused-instance
repair. Applying `ResidualDecay.centreEstimate` to each breaking gives the
literal original L4 centre estimate with a nonvacuous threshold. Applying
`ResidualDecay.mono` changes only the threshold of the same family.

## Final determination

**Accept `continuation-maps--breaking-preglue-error` at proof
`f02f13163d0743de61a7ad85c40cfc55db97dc4c`, checked by controller
`399abc9d6dca5c268b15f92975cb2b77b5c3da51` in run `48248844443`, attempt 1.**

The original action's restored L4 centre residual estimate holds for every
allowed breaking in every one of the nine original `PaperContinuation`
constructors and both breaking signs. It retains the original positive
weight, selected equations, full endpoint paths, preglues, frame family,
and the phase/correction choices encoded there. The rate and bound are
chosen before neck length, and only the threshold need increase. No new
residual/rate hypothesis, witness reselection, or vacuous admissibility
condition has been introduced.

This accepts the residual action with its original inherited prerequisites.
It does not prove a global selection of all prerequisite data, a gluing
solution, an inverse, neck continuity, regularity, orientations, or a
counting identity. No implementation, controller, source-selection,
coordination, or blueprint status file was edited by this reviewer. Any
later source or gate change requires review of that changed snapshot.
