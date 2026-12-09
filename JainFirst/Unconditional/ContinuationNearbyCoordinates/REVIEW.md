# Nearby continuation coordinates: mathematical source review

## Status and reviewer scope

**Source-contract review only; compiler, exhaustive axiom, exact-source and
artifact acceptance are pending. The blueprint action remains Open.**

Reviewer: session `5f8995ddeef5`, subagent `gap_selection`. This review is
independent of the implementations of `Main`, `Paper`, `Compact`, `Moving`,
the family adapters, endpoint readers and weighted-jet modules. The reviewer
authored `UniformInverse` and `UniformFrames`, so the discussion of those two
files is an author explanation, not their independent acceptance. A different
reviewer must inspect those proofs before final acceptance.

Repository baseline inspected: `c7099105e040fffdc9cec1f1dc581f45bfb50505`.
Initial reviewed `Paper.lean` SHA-256:
`f44ace6397d24a86d4713f1cdc2b9a4cdd3f8babbc3994f024b29a34f880dc35`.
Initial reviewed `Main.lean` SHA-256:
`ea4549c690378f388997181bf9346adcccc57696a62fce680f76c2d5099561d7`.
Later compiler repairs require review of their actual diff and a final source
pin; these initial hashes do not pre-approve later content.

## Original action

The original action is
`continuation-maps--breaking-nearby-coordinates` in
`blueprint/atomic/catalogue.json`. It asks, for each retained breaking family,
for positive constants eta and C and an eventual neck threshold, followed by
every same-ended native continuation strip within compactified-map distance
d < eta of the original preglue. The conclusion is a state in that family's
original weighted source and coordinate region, whose original tube map is
the native strip and whose continuous coordinate values have norm at most
C d. The datum, weight, preglue, complete ends, frames and boundary traces
must be retained. No small weighted Sobolev norm follows from C0 closeness.

`NearbyCoordinates` in `Main.lean` has precisely this quantifier order:
eta, C and N precede R and the native strip. It keeps the original
`BreakingFrameFamily`, its `StripW1p` source and its actual `SpatialStripTube`.
Its source-core conclusion is an additional conclusion, not an added premise.

## Exact original carrier and hypotheses

`PaperNearbyCoordinates` matches every constructor of the existing
`PaperContinuation`: ordinary, compact physical, compact final,
ordinary-to-incoming, incoming-to-ordinary, selected compact,
ordinary-to-selected-incoming, selected-incoming-to-ordinary, and selected
moving. The compact and moving carrier definitions cover both negative and
positive matched pairs, every original family parameter and arbitrary full
exterior paths initially supplied as continuous maps. No proper-stage
restriction excludes the empty ordinary stage.

`paperNearbyCoordinates_of_retained` accepts the already supplied admissible
family T and its actual retained boundary traces B. Thus the proof is about
that family throughout. The final `paperNearbyCoordinates` specializes it to
the existing named `retainedPaperFrames` and `retainedPaperBoundaryTraces`.
It does not pick a second family to obtain better estimates.

The final theorem's weight hypothesis is the existing
`OriginalPacketCylindricalWeight`, whose original definition and constructor
`exists_completeCylindricalWeightCap` were inspected. That certificate already
contains the ordinary all-stage admissibility, physical/final endpoint
certificates, selected compact rates and the two selected moving-profile
rates. The final proof discharges the intermediate endpoint-supplier
predicates from those components. It does not leave a coordinate-existence,
weighted-membership or nearby-strip-decay hypothesis in its public statement.

`exists_endChords_of_native` derives the requisite complete chord identities
from the original `LimitLevelsComplete` result. Its compact-image argument
uses the native strip's compactified map; it does not assume that the full
moving ambient manifold is compact.

## Native inverse and weighted membership

The uniform inverse proof first inverts projected ambient displacement with
a compact-parameter inverse function theorem. It then invokes uniform local
injectivity of the projected **native** embedding to prove equality of native
points. This separate step is necessary: equality after projection alone
would not recover the original tube map.

The geometric premise is an actual center and an actual tangent-frame
identity for the same readout. Compact admissible frames supply it through
their existing `readout_centre` and `featureSet_actual` fields. The moving
adapter differentiates the exact inclusion identity of the original gauge
diffeomorphism and uses the existing exact `continuationPhysicalReadout`.
No equality of nonlinear tubes is inferred from equality of their centers
and first derivatives; the known phase-slice interface omission is not used.

The inverse readout is selected over the compact feature set before the neck.
Its radius can be restricted to the already retained reverse-trace radius.
The Hadamard estimate gives one uniform bound on coordinate values. `Main`
uses the original forward/readout identities and reverse boundary-trace
equivalences to obtain both actual trace-plane conditions.

The weighted-jet modules use time-dependent complete chord profiles. On the
outer tails the literal preglue is exactly one of its original levels, with
the prescribed longitudinal translation on the autonomous side. These
identities transfer all end jets, while the splice is only required to be
smooth. The preglue is never assumed to solve the Floer equation there.
Taking the minimum of the actual positive end rates above the original
weight proves integrability of the ambient difference's weighted first jet.
Smooth inverse-coordinate jet control then puts those same inverse values
in the original weighted trace completion. The original tube map is recovered
on the full compactified square. The only uniform norm bound asserted by the
action is on coordinate values, not the weighted Sobolev norm.

## Manuscript comparison

The inspected manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, git blob
`4abf5fbc99229a6d8eac2d6201aad6423053d418` on the reviewed baseline.
Relevant passages were read directly:

- The fixed-boundary-structures paragraph and the continuation-invariance
  argument following `eq:pair-square` require the same prescribed boundary
  structures and Hamiltonian transport of the original pair.
- The fixed-index-energy discussion explicitly uses nondegenerate-end
  asymptotic estimates and complete asymptotic chords.
- The two-ended strip argument, `subsec:cobordism`, keeps the original moving
  test curves in one fixed target window. Its change of variables after
  `eq:planar-collar-area` retains the limiting parametrized end paths and
  boundary-plane identifications.
- The concluding continuation argument after the relative-homotopy curvature
  discussion uses breaking and gluing for those same selected problems to
  obtain chain maps and inverse homotopies.

The nearby-coordinate statement is an analytic ingredient required to justify
that gluing step; it is not separately stated as a theorem in the manuscript.
The source construction follows the manuscript's original equations, complete
ends and fixed/moving boundary data. No mathematical conflict with the inspected
passages was found, and this action alone calls for no manuscript change.
This finding does not establish gluing, compactification, counts or the final
Jain theorem: the separate remaining blueprint actions are still required.

## Pending acceptance

Before promotion, require successful strict builds of all owned roots,
complete actual-origin axiom scans including generated/private declarations,
an independent review of the author's `Uniform*` files, a review of every
compiler repair against this contract, and source-bound artifact acceptance.
This document records mathematical source inspection and author reasoning;
it is not a compiler receipt or a declaration that the action is complete.

## Independent review of the initial uniform-inverse sources

The separate subagent `coordinate_jets` subsequently read `UniformInverse`,
`UniformFrames`, and the imported native-projection and compact fibre inverse
contracts. It reported no mathematical gap in the initial sources. Its
analysis checked that the actual tangent factorization makes the vertical
derivative injective and its compressed native tangent injective; that native
centers vary continuously because the inclusion is an embedding; and that
the second uniform neighborhood argument keeps the reconstructed native point
inside the projection-injectivity neighborhood. The projected displacement
identity then cancels the same center and proves exact native point equality.
It also checked the uniform value estimate and the equality orientations in
the compact-frame adapter. No native inverse, coordinate state or weighted
membership is a premise of that inverse theorem.

Initial uniform sources reviewed:

- `UniformInverse.lean` SHA-256:
  `13d64f51bbe3f0eac174af61a125fe7665c37da99e5cf27b0079f8b8fc376118`.
- `UniformFrames.lean` SHA-256:
  `822b62a040fd075917ed1dc6d83090e4b9c36d73d3640c8b4e8110f6704b8b41`.

This independent source review still awaits successful elaboration and the
other acceptance gates. Any later compiler repair to these sources must be
reviewed against these exact initial versions and the original contract.

## Independent audit-source review

At source commit `a91a084b7eaca4594ba68e7b21dc7e33f172a8a1`, the audit source
has SHA-256
`586ab270337729e800ff0ef8f80f167d0b4e3e321d7c0d766987a9f2e2205f1a`.
The independent reviewer compared the actual implementation file list,
contribution-manifest roots and audit-origin inventory: each contains the
same 18 implementation modules. The 41 authored public theorem/definition
heads and their declaration kinds match the required-head inventory exactly,
with no omissions or extra required heads.

Each implementation origin must be imported both publicly and with
`import all`. The scan enumerates `fullEnv.constants` with exporting disabled
and selects each declaration by its actual `getModuleIdxFor?` owner, rather
than by its printed namespace. Consequently private and generated declarations
from an implementation origin are included even when their names differ from
the public namespace. Each selected declaration receives a recursive axiom
check accepting only `propext`, `Classical.choice` and `Quot.sound`.

The reviewer inspected the pinned upstream implementation of
[`Lean.collectAxioms` in Lean v4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/CollectAxioms.lean).
The function itself changes to `env.setExporting false`; it uses imported
transitive axiom entries or recursively examines kernel declaration types and
values. Thus invoking it from the original command environment does not omit
private dependencies. The import-all declarations provide the private constants
needed for the originating-declaration inventory.

This verifies the audit program's scope and visibility at the stated source.
It is not a report that the audit has executed successfully: the actual
origin rows, declaration counts and axiom lists still require examination in
the source-bound compiler artifact.

## Reviewed namespace repairs

The first three source repairs add `JainFirst.NativeInterface.V2` to existing
`open` declarations in `Consumer.lean`, `JetDifference.lean` and
`JetPreglue.lean`. Direct inspection of
`JainFirst/NativeInterface/V2/StripSpaces.lean` confirms that the intended
`StripW1p` and `stripJet` definitions belong to that namespace. Comparing each
repaired file with its prior version after removing precisely that namespace
addition gives identical text: theorem statements, hypotheses and proof
arguments are unchanged. These are name-resolution repairs and do not alter
the reviewed mathematical contract.

The reviewed repaired-file SHA-256 values are:

- `Consumer.lean`:
  `5dd7bc0c82dcf377ab19a73b595b91531e2fed7dc2750f3872e9783141291fc7`.
- `JetDifference.lean`:
  `876921eed9b4cc3018651df5e3048314544080320aab6df12373584762b9fff2`.
- `JetPreglue.lean`:
  `63007d4f441a4f3fb8866351b6b818b98cfcf5af2b711e21acec398b9e146503`.

The repair review does not certify compiler success. The initial hosted probe
uses the earlier source snapshot; acceptance requires evidence for the repaired
source bytes and the complete implementation and audit roots.

## Independent diagnostic-scope and provenance review

Reviewed helper SHA-256:
`ea0494e18a8012a4faac9649333113e3c8157ff26743bc3ca26eebae4baf9840`.
Reviewed inverse-only workflow SHA-256:
`a0e2065359460dd9f31a56fb52688556980c7284b34ce0c3dbb135e2c5e2c210`.

The scoped helper has two mutually exclusive diagnostic selectors: the fixed
four initial implementation roots, and `UniformInverse` alone. Each constructs
a normal common-CI plan with no action and no audit roots, checks precisely
that fixed scope, and calls the unchanged `ci.strict_check`. Every selected
implementation root is compiled freshly. The import graph rejects an owned
implementation dependency omitted from the selected roots; a diagnostic run
also rejects an unqualified project prerequisite instead of extending its
scope with a fresh dependency build.

Both run receipts and packed manifests identify diagnostic-only evidence. The
packer checks the original diagnostic flag and exact selected root list, so
one-root, four-root and full-contribution evidence cannot be interchanged by
changing a packing option. The default full-contribution path retains its
original manifest, action, explicit audit, comparison-base and changed-source
checks. No action-promotion or audit-acceptance path was added.

The inverse-only workflow uses a separate state directory, evidence directory,
concurrency group and cache key. The helper still verifies the hosted event's
exact source commit, pinned compiler bytes, configuration, source closure and
qualified imported artifacts. Admitted historical and lane-progress compiler
receipts and logs are copied unchanged into the bounded evidence, with original
and copied SHA-256 checks; borrowed dependency output bodies are excluded.
The unchanged strict checker retains fresh owned output bytes and verifies
input stability. Existing 512 MiB input and 384 MiB compressed evidence limits
remain in force.

This is an independent review of the diagnostic and evidence infrastructure.
It does not certify any Lean declaration, completed audit or action result.
Full proof compilation and independent source-bound artifact acceptance remain
pending.

## Independent official-main cache-transport review

The subsequent portable-cache helper has reviewed SHA-256
`022b1e0b691a4e685f1a495a00740c7eb8cefa0c28985271ea7b6b1702261606`;
the corresponding scoped build helper has SHA-256
`37e5e66460bb43af5bdb0dd0714d1861fbf44b5646b9a7860062bb67f70554e6`.
The reviewer independently fetched the provider metadata for official main run
`48169698680`: it is successful attempt 1 of `lean-ci.yml`, a main push at
`8dff0128950400292d98f16e584be93e058ac31e` from this repository. Its nonexpired
`lean-checkpoint-1` artifact is ID `16223281123`, size 3,599,096,777 bytes, with
provider SHA-256
`c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.
A direct git comparison confirms that all three current configuration files
match that source commit; the restored local compiler also matches the pinned
compiler SHA-256.

The transport separately authenticates the fixed inner checkpoint size and
SHA-256, its original marker identity, producer and inventory. It records the
actual preceding Actions-cache key. It checks free space for simultaneous
transport files, then scans the tar headers to budget the exact staging size
plus six GiB of further headroom. It calls unchanged `ci.py restore` into the
standard compatible cache and isolates old progress under `portable-restore`.
The common restore's complete-inventory, path, symlink, member-checksum,
existing-file conflict and 64 GiB bounds are retained.

This changes cache transport only. No project outputs are installed into the
current project namespace. Original project receipt qualification, the full
19-root contribution check, diagnostic restrictions and common fresh checker
are unchanged. The portable producer metadata, original checkpoint marker,
operation logs, resource plans and operation receipt are included in the
bounded evidence; the checkpoint bodies and old build outputs are not. The
new lane concurrency suffix starts isolated jobs without cancelling others.
Both helper self-tests passed during review. This remains infrastructure
review, with Lean proof, executed audit and artifact acceptance still pending.

## First actual uniform-inverse diagnostics and reviewed repairs

The strict four-root probe
[run 48235433815](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48235433815)
at source `c62261dae6329bcd5d37b4cc88e56482707b1ab5` reached the owned Lean
sources and failed on concrete elaboration errors. The unchanged original job
log was saved locally at
`/tmp/jain-5f89-env/portable-probe-48235433815-original.log`.
This failed diagnostic run is not proof or action acceptance.

The resulting `UniformInverse.lean` repair has SHA-256
`e51a229d664a29d426da84ad5d7b414b936b64a7bf5e61bcf6e0b4f485fd20fe`.
Both complete public theorem statements are byte-identical to the initial
reviewed source. The repairs make product-domain and zero-point memberships
explicit, expose the local derivative abbreviation before rewriting its
injectivity claim, and evaluate the tangent identity with `DFunLike.congr_fun`
instead of rewriting through a dependent choice. They also expose the native
center's continuous-map coercion and use the correct cancellation lemma for
the common right subtrahend. No geometric premise, conclusion or constant
quantifier changed; `UniformFrames.lean` is unchanged.

The root reviewer independently compared these edits with the actual
diagnostics and confirmed that they preserve the original mathematical
argument. The separate `coordinate_jets` reviewer independently confirmed
the same repaired source hash and all eight changes, including preservation
of both actual native-neighborhood conditions in the recovery step.
The repaired source still requires renewed strict compilation,
the complete original-action consumer and executed audit, and independent
artifact acceptance.

The independent inverse-source reviewer also inspected the contemporaneous
`JetDifference.lean` repair (SHA-256
`42f5f7bb37d82346505981d87a95e0ea83599530e123d0dbaa0de4d50a1c9ddd`).
Its two added `change` commands expose the already selected Boolean end:
`a < z.1` in the false branch and `z.1 < -a` in the true branch. The hypotheses,
tail orientations and existing linear-arithmetic argument are unchanged.

## Full-run elaboration repairs and successful bounded diagnostics

The original full run
[48235433833](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48235433833)
at `c62261dae6329bcd5d37b4cc88e56482707b1ab5` successfully compiled all 77
previously missing project prerequisites, then failed on owned-source
elaboration. Its original job log is preserved locally at
`/tmp/jain-5f89-env/nearby-full-48235433833-original-job.log`.
That failure is not action acceptance.

The two-line `EndChords.lean` repair (SHA-256
`d0f9e7c8b786eed70715dca1b8faff2fff48b9bee01404dd4c9bd8bcf850777a`)
states the compactness intermediate for the required closed-strip image and
destructs the corresponding image witness. The same compact range of the
original compactified native map contains this image. The public theorem is
unchanged, and ambient compactness or any new premise is not introduced. The
root reviewer independently approved this repair.

The `MovingGeometry.lean` repair (SHA-256
`48ba46dbd585bcd051f41cc6eea17bc879039a94a370802c381c14b28f3c5254`)
fixes the manifold derivative's ambient continuous-linear-map codomain in
`congrArg` and uses continuous-linear-map extensionality explicitly at the full
model vector. Its three public theorem statements are unchanged. The cache
reviewer and the inverse-source reviewer independently confirmed that these
are elaboration repairs to the same actual gauge/tangent identities, with no
new geometric hypothesis or replacement frame. These two repaired files still
require a renewed full strict check.

At source `b5df2e58a941d433ec8506cc788441a0dd773599`, the fixed four-root probe
[48237006148](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48237006148),
attempt 1, succeeded. Its exact diagnostic scope is `UniformInverse`,
`CoordinateJets`, `JetDifference` and `JetNativeEndJets`; it includes no action
audit or full paper consumer. The separate inverse-only probe
[48237006122](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48237006122)
also succeeded. Its original uploaded receipt was checked against the unchanged
ZIP and current source: exit 0, stable inputs, an empty compiler log and all six
output companions for `UniformInverse` at the repaired `e51a229d…` source hash.
These are real fresh compiler results within their explicit diagnostic scopes.
The complete 19-root action, executed exhaustive audit and original-artifact
acceptance remain pending.

## Review of the exact completed-cache transport shortcut

Full run
[48237006121](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48237006121)
at `b5df2e58a941d433ec8506cc788441a0dd773599` restored both the compatible
external cache and this lane's source-qualified dependency cache successfully.
It then failed before owned Lean checking because the redundant official-main
artifact download encountered a TCP read timeout. The unchanged original log
is `/tmp/jain-5f89-env/nearby-full-48237006121-original-job.log`.
This infrastructure failure supplies no new theorem diagnostic or acceptance.

The reviewed repair permits one fixed prior-cache shortcut. It requires the
literal actual Actions-cache key for the original full run at `c62261dae...`,
after validating the same compiler, configuration and ABI. The reviewer
independently checked that original run's log: all seven external Lake batches
completed successfully, followed by a successful save of that exact cache key.
The shortcut fetches and preserves the original attempt-1 producer metadata,
including its honest final `failure` conclusion from later owned proof errors.
Its separate receipt explicitly records that no main download or main restore
was performed and that external hydration is still required. Other cache keys
and misses retain the existing pinned official-main transport.

The three workflow edits only prefer this exact cache key before their prior
fallback keys. Stock Lake hydration, exact project-source and imported-output
qualification, the source-closure checks and all 19 fresh owned/audit checks
are unchanged. Both root and the inverse-source reviewer independently
approved the narrow change; the bootstrap rejection self-test passed again.
Full compilation, the executed audit and independent original-artifact
acceptance remain pending.

## Second full-run diagnostics and targeted source corrections

Full run
[48241861572](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48241861572)
at `a576726e91b8e05bdfb2f51232d60052e010002d` reached the owned strict checks.
Its unchanged uploaded `strict-results.json` reports fresh passes for
`UniformInverse`, `CoordinateJets`, `JetDifference`, `JetNativeEndJets` and the
repaired `EndChords`. It reports actual failures in the four modules below;
their dependent consumers and audit were blocked. The original ZIP and strict
receipt are preserved locally under
`/tmp/jain-5f89-env/nearby-full-48241861572-*`.

`UniformFrames.lean` now privately imports all of the original
`CompactFiberDerivative` module, making the non-exposed definition body
available for its existing definitional-equality step. Its complete theorem
statement and proof body are unchanged. The repaired SHA-256 is
`e991e93b35ba8d05c5c7093d88ccc35d67953d2ce0b139cabe18a6f7254cc4fe`.
The root and coordinate-jet reviewers independently approved this one-line
exposure correction against the original definition and actual error.

`JetPreglue.lean` makes the two already selected negative-ray inequalities
explicit before the existing linear-arithmetic steps. The actual diagnostic
displayed both inequalities behind `if true = true`; all tail signs,
thresholds, maps and theorem statements are unchanged. Its repaired SHA-256
is `d17f1b891a3940847f6213d9bc238cac39f2ad4e4650b6a0734a0077213f966e`.

`JetEndpointContract.lean` adds `[I.Boundaryless]` to its two generic supplier
lemmas, matching the existing original global-jet and autonomous-datum
theorems they invoke. This is a correction to those generic helper signatures.
The `EndpointEndJets` predicate is unchanged. Every compact and moving caller
uses the original sphere-product or complex/sphere-product boundaryless model,
so the original nearby-coordinate action and its nine paper families acquire
no additional hypothesis. The repaired SHA-256 is
`70eba683977ce87c73118e173793609d67e3f76bcea8741c33ea8bc50e9a5ded`.
The root and inverse-source reviewers independently checked both jet repairs
against the raw errors, original supplier assumptions and actual callers.

`MovingGeometry.lean` applies the existing `mfderiv_congr` theorem to the same
exact nonlinear inclusion identity. This theorem fixes the derivative
equality's model-space codomain explicitly, avoiding the failed dependent
lambda inference. The final frame step evaluates the existing diffeomorphism
derivative identity on the same vector, reverses that equality and applies the
same inclusion derivative. Its three public theorem statements are unchanged.
The repaired SHA-256 is
`2e1c1e344b5876c2835c0f83167fcf8d0cb14e206b41ef49d9e364861a8ab876`.
The inverse-source reviewer independently checked the original Mathlib
`mfderiv_congr` signature and the exact two proof edits.

These are reviewed source repairs based on actual compiler diagnostics. The
repaired four modules, all higher consumers, the executed audit and complete
original-artifact acceptance still require the next full run.
