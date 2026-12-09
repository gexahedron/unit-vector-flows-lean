# Nearby continuation coordinates: mathematical source review

> Final acceptance at source `95dbf685145cff27685b7b7686850f3c06427dc4`: all 19 roots passed fresh strict checks; the complete 199-declaration audit and independent original-artifact/contract reviews passed. See the [mathematical report](../../../blueprint/evidence/continuation-nearby-coordinates-5f89.md) and [bound acceptance](../../../blueprint/evidence/continuation-nearby-coordinates-5f89.json). The chronological reviews below retain their original checkpoint statuses, including failed diagnostic runs; those historical pending statements are superseded by this final acceptance.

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

## Independent mathematical-report and endpoint-name review

The draft report was checked against `CONTRACT.md` and the implementation at
`d583b94421f1d867490c8afdcc3d09ff086ea9f3`, and directly against manuscript
Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`. Its description now
states the fixed-member/fixed-breaking quantifier order, distinguishes the
projected displacement equation from exact native recovery, and locates the
literal inverse representative equality on the closed physical strip. It cites
the actual consumer signatures and manuscript continuation, end-asymptotic,
moving-end and gluing passages. No acceptance field was filled by this review.

There is a concrete naming dictionary between the manuscript and existing API.
The manuscript at lines 783–785 names a strip `x → y` with `x` at negative
infinity and `y` at positive infinity. `ContinuationCore.lean:75–79` names the
negative face `output` and the positive face `input`; the increasing
compactification parameter is defined in `StripDomain.lean:39–42`. Thus paper
`x` is Lean `output`, and paper `y` is Lean `input`. The root reviewer
independently verified these exact passages. This action fixes both complete
endpoint paths and covers both breaking sides, so this naming difference
does not alter its conclusion. Downstream count and chain-map comparisons must
respect that dictionary; this review establishes no failure of those
constructions. No manuscript or source convention was changed.

## Third full-run diagnostics and local-notation corrections

Full run
[48244276512](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48244276512)
at `d583b94421f1d867490c8afdcc3d09ff086ea9f3` produced ten fresh passing
module receipts with stable inputs, including the repaired `UniformFrames`,
`JetPreglue` and `JetEndpointContract`. Only `Main` and `MovingGeometry` failed;
seven dependent modules were blocked. The unchanged original ZIP is
30,812,918 bytes with SHA-256
`a776321dc26351052a7d7cf0785939cd5b79fa6aad178328660bf618e029bb0f`.
Its original owned compiler logs are preserved locally under
`/tmp/jain-5f89-env/nearby-full-48244276512-logs/`.

The `Main.lean` repair (SHA-256
`61c92963e210d2fad2216936430ac5543103bfc8986c87a98efb96149f8bec0a`)
uses `dist_eq_norm` for the actual ambient displacement equality, which is not
definitional for a general normed group. It supplies the one explicit
evaluation point expected by `ContinuousMap.dist_apply_le_dist`, namely the
same compactified strip point already used by `stripMap`. The inverse-source
and coordinate-jet reviewers independently compared both changes with the
original errors and Mathlib signatures. The original source, constants,
isometry hypothesis and sup-distance conclusion are unchanged.

In `MovingGeometry.lean`, the repaired `mfderiv_congr` step succeeded, but the
next chain-rule line parsed `incl.contMDiff` as an identifier. Here `incl` is
local notation for the original smooth embedding. Parenthesizing that term in
the two field accesses fixes the parser boundary. The root and coordinate-jet
reviewers independently approved the exact two-site correction, whose SHA-256
is `34a9cc9ab2a7e93c8d75dc008b7adaee1a7be733835d10d2476e2d23a1e78ae5`.

The same concrete local-notation defect was also present at two sites in each
of four blocked consumers. Exactly those field accesses were parenthesized in
`Compact.lean` (`8e93e6111de1b04fb775b104f9fc9c787a4dc8420de613ad8c9f1e660165db48`),
`Moving.lean` (`ee44a872bd41971652a67629e58f3211c6dee7c73f6d91402efbef5b056b4094`),
`CompactFamily.lean` (`246c2083ee711fc71bdb2250111a897fada88de796976a3e153bc801eeb03544`)
and `MovingFamily.lean`
(`be19322ede2fda2435f6ecc7bfa084fadb13dd8d1dbf1785d33a91c9e0196d43`).
The inverse-source reviewer checked the exact edits and all four local-notation
definitions; root independently reviewed the family edits. These four files
were blocked in this run and have not yet produced fresh success or failure
receipts. All six repaired modules retain their complete public statements.
The next full strict check, executed audit and independent original-artifact
acceptance remain pending.

## Review of the completed-cache repin

The existing exact-key shortcut was repinned to completed full run
`48244276512`, attempt 1, source
`d583b94421f1d867490c8afdcc3d09ff086ea9f3`. The inverse-source reviewer read
the unchanged producer metadata and full job log. They identify this repository,
the fixed proof branch and full workflow, and preserve the actual final
`failure` conclusion. The log records a successful authenticated official-main
restore, all seven successful external Lake batches, and the successful save
of the exact new external-cache key at 06:42:47 UTC.

Only the three pinned run/source/key constants changed in the bootstrap
(SHA-256 `fa6d74f207a2e122fe7d693b003da7e7b179e62f073b63735ebc7a6f0f02381e`).
Each of the three workflows now prefers that literal key and skips a duplicate
external-cache save only when that exact key was actually restored. The
source-qualified project-progress save remains unchanged. The existing
compiler/configuration/ABI validation, honest producer receipt, fallback
transport, stock Lake hydration, exact project qualification and fresh owned
checking are unchanged. The reviewer reran the bootstrap rejection self-test
successfully. This is transport review only; the full action remains pending.

## Fourth full-run diagnostic: explicit metric instance

Full run
[48246421794](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48246421794)
at `8678c7e065a57dea7fd4cb7ecfa28dfe9cdd5fd4` produced eleven fresh passing
module receipts with stable inputs, including the corrected `MovingGeometry`.
Only `Main` failed, and seven higher modules were blocked. The provider-bound
original ZIP has SHA-256
`54f04a1c989195a4c27f525315c445a9f12018a66e8d50cf146a4839b4702533`.
The sole original error at `Main.lean:155` reports an unresolved
`PseudoMetricSpace` metavariable in a bare `dist_nonneg` argument to
`nlinarith`; its unchanged log is preserved under
`/tmp/jain-5f89-env/nearby-full-48246421794-logs/`.

The repair instantiates that same nonnegativity theorem explicitly at
`dist v.map (preglue R)`. The same explicit carrier annotation is used in the
final `mul_nonneg` argument of the coordinate-state assembly; this second site
was not a separately reported compiler failure. The inverse-source reviewer
independently checked the two-site diff against the original error: the radius
arithmetic, constants, assumptions and public statements are unchanged.
Repaired `Main.lean` has SHA-256
`7bb101c59ec1bb4c89490ababaff8312433c02ccf4358c4740dc5acda5104f8d`.
Fresh compilation of this repair, all higher consumers, the audit and full
original-artifact acceptance remain pending.

## Fifth full-run diagnostic: original brane namespace

Full run
[48248255389](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48248255389)
at `3a06a37ffa90ad4e1b16b230256dcae397f7d433` produced twelve fresh passing
module receipts with stable inputs,
including `Main`. `Compact` and `Moving` failed, and five higher modules were
blocked. The original ZIP is 26,582,422 bytes with SHA-256
`e15b2c5ee3b5a8448b5ce25566a79a2eca96346bdb3058c7140b3287e8ed44f0`;
the reviewer independently rehashed those saved bytes and read the original
strict receipts. The unchanged failing logs are under
`/tmp/jain-5f89-env/nearby-full-48248255389-logs/`.

Both direct failures first report the unknown identifier `BraneData` in the
original brane-track declarations, followed by local-model alias diagnostics.
The original type is declared in `JainFirst.NativeInterface.V2.Data`, at line
27, inside the namespace `JainFirst.NativeInterface.V2`. The repair opens that
namespace in `Compact.lean` and `Moving.lean`. The same concrete setup defect
was present in the two blocked family consumers, and the same one-line
namespace addition was applied there. Every predicate, theorem statement and
proof body is otherwise unchanged.

Reviewed SHA-256 values are `9d047fd612353eeac7e37acfbe6ef5e085348901325b833c6016e1e3e2659f82`
for `Compact`, `c2c17aa4e6393b9c7481671090060d2f3a0c623c6caafc0940c35e15b910b7eb`
for `Moving`, `11c1315bc5b54ab1c18d3d195feb6e8a03a3796b55974bff6c41ccc790f3f388`
for `CompactFamily`, and
`460e13f6adaadf819b669592f817a29fd2277dbe63cd81da5b2893183dae49c7`
for `MovingFamily`. Root and the coordinate-jet reviewer independently checked
the original type declaration and both family changes; the inverse-source reviewer checked the two direct
repairs against the original logs and source declaration. The later alias
errors are treated as potentially cascading until a fresh check confirms the
complete repairs. The two family files remain untested beyond the previously
blocked status. Full compilation, audit and original-artifact acceptance remain
pending.

## Sixth full-run diagnostic: captured section-variable notation

Full run
[48249786320](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48249786320)
at `a05418f81cf1e3230ce587d90798f7f73431771a` still has twelve passing
modules, two direct failures and five blocked consumers. The original ZIP is
26,581,483 bytes with SHA-256
`fe696e961f7c697c793a7ed481327b143eff541ebe1b716012f3df03669b8a7c`;
the reviewer independently rehashed it and read the original strict receipts.
The original logs
under `/tmp/jain-5f89-env/nearby-full-48249786320-logs/` show that the
`BraneData` errors are gone, while the captured `D` errors remain in the
section-variable declarations of `Compact` and `Moving`. Thus the alias issue
was not fully explained by the preceding namespace errors.

The repair expands `Target` and `IM` only in those section-variable
declarations, with the same correction propagated to the two blocked family
files. Every compact target is literally the same `D → UnitSphere`. Every
moving target is literally the same
`CobordismFixedBoundaryAmbient (D → UnitSphere)`, with the identical ordered
model product of the complex model, two real two-dimensional models, and
`sphereProductModel D`. The original form, endpoint sets, tracks and branes
therefore retain their intended shared ambient type. The theorem, predicate
and proof text is unchanged.

Reviewed source hashes are
`26c72818a4fc8590a4ce9d9bb0ccc34a0afbaa9e78260386b56ce89f779cbfaa`
for `Compact`, `5595cc2c5af9ec5a5dd624094cace1cc804a4f6a2d321027625d8a2b29f9c530`
for `Moving`, `c1293dc43befefe82d9d1606040829a747a517552147096f7ac1d25f943c4429`
for `CompactFamily`, and
`1a0cb63b0d30323a9732f294353ad52c5a9fdacf9402ff299bee4f32b89cd9f3`
for `MovingFamily`. Root and the coordinate-jet reviewer independently checked
the family expansions against the exact notation definitions; the inverse-source
reviewer did the same for the direct compact/moving repairs.

A separate tiny diagnostic using the pinned Lean compiler reproduced the
captured-variable error with `Target := D → Nat` in a `variable` command.
Expanding only that command's type passed while keeping the theorem's notation
unchanged. Both invocations used `-j1 -M512`; neither imported project or Mathlib
sources. The original diagnostic receipt is
`/tmp/jain-5f89-env/notation-variable-diagnostic.json`. This confirms the syntax
repair mechanism only. Fresh checking of these four actual modules, the upper
consumers, the exhaustive audit and original-artifact acceptance remain pending.


## Seventh full-run diagnostic: original coordinates and factorwise geometry

Full run
[48251628336](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48251628336)
at `9ec16bbe2b72ccc525d2ab2b0dc73a6fbc953421` produced twelve fresh passing
module receipts, two direct failures (`Compact` and `Moving`), and five blocked
higher consumers. The original ZIP is 26,588,188 bytes with SHA-256
`e53a2f4de03fdb9c9eb9e2f02959a13aea0efcd0d3879c42e1732b3490dac9d1`;
the inverse-source reviewer independently rehashed the saved bytes and read the
original receipts and failing logs under
`/tmp/jain-5f89-env/nearby-full-48251628336-logs/`. The captured section-variable
errors are now gone. The remaining reported errors concern the original chord
coordinate namespace, the compact jet-space properness instance, and an
unimported full ambient isometry theorem.

All four compact/moving modules now open the existing namespace
`JainFirst.Unconditional.ContinuationBreakingPreglue`, where
`ChordFlowCoordinates` is declared in `Coordinates.lean:71`. `Compact` and
`CompactFamily` also reactivate the existing local instance `assemblyJetProper`
from `ContinuationBreakingFrames/Assembly.lean:437`. This is the original
finite-dimensional properness proof for arbitrary finite `D`; it introduces
no properness assumption and does not substitute the specialized `Dart`
instance. The two family files were blocked in the actual run; these matching
setup corrections are source-reviewed, not reported as fresh compiler passes.

The full ambient inclusion isometry already has a short factorwise proof in
`CrossBlock/Compactness/Cylinder.lean:70–81`, but that module is outside this
lane's import closure. `Moving` now contains a private theorem with exactly
that credited proof: the literal inclusion equals the product map of the
identity on the complex factor, the two sphere subtype inclusions, and the
finite sphere-product inclusion. Each factor is an isometry for the existing
product metrics. Both nearby-coordinate proofs use this private theorem in
place of the unavailable name. The public theorem statements and imported
modules are unchanged. The exhaustive audit selects declarations by their
actual origin module, so this private lemma remains within its audited scope;
no new public-head inventory entry is needed.

Reviewed SHA-256 values are
`594d780e40561e3a771a562cd7510e602e7dacb02cb913f75867df619c62425d`
for `Compact`, `25296cfe5153e38045cfb98236db26ba1dd9fc96d221b5b506df16642af0bbf7`
for `Moving`, `e764572093cde834f5be8014fc49511a9ef09d8c422ffef8822e0b8b3838ca38`
for `CompactFamily`, and
`d5c5ccce54dbb325be9c54aeaadfb5efda6a507c803be9d203611d3ab179def5`
for `MovingFamily`. Root independently reviewed the compact and family
changes. The inverse-source reviewer checked the direct compact repair
against the exact original errors and instance declaration, and independently
compared the private moving proof with the original factorwise proof. Root
and the cache reviewer also approved that moving proof; the coordinate-jet
reviewer checked the generic compact instance. These repairs preserve the
original retained family, ambient metric, coordinate source and theorem
assumptions. Fresh checking of these four modules, all higher consumers,
the exhaustive audit and original-artifact acceptance remain pending.


## Eighth full-run diagnostic: bundled compact inclusion

Full run
[48254081503](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48254081503)
at `80f687d0ea1290bff8ba33d1535d04f3748ddb30` produced fourteen fresh
passing module receipts, including both `Moving` and `MovingFamily` with stable
inputs. Only `Compact` failed; `CompactFamily`, `Paper`, `Consumer` and `Audit`
were blocked. The original ZIP is 27,145,205 bytes with SHA-256
`0eb69c1e382be8f832765bc8bb4debd31a5302ab6299531058f3336e839db5bd`.
The inverse-source reviewer independently rehashed those original bytes and
read the strict receipts and the unchanged compact log under
`/tmp/jain-5f89-env/nearby-full-48254081503-logs/`.

The two actual compact errors at lines 69 and 95 require the isometry of the
bundled smooth embedding, while the supplied theorem names its underlying
sphere-product function. The definitions hidden by the module boundary are
not definitionally unfolded there. The repair adds the private theorem
`compactSphereProductInclusion_isometry`, using the exact public coercion
rewrite already present in
`Pairwise/CobordismFixedBoundaryAmbientFrame.lean:258–259` and
`Pairwise/CobordismFixedBoundaryFullAmbientNorm.lean:81–82`. The original
embedding definition at `AmbientFrame.lean:242–245` wraps precisely that same
sphere-product inclusion. After the public equality rewrites the map, the
existing `sphereProductInclusion_isometry` proves the goal.

Both compact proofs use this private bridge. No public statement, metric,
assumption, source family or import changes. The private declaration is covered
by the existing actual-origin audit, without adding a public-head requirement.
Root and the inverse-source reviewer independently checked the original error,
wrapper definition and established coercion equality. The repaired compact
source has SHA-256
`57adfa38e8f30643401d20138bc568a3192fe9b76fb2c4ac4df790393bdb9dbc`.
No family file was edited in this repair. Fresh checking of `Compact`, the four
blocked consumers, the exhaustive audit and original-artifact acceptance
remain pending.


## Ninth full-run diagnostic: paper supplier elaboration

Full run
[48255455825](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48255455825)
at `5de349e5482fa9353159eb1f6b0f01c498487fff` produced sixteen fresh
passing module receipts. The compact inclusion bridge and `CompactFamily`
now pass with stable inputs; both moving modules already pass as well. Only
`Paper` failed, and `Consumer` and `Audit` were blocked. The original ZIP is
27,608,473 bytes with SHA-256
`ea490846f5f997b7c311ab445cfddd2df360f407207af6cdf146bf689a768c30`.
The inverse-source reviewer independently rehashed the original ZIP and read
the strict receipts and original paper diagnostics under
`/tmp/jain-5f89-env/nearby-full-48255455825-logs/`.

Four errors concern the ordinary endpoint supplier after transporting across
the original `compactIncoming_support_eq`. The prior `simpa using` elaboration
instantiated the supplier's implicit continuation datum, tracks and endpoint
paths with unresolved metavariables. The repair first rewrites the goal by
that same original support equality, then applies the same
`ordinaryEndpointEndJets` supplier with its expected type. This affects exactly
the ordinary-to-incoming, incoming-to-ordinary, ordinary-to-selected-incoming
and selected-incoming-to-ordinary branches. No endpoint, ordinary stage,
weight, supplied rate or stored datum changes.

The moving branch's first multiline application was parsed outside its inline
case body, leaving arguments unconsumed and the other alternative missing.
Each of its four alternatives now places `exact` on its own indented line
with deeper argument continuations. The complete proof terms are otherwise
identical: both Boolean directions retain their literal physical profiles,
their original outgoing or incoming rate certificate, the original `he` for
the incoming case, and the same selected parameters `p` and `bCyl`.

The coordinate-jet reviewer authored these proof elaboration/layout repairs;
the inverse-source reviewer independently checked their exact diff against
the original errors and the all-nine contract. Every public declaration header
is unchanged, and no new premise or narrower constructor carrier appears.
Repaired `Paper.lean` has SHA-256
`7ff272695e3438c31ebab3bc9ff1d5a193843ca38aad30221783549622794614`.
The sixteen successful lower roots do not by themselves accept the action.
Fresh checking of this paper proof, `Consumer`, the exhaustive audit and the
original full artifact remains pending.
