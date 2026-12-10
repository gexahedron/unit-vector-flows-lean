# Original identity-face count: source checkpoint

Claim: [#260](https://github.com/gexahedron/unit-vector-flows-lean/issues/260).
Action: `continuation-homotopies--identity-face-count`.

This contribution targets the native identity face at the original selected
cylindrical member, weight, full endpoint paths, and relative parameter.
It is based on the tested identity-regularity sources in PR #205 and retains
that work unchanged. The source checkpoint is not compiler acceptance.

## Mathematical work

`Index.lean` identifies a supplied actual identity state derivative with the
original certified weighted operator from its off-shell physical residual.
It transports the original full index and Fredholmness and uses the physical
translation kernel to exclude nonstationary solutions of index zero.

`Stationary.lean` derives the stationary strip's original full index zero
from the established cylindrical class/index theorem, for the same retained
outgoing and incoming profiles.

`Weights.lean` proves that the stationary strip has zero in the installed
integral coefficient class and weight one for the original continuation
character. No new normalization or replacement weight is introduced.

## Attachment to every original native packet

The tested `zeroChosen` proof in PR #205 obtains a certificate and proves
`L = C.linearization`, but its exported existential retains only
surjectivity. The definition `select_retainedStageSection` consequently does
not expose an index comparison with that certificate. Onto-ness alone does
not imply such an equality.

The new source proves a comparison for every originally supplied packet
`P`, including that existing selector. `RetainedComparison.lean` uses the
packet's own reference frame and compact tube to construct an auxiliary
ordinary section with the certified section's actual smooth normalizer.
`SameCompactTube.lean` identifies the literal `P.stateDerivative` from its
physical dense-core residual. `FrameGauge.lean` and `ExactConjugacy.lean`
then give an exact bounded first-jet conjugacy on the completed trace
spaces. This transfers Fredholmness and the full certified index without
changing `P`, its section, its derivative or its original weight.

`NativeCount.lean` supplies an exact equivalence between the full native
zero-neck fibre and the ordinary reading, with inverse preserving the
complete square and chord paths. Its final statements quantify arbitrary
originally supplied packet families `P(u)` and use the actual index of
`(P u).stateDerivative`. Distinct complete chords have an empty index-zero
fibre. Equal chords have exactly the stationary solution. Stationary
index zero is obtained from the two actual transverse cylindrical test
profiles, including the incoming empty proper stage; no additional chain
energy law or target-index comparison is assumed.

`NativeWeight.lean` identifies the installed relative continuation class
with the autonomous class of that same square, in the original labels.
It proves zero full class and original installed coefficient one. This
is included in the final equal-chord count theorem for the same edge units.

The final `selectedNativeIdentity_*` corollaries specialize the result to
exactly the existing `select_retainedStageSection`, with its original
selection windows, selected stage regularity and end-rate witnesses.
These exports contain no supplied packet-family or target-index premise.

The earlier `Selected.lean` stronger-existence theorem remains a separate
intermediate result. The final count does not use it or select a replacement
packet. Likewise the generic supplied-operator results in `Count.lean` are
not a substitute for the final native-fibre attachment.

## Validation and status

The expanded snapshot has not passed the complete check. The earlier eight-root
snapshot `a12d704ca6acfa7f1b806e1fa334b091135061a1` was checked by
[run 48540325453](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48540325453),
attempt 1, helper `7448ac2067c0d9d643cdb03e47f7547d2418c246`.
All 32 dependency warmups passed. `PrescribedNormalizer` and `Weights`
passed incremental checks. `FrameGauge`, `Index` and `Stationary` failed;
the other owned roots were blocked by those imports and the fresh Audit
did not run. The repairs address the reported namespaces, missing direct
import, compact-bound inference and explicit trace-plane expressions.
No warning or audit requirement is weakened. This diagnostic failure
cannot validate the expanded twelve-root snapshot.

The twelve-root retry checked source
`78d6c0da9a4f4a11bbcf5ff76661c645565c99e7` in
[run 48546364632](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48546364632),
attempt 1, helper `43dddb0157f139a0fe6289edbdf6a63b94365eea`.
All 32 dependency warmups passed again. `PrescribedNormalizer`, `Stationary`
and `Weights` passed incremental checks. `FrameGauge`, `Index`,
`SameCompactTube` and `NativeWeight` failed; the other five implementation
roots were blocked. The fresh implementation checks and Audit did not run.
The exact diagnostic guard, transport record and seven attempted owned-root
logs are retained in `retry-feedback/`.

The retry archive is artifact `16408011566`, 9,868,180 bytes, SHA256
`fa4099c246c6777f8b776506e4bdf48f3fdb7ce9f37cba8399af70298a56ef86`.
Its source-bound guard SHA256 is
`aa88346277c26bd0b26adce10e0983712db03783cf9f0b9d4aa355bfc92d60fb`.
The next source repairs make section-dependent binder expressions explicit,
qualify namespace-sensitive constants and resolve operator-norm inference.
They retain the same public mathematical statements and all audit gates;
they require a new actual compiler check before acceptance.

The next retry checked source
`0970776ee1dfee2b8645c09560b53301fe6c29d0` in
[run 48551070967](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48551070967),
attempt 1, helper `3de1b78261f8ebcc5ee373c9bc776e52c6b7c5d0`.
All 32 dependency warmups passed. Five owned modules passed incrementally:
`PrescribedNormalizer`, `SameCompactTube`, `Stationary`, `Weights` and
`NativeWeight`. `FrameGauge` and `Index` failed; the other five owned roots
remained blocked. Fresh checks and Audit did not run. The complete compact
diagnostic record is in `retry2-feedback/`.

The retry2 diagnostic artifact is `16409136728`, 9,866,443 bytes, SHA256
`8b027387ddd27a9c82c6c486fcd85a0ca13a7d183f5673b982510fd188c78f40`;
its guard SHA256 is
`5e85e9d2b9731cdc219afa774ec05f02eb4911510ac4ebc7f2eda3d495fb27c1`.
The subsequent repairs remove contextual projection quotations, explicitly
retain the original section hypotheses used only in proofs, bind the
canonical operator seminorms, and identify the exact chain-rule composition.
These are source repairs awaiting a new full check, not acceptance evidence.

Independent compiler-artifact and mathematical acceptance of the fourteen
unchanged upstream dependency files is recorded in `peer-v14-review/`.
That review is limited to the exact tested dependency slice and does not
accept this still-unchecked count or change the peer action's ownership.

Run [48555161614](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48555161614),
attempt 1, helper `6ab83bfa2e0b92bad4ba5002a22695adb16e6c72`, checked
source `fd29d01c2f44941901e83f1fdf1ac4c22f588936`. All 32 dependency
warmups and eight owned incremental roots passed, including `FrameGauge`,
`Index` and `Selected`. `Count` and `ExactConjugacy` failed;
`RetainedComparison` and `NativeCount` remained blocked. Fresh checks and
Audit did not run. The complete compact diagnostic record is preserved in
`retry3-feedback/`.

The diagnostic artifact is `16410942126`, 9,878,751 bytes, SHA256
`9865cc0fcc6a4c83f668b8c93122b25315817bb4d886ddda82d32bd49f092d1a`;
its guard SHA256 is
`18a47f6ab3d4ade3aba1351a841b4dd7e220f0b0911731dd8bccd966c3d7eeec`.
The next Count repair substitutes the output chord while retaining the
input chord used by its stationary calculation. ExactConjugacy uses the
existing public closed-strip neighborhood theorem, the canonical bounded
continuous function norm scope, an explicitly typed linear derivative,
and the current nondeprecated addition simplification lemma. These edits
preserve the intended hypotheses and exact operators; a new compiler run
is still required.

Run [48560638416](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48560638416),
attempt 1, helper `f9f21552341cc16db60ce96acb91c5a822686cad`, checked
source `6bff486b22bde939aaaf6317c919349f6a4798db`. All 32 dependency
warmups and nine owned incremental roots passed, including the repaired
`Count`. Only `ExactConjugacy` failed; `RetainedComparison` and `NativeCount`
remained blocked. Fresh checks and Audit did not run. The complete compact
diagnostic record is preserved in `retry4-feedback/`.

The diagnostic artifact is `16412484141`, 9,879,604 bytes, SHA256
`af1b2a944af65384c61b0149078e9019e14dba1afdd0a0ef159283425111a456`;
its guard SHA256 is
`154263b571a16d42d284845fda2424b5af20a6ea57f10bebd5bf46cd4a9a3275`.
The following conjugacy repairs explicitly identify the translation
function in the affine-jet chain rule, use the literal zero-section map
to differentiate the horizontal residual, make the tangent-space linear
maps explicit, install the canonical spatial-jet norm instances, and
retain the exact compactified point in frame-range witnesses. They
preserve the public mathematical statements and require a new full check.

Run [48565324973](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48565324973),
attempt 1, helper `8ba256c444dd350d484f6e0fff62d96c9372d9df`, checked
source `6a061f91a9e912e1b9abd7d40bbcfbdb407b21d3`. All 32 dependency
warmups and the same nine owned incremental roots passed. `ExactConjugacy`
had no remaining type or elaboration errors, but strict `--wfail` rejected
unused-tactic, unused-private-instance and local-instance style warnings.
Consequently `RetainedComparison` and `NativeCount` remained blocked,
and the full fresh checks and Audit did not run. The complete compact
diagnostic record is preserved in `retry5-feedback/`.

The diagnostic artifact is `16415227102`, 9,876,522 bytes, SHA256
`f70c848cb4246f0598a024c7e02e616c52be148ed081fcd346dffd076c6c97df`;
its guard SHA256 is
`0c109eb71ca81f9e439f17e579f1a61fdbd5792819bb72ec5f484077a04dea2d`.
The following source removes the unreachable tactic, scopes out the two
unused finite-dimensional instances of one private lemma, and uses the
canonical local-instance binding syntax requested by the style linter.
All four public conjugacy contracts and the strict warning policy remain
unchanged. This remains a source repair, not full runtime acceptance.

A separate check supplied useful diagnostics for the identical
`RetainedComparison` source blob `f095c103baa00dc50320d76249f90a1dab034b9d`.
Its round-two source was `3e28ae2682eea44da09b49ae79a5f8bef5114c64`,
artifact `16417311030`, SHA256
`24424055a5a62acd995a847fc9f3f88ed961a94a6e802a111c0a47127e45aeb2`.
That check used a different `ExactConjugacy` file and its multi-round
controller has not been accepted as this contribution's compiler evidence.
The immutable matching-file comparison, actual three identifier errors,
and complete diagnostic limitations are recorded in
`peer-batch-round2-feedback/`.

The following RetainedComparison repair expands its existing ordinary-strip
notation literally at the three field projections. It retains the same
native solution, all original parameters and all intended hypotheses and
conclusions. This diagnostic reuse supplies no fresh-build or Audit
acceptance; the repaired source still requires the owner's exact check.

The owner's [run 48569903439](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569903439),
attempt 1, helper `bebb1bfd412a27e0ca61fce9e216e038d81a35a8`, then checked
the unchanged source `e3587bdf66c6e903ea6a0eee55de32e0f2fbb2e0`. All 32
dependency warmups and ten owned incremental roots passed, including
`ExactConjugacy` under the strict warning gate. `RetainedComparison`
reported exactly the same three projections already repaired in
`ca7a7e930b42391daf79fd7d9987f4921ec5a34c`; `NativeCount` was blocked.
Full fresh checks and Audit did not run. The complete compact record is
in `retry6-feedback/`, artifact `16417108785`, 9,877,548 bytes, SHA256
`488453506b212681bc4399603256c606d21b126c81d2357cf15c2f3198a6c1fa`.
Its guard SHA256 is
`5de7113945a4630faff60bda1e2b6adcc7b9b9fd560f005821d5fd7c2d7f14c5`.
The helper's one-line branch-specific concurrency change was independently
reviewed; its compiler, controller, cache and proof gates were unchanged.

The external check's third round reached the identical `NativeCount` blob
`36d0f0234a73dd8b328a90ee0369ef7e543295d0`, at proof source
`6a8d202edc79aafcee1747f189e2fcb58385b55f`. The complete diagnostic-only
record is in `peer-batch-round3-feedback/`, artifact `16415464962`, SHA256
`359dfb8c5b35c4f26192dbe2cecfc4e73bd3ed8509d32604db3b78bddb38cb11`.
That source has two differing imports and supplies no acceptance for ours.
The following NativeCount source fixes the endpoint notation substitution,
uses the existing exact continuation-map projection for finite energy,
and restores the canonical numerical and completed-space instances used
by the original selector. These are local proved definitions, not new
mathematical assumptions. The 21 public NativeCount heads and original
selected solution, index and weight remain the intended contracts.

The fourth external round, source
`c5ba40bce6b3f93b05260a40cb236c13dc41cff9`, supplied further diagnostics
for unchanged endpoint and profile proof blocks in a differing NativeCount
file. Its artifact is `16416664620`, SHA256
`7ba80584714e4d4713b359cf1381c00911493ac51477f9ee3949513ef2d3be1c`;
the record is in `peer-batch-round4-feedback/`. The combined repair derives
the underlying chord equality before applying subtype extensionality, and
uses the proved equality of the complete original lower embeddings before
the existing incoming/outgoing transversality theorem. It adds no target
conclusion as a hypothesis. The independently reviewed source is NativeCount
blob `e3dfbdabc7f082c146467b8bd36092f1bd40c380`.

The fixed external batch code, immutable round bindings and differing
sources were independently reviewed in `external-batch-review/`. All four
rounds failed before the complete fresh checks and Audit. They therefore
provide diagnostic provenance only, with no acceptance transferred to this
contribution. The owner's superseded checks `48572020441` and
`48569203277` were cancelled so the combined source can be checked; the
first was interrupted during donor restoration before its owned compiler
step. Neither cancellation is a source failure or proof result.

The upstream owner merged PR #205 at main commit
`188fe6093c418124f56034e20da6e59f71b024e6`. All fourteen imported source
blobs were rechecked against that main and match V14 exactly. Integration
therefore needs no separate dependency overlay. Its own action is retained
with the upstream owner's Conditional status and original prerequisites.

The complete 59-member diagnostic archive is artifact `16405526229`,
4,924,176 bytes, SHA256
`dde1243eedb7e808d44570191cb7e8cbff078dbe7283272ee2cdff66c9b02559`.
The failed run also published a source-qualified native progress checkpoint;
successful dependency progress may be reused after qualification, while
the final owned roots and Audit still require fresh checks.

The contribution manifest and Audit now cover all twelve implementation
origins, 70 public theorem/definition heads and six expanded definitions.
The runtime audit dynamically includes all private and generated declarations
from those actual origins and checks recursive axioms against the standard
three. These are intended audit requirements, not claimed runtime results.

Fresh strict roots, exhaustive originating-declaration and recursive-axiom
audit, and independent original-contract/evidence review remain required
before acceptance. The original action remains Open. The active blueprint,
manuscript, peer sources and common build controllers are unchanged.
