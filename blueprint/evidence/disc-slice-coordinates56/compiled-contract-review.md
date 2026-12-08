# Compiled public-interface and original-contract review

## Decision and scope

**PASS: the freshly compiled public interface at source commit
`cc8ec0f35701915c9795da2633935cfa0233fdfa` satisfies the preserved original
action `collar-coverage--disc-slice-coordinates`.**

Reviewer: the separate `paper_gap_audit` subagent, 8 December 2026. This is
the final mathematical statement-fit and compiled-public-interface review
of the same candidate covered by `candidate-contract-review.md`. The
fresh receipts now resolve that earlier report's pending compilation
condition. They do not turn this report into an independent archive,
GitHub API, exhaustive axiom-audit, publication, or merge attestation.
Those checks have separate owners and evidence.

The reviewer authored `InverseGeometry.lean`, `Inverse.lean`,
`Consumer.lean`, and `Audit.lean`, and also authored the scoped workflow
and packaging helper. This report therefore does not claim independent
implementation or audit-source review of those files. Independent review
of the inverse construction and consumer is recorded by the
decay/completion agent. The peer-authored `Decay.lean`, `Completion.lean`,
`EndCoordinates.lean`, and `Main.lean` were independently source-reviewed
by this reviewer before compilation; their exact bytes remain unchanged.
The root assigned the separate exhaustive audit-source/transcript review
to the decay/completion agent.

No proof source was edited, no compiler was run locally, no archive was
downloaded again, and no blueprint status, publication, or commit was
changed during this review.

## Executed candidate and receipt binding

The reviewed packet is the already verified extraction at
`/tmp/jain56-build/remote-ci/scoped-48162644482-verified/verified/`.

| Identity | Exact value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Pull request source | `cc8ec0f35701915c9795da2633935cfa0233fdfa` |
| Tested integration commit | `a4c2a140b8aa08f1e39e5627c024edc0bf956570` |
| Checked base in the executed plan | `413e8e2bd5767d0e1021e160785c47700836b884` |
| Scoped workflow run | `48162644482`, attempt `1` |
| Build job | `147818992848` |
| Compiler | Lean `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Compiler SHA256 | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |

The source head and the tested integration commit are distinct identities.
The independent transport/source report records the external API checks
and the exact ordered integration parents. This review uses its extracted
packet and explicitly binds the proof bytes below; it does not repeat or
replace those external checks.

For all eight roots, this reviewer compared the packaged source bytes with
the corresponding `cc8ec0f...` Git blobs, the current worktree bytes, and
the source hashes recorded by `run/strict-results.json`. Every comparison
was equal. Git reads used `GIT_NO_LAZY_FETCH=1` and
`GIT_OPTIONAL_LOCKS=0`. Each fresh record reports `status = passed`,
`exit_code = 0`, `inputs_stable = true`, and six output hashes. Every
actual compiler command contains `-DwarningAsError=true`.

The main build summary records exit code zero and
`strict-roots-passed-review-required`. The packaging manifest and receipts
continue to label themselves compiler evidence requiring independent
review; this report preserves that distinction.

| Receipt or review | SHA256 |
| --- | --- |
| Packaged `manifest.json` | `38f31588c13b4236460d6ba2d1698ec076b54f7f7cbc0a679405dfec18ae4e81` |
| Packaged `run/plan.json` | `6f10e68ba5563cbaec738eb5ca1bbe303c3997a09c3f5d03254d3f3783e043e9` |
| Packaged `run/summary.json` | `793eae0219da0c0ec232e97b4a59ebf10dce3ff591b3482ab814f7c512070e6d` |
| Packaged `run/strict-results.json` | `955923a45488f93dd5728670e74d7dfb01c326f77dd8d98c2ce042e8b2f7594e` |
| Independent `transport-source-verification.json` | `3f515812cb9ef75b013dd12f21ba72357553eb12431cb98761cfbf3265fa099b` |
| Earlier `candidate-contract-review.md` | `1b4577a9c987e5f7b68a787a7d6168dfd83af2b1aec07ee2b2b386c222bca7e3` |

The earlier report provides the detailed independent review of the actual
ambient decay, late inverse identification, first jets, exact traces,
completion, and final centre rewrites. The matching source hashes bind
that reasoning to the successful fresh run.

## Exact source and public-output hashes

Source paths below are relative to
`JainFirst/Unconditional/DiscSliceCoordinates/`.

| File | SHA256 |
| --- | --- |
| `InverseGeometry.lean` | `a538655228bdc2a906bc7fe877511cbd1c976277b3081ee51dc3c20f7b198530` |
| `Inverse.lean` | `796d1988af5a4d327a644d83d93ceabf60d8b1fde0fdd269def002bcda06e721` |
| `Decay.lean` | `3a40ab2da1612739a2da22d338cec6cf783bfb83de76bf3f1ccd35456cd07ab6` |
| `Completion.lean` | `1688879679ea0f4feceb403f47f8774599866f31c3a4a205953c605755c8b6af` |
| `EndCoordinates.lean` | `3fd4d26cc44a600fb4cb062cd0e323d252e8df698039421347379df42e90228c` |
| `Main.lean` | `fa46557f8bd7564beff46dd69aac33ff0750bc70948d8c515da6eae492d279db` |
| `Consumer.lean` | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |
| `Audit.lean` | `509b44b76b9bbf11e108d50286ba46de28e1002c64ee2b49a131fe2e820b6247` |

The actual six packaged outputs for each of `Main` and `Consumer` were
rehashed and matched against their fresh records. In particular:

| Compiled public module output | SHA256 |
| --- | --- |
| `Main.olean` | `9dcc999a21624d5676fc7159b16b04e6c945a727b4822791d4c444f10d263255` |
| `Consumer.olean` | `3ef2089e1ba3779a9e80fbe7a4bcfd1920f02f6a55c841de027c5a49a4a99b9f` |

Both corresponding fresh compiler logs are empty, matching SHA256
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
The executed audit transcript reports both
`JainFirst.Unconditional.DiscSliceCoordinates.exists_joint_original_coordinates`
and
`JainFirst.Unconditional.DiscSliceCoordinates.retained_joint_coordinates_original_contract`
as theorems owned by `Main` and `Consumer`, respectively, with
`private = false` and `required_public = true`. These entries corroborate
the public declarations in the successfully elaborated source. Their
recursive axiom lists contain only `propext`, `Classical.choice`, and
`Quot.sound`.

The complete audit log has SHA256
`ea229a8f276ada4d8e0762b26fa41b6a4bac8e23c26b8957018b0edb1eba4b0b`.
Reading these two interface entries is not the independent exhaustive
audit review of all originating declarations; that separate review
remains required for aggregate acceptance.

## Preserved obligation and compiled statement fit

The preserved `original-action.json` has file SHA256
`7f01229df9accff23737af7144a1aa78353fbfea9dc2420b7b17b319b82d3ea5`
and canonical sorted-key JSON digest
`5eb306c3918ca6c7a4c1712c61b046f843023d4114fab3cabd3577e25394a62a`.
The original `contract.md` has SHA256
`d855725ccfadbb172fc2f44588ffa19814e92fa8f6bb143e5622615f2fb017d0`.
These are unchanged from the preimplementation obligation.

That obligation asks for a uniform positive physical tolerance and value
constant for the complete retained face carriers, constructing a state in
the actual completed source and coordinate region whose literal
compactified map is the supplied same-ended native strip. It retains the
original W, full ends, weight and end estimates, and requires completed
source membership from actual first jets and decay.

The freshly compiled expanded consumer is
`retained_joint_coordinates_original_contract`. It assumes the same
`RetainedJointOriginalDiscW P δ`, its
`RetainedJointOriginalUniformFrames W`, `StageWeight G φ P δ`, and the
retained `OriginalLocalPacket` at that same δ. Its conclusion places
`∃ η > 0, ∃ C > 0` before the conjunction of the full ordinary and
local-S universal clauses. Its proof takes `C = U.bound`, using
`U.bound_pos`, from the peer-authored main theorem.

| Required feature | Exact feature of the compiled interface and construction |
| --- | --- |
| Uniform positive tolerance | A single `η > 0` precedes both universal clauses and every stage, face, node, scale, and strip. |
| Uniform positive value constant | A single `C > 0`, concretely `U.bound`, precedes the same clauses. |
| All ordinary stages and original marked faces | Every `stage : Finset E` and `c : RetainedOrdinaryDiscCarrier P stage` is quantified, including the empty stage. |
| All original local-S faces | Every `j : RetainedOriginalTrineDiscCarrier F aL` is quantified, retaining its original chord, side, and face. |
| Sufficiently small positive scales | Every node and every `ε` with `0 < ε` and `ε ≤ 1` is covered by the same tolerance and constant. |
| Original complete ends | The strip types are `Strip (P.data stage) c.1 c.1` and `Strip (F.data aL) j.1 j.1`, preserving the full chord objects. |
| Physical distance on the compactified square | Both the premise and bound use `dist w.map (ordinaryPreglue ...)` or `dist w.map (TrineFace.preglue ...)` directly. |
| Same retained section | Each clause defines `Q` from the supplied W's literal `ordinaryMeasured` or `trineMeasured` section. |
| Actual completed source and original weight | The returned state has type `FaceConformalW1p` at that same side, node, ε, δ, and `Q.native.chart.planes`. |
| Original coordinate region | The conclusion explicitly contains `b ∈ Q.region`. |
| Literal compactified-map equality | The conclusion explicitly contains `Q.map b = w.map`. |
| Original physical value reader | The estimate is on `‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖` with upper bound `C * dist w.map originalPreglue`. |
| Actual first-jet membership argument | The main proof invokes the original ordinary/local-S end-decay construction and `exists_conformal_state_of_exp_decay` on the same inverse field. |
| No small completed-source-norm condition | The theorem neither assumes nor concludes smallness of the completed conformal source norm. |

The main proof chooses

```text
η = min ηO (min ηT (rB / (U.bound + 1))).
```

For physical distance d below η, the value radius
`r = U.bound * d` is nonnegative and satisfies
`r < rB < W.radius`. Thus the previously established exact trace iff
theorem applies to the actual recovered field in the same original tube.
The native strip's original boundary conditions give membership in those
trace planes. No replacement tube or separately assumed inverse field
appears in the final hypotheses.

The first-jet decay arguments can choose derivative constants and a tail
cutoff for each fixed row. That dependence does not alter η or C and is
used only to establish integrability in the original weighted source.
The complete original local packet supplies the empty ordinary stage as
well as the original local-S cases; the proof does not silently drop the
empty stage on the strength of `StageWeight` alone. Completion uses the
existing `SpatialStripDecayingState.exists_regional_state_of_exp_decay`
and transports through the original `Q.sourceEquiv`.

No assumption supplies the requested completed-source state or the final
coordinate membership. The originally named frame, trace, and end-decay
inputs are used to construct it. The precise compiled conclusion therefore
discharges the preserved original action without weakening its quantifier
order or substituting a small-source-norm conclusion.

## Paper correspondence and acceptance boundaries

No mismatch with the preserved original action or the paper-side
coordinate obligation was found. The result is the coordinate and
completed-source ingredient for the geometric gluing boundary description
around `eq:pair-square` in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. It retains the
original ends, marked faces, tubes, weights, and literal maps. No
manuscript amendment is required for this ingredient.

The result does not itself construct a corrected Floer solution, a uniform
PDE right inverse, a collar, an arbitrary-building compactification, or the
entire unconditional Jain theorem. The separately recorded disc-norm
obstruction and rooted-building encoding repair are independent of this
coordinate construction and are not premises of this proof.

This report supplies **PASS for compiled-public-interface and
original-contract fit only** at the exact source and receipt hashes above.
The independent transport/API verification, independent exhaustive
axiom-audit acceptance, exact publication-source compatibility, and final
repository promotion remain separately evidenced gates. Any later change
to the owned Lean sources requires a new source binding and appropriate
compiler and review evidence before this verdict can be reused.
