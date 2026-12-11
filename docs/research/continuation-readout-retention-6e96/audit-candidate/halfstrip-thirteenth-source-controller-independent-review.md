# Independent HALF13 source and controller review

## Result and scope

**PASS for the bounded source repairs and immutable controller binding below.** This is readiness for the next hosted validation, not compilation or contribution acceptance. The reviewer did not author these source/controller edits. The native workspace was offline; checks used complete immutable GitHub source readbacks, original diagnostic text, Git commit/comparison APIs and JavaScript byte comparisons. No native YAML/Python/Bash parser, Lean/Lake invocation, archive download or acceptance-wrapper execution is claimed.

The full action `continuation-maps--breaking-sliced-inverse` remains **Open**.

| Final object | Identity |
| --- | --- |
| Proof source | `77f871aff890354c0b691696bc41299c0db4b0ba` |
| Proof tree | `0c3a0a951f65553fb62df4a88f37e8c3e62d3183` |
| Proof parent | `4b1f517df4b92cd5c6272e4f219ed065202c6a87` |
| Controller | `93c932a0016d5f3558cd56054fd6bb53e2b53507` |
| Controller tree | `3dce52c5b7189ce715fa086c4c07b52e30461cd6` |
| Controller parent | `a949ae9549d416a47f6f8969e84ea375427f605b` |
| Workflow | `.github/workflows/ordinary-halfstrip-symbol-reviewed-cache-6e96.yml` |
| Exact final workflow | 27,467 bytes; SHA256 `b31ed1ff7cbbd5e72ed33d0884963a294362bdaba644f30428a74b5987e013cd`; blob `b875e9d8508c85166cbdfcac49c600a999e8661c` |
| Intended validation branch | `validation/continuation-ordinary-halfstrip-symbol-repair13-6e96` |

## Original failure and the review finding

The reviewer fetched the complete original incremental diagnostic as Git blob `d49915a4a0be2c00d22410624e975e04856b107c` and independently confirmed its exact 16,042 bytes and SHA256 `3b7563f474391194117489f4caf0ad857597f9d4d34e39256ebf0c7f53a935f2`. It belongs to source `f50fc860c930820ae396ff0381ff7ea7ae1111f9`, original run `48706819234/1`, job `149719980558`, producer `9c86f7cfd846f69841770a5498d03a8f0ae78a3e`.

That original diagnostic contains two required-owner failures:

1. `NativeContinuationPreglueOrdinaryResidualCovariance` reports captured unknown `E✝` constants at the ambient variable declaration, original lines 60–67.
2. `NativeContinuationPreglueOrdinaryAmbientJet` reports the automatically included but unused `[DecidableEq E]` instance on `preglueAmbientFirstJet_eq_finite`, original line 166. The required-target failure list contains this owner too.

The initial `4b1f...` source and `a949...` controller addressed the first item. During this independent review, the second observed warning was flagged as an outstanding strict-gate blocker. The author then produced the final source `77f871...` and rebound controller `93c932...` before activation. The first incomplete candidate is not represented as a complete repair, and the warning-only build is not counted as a successful strict validation.

## ResidualCovariance: exact ambient variable expansion

The source change in `4b1f...`, retained unchanged by the final `77f871...`, affects one ambient `variable` command in:

`JainFirst/Pairwise/NativeContinuationPreglueOrdinaryResidualCovariance.lean`

| Version | Bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| Original `f50fc...` | 18,729 | `8ff5e22e0d3f8a7f3cf92eeebf5600f7eebd9740e130f87340afbf15f90d00d7` | `d4850700516f3619c35384bb80523977579b3c42` |
| Final | 19,276 | `87d13a145ef3916663444f9434111e557ee9eda360283b0530e020fb02dd49d3` | `4d65dbb3ae658bd6d8094f5201c018c7041c7c0d` |

The reviewer read the original and replacement variable blocks and the local notation definitions immediately above them. The substitutions expand the same original data:

- `D` means `Dart E`.
- `Pt` means `Dart E → UnitSphere`.
- `Iₛ` means `sphereProductModel (Dart E)`.
- `σ` means `sphereProductForm (Dart E)`.
- `incl` means `cobordismFixedBoundary_sphereProductInclusion (Dart E)`.
- `Square` means `ChordInterval × ChordInterval`.
- The existing opened `StripData` and `Strip` are explicitly qualified as `Floer.StripData` and `Floer.Strip`.

The explicit `I` and `M` arguments of the original strip and continuation data are the same sphere-product model and target already determined by the original form. The graph, incident-edge equivalences, axes, mixed stage, physical strip, original weight, fixed coefficients, completed ordinary section, source square and preglue frame remain the supplied data. No new premise is introduced.

The exact old/new command occurs once, and independently applying it reproduces every final byte; reversing it recovers every original byte. The entire file after this command, including both public definitions, all five public theorems, the private `pointJet_clm_apply` helper and every proof body, is byte-identical. Imports, options, earlier section variables and local instances are unchanged.

The inspected source change is a direct response to the actual captured-variable errors. This review does not claim an already compiled public type for the formerly failing declarations; their actual elaborated types remain subject to the next fresh audit.

The author's exact diagnostic/old-new record is [halfstrip-thirteenth-compiler-repair.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/77f871aff890354c0b691696bc41299c0db4b0ba/docs/research/continuation-readout-retention-6e96/audit-candidate/halfstrip-thirteenth-compiler-repair.json), 3,444 bytes, SHA256 `721f18037e471c198982651a9b828ebc9c9ead540d787a0f90cb70388e1adb99`.

## AmbientJet: observed unused instance, one declaration only

The final source adds exactly:

```lean
omit [DecidableEq E] in
```

immediately before the existing doc comment of `preglueAmbientFirstJet_eq_finite` in:

`JainFirst/Pairwise/NativeContinuationPreglueOrdinaryAmbientJet.lean`

The original source is 11,340 bytes, SHA256 `27164f93e81c0a005825ebc29c7336f0659d21cb42082a8277ef963f3c59f75b`, blob `84cd380cb010d11bf7078a5ee6db75a462670cb7`. The final source is exactly the independently predicted 11,364 bytes, SHA256 `9b1f95fa9c716bbf212db3f6a4f5e4b6f8f47f40d825d838fe7f19e1d39cd8a9`, blob `2286b927447d19455465f6492538a602d038e254`.

Removing this one scoped directive recovers the complete previous source byte-for-byte. Every explicit assumption, conclusion and proof line is unchanged. The directive applies only to this declaration; no linter is disabled.

The reviewer read the full helper statement/proof and its upstream helper. It uses no graph, stage or decidable-equality operation. Its actual tube residual depends on the supplied axes, original pair datum, original fixed coefficients/frame, exact continuation plateau and displayed full raw jet. The already existing `heightTubeResidual_eq_pair` helper also omits this same unused instance. The derivative argument uses the same open domain, fibre ball, local residual equality and original coefficient maps.

The semantic qualification is explicit: **the exported telescope drops the compiler-reported unused `DecidableEq E` parameter. This is not described as theorem-type preserving.** It adds no mathematical assumption and leaves the intended statement's substantive content intact.

All twelve selected source files were scanned for uses of this theorem. There are exactly its declaration, the required-head audit entry and one actual call in ResidualCovariance's final raw-jet covariance proof. That call supplies `axes A W hH hExact hz hzS 0 0 0 ...` and no explicit decidable-equality argument. The unchanged audit records the actual full type and reconciles its stored expression/origin/body; it contains no stale fixed telescope template that needs to be relaxed. The next real audit must still read and validate the resulting full public type.

The exact scoped change and honest telescope qualification are recorded in [halfstrip-thirteenth-strict-warning-repair.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/77f871aff890354c0b691696bc41299c0db4b0ba/docs/research/continuation-readout-retention-6e96/audit-candidate/halfstrip-thirteenth-strict-warning-repair.json), 2,240 bytes, SHA256 `12a90a6c8a2623d45c204818e4885f6b717a42944c244567f37fc564fec7a14c`.

## Immutable proof and controller deltas

Complete, bounded Git comparisons establish:

- `f50fc...` to `4b1f...`: exactly the ResidualCovariance owner modification and its new diagnostic JSON.
- `4b1f...` to `77f871...`: exactly the AmbientJet owner modification and its new warning JSON.
- `9c86...` to `a949...`: one modified workflow, with five literal groups across eight positions.
- `a949...` to `93c932...`: the same one workflow, with four literal groups across seven positions.

Both proof and both controller commits have the expected single direct parent and exact tree. Full source and workflow bytes were rehashed independently.

The first workflow transformation changes the repair12 trigger to repair13, four consumer-source identities, the immediate source parent, checkout depth 14 to 15, and the ResidualCovariance source hash. Its simultaneous inverse exactly recovers all 27,467 bytes of the parent workflow, SHA256 `af308b7d17c540e4ccedf4bfc5bc02935141659e2a9dbb3892a81d6e5d41621e`.

The second transformation changes four consumer-source identities to `77f871...`, the immediate source parent to `4b1f...`, checkout depth 15 to 16, and the AmbientJet source hash to `9b1f95...`. Its simultaneous inverse recovers every intermediate workflow byte, SHA256 `b5a5972171a5d5cb1a10cc482bd7e22e416e77219038b066e056fd8a10dc98a9`. Placeholder-based replacement avoids confusing the prior consumer hash with the next parent hash.

The reviewer read the complete workflow. Donor authentication, repository/attempt/job/workflow pinning, exact archive digests and sizes, marker and full-inventory restore, source admission, contribution planning, all twelve roots, the exact audit root, one-worker/10,000-MiB build, mandatory fresh checks, source hash collector, original readable records, save/pack/upload conditions and all acceptance qualifications remain byte-identical through both transformations. No error suppression, condition weakening, new archive-selection heuristic or cache-as-acceptance inference is added.

## Source/control bindings and current donor availability

All 21 complete public inputs at `4b1f...` were independently fetched and matched the workflow's exact SHA256 pins: twelve roots, seven controls, the contribution manifest and the parser. The final complete two-file Git comparison proves inheritance of every unchanged input at `77f871...`; the final AmbientJet and ResidualCovariance source bytes were also fetched directly and checked. The final workflow's entire expected-root dictionary matches those final source identities.

The manifest remains 975 bytes, SHA256 `4ff1e17fbbbfa4ab1759ccb85ffbca130165a79994e27d0b585a93c4e09fa119`, with the correct singular `action`, eleven implementation roots and one audit. The audit remains `01b5a9df32c2ec3d20db47afc2a19fa12124c1511523e4ba0bf8a320cdc65f30`; the parser remains `ea80109e5e2d05c63b0a3e04299f3597c94a554c27f848880516587598ae26e9`. Their exhaustive actual-origin, complete-type/body, closedness, safety and standard-axiom checks are unchanged.

The unchanged donor is original halfstrip run `48694880476/1`, producer `c7ed86d8e0d08615ef319a3aa162e312d8f7b601`, source `69c2fd569fdb585bbfc4dd5837d89d05c307671a`. A fresh public run-artifact listing independently confirmed artifact `16479819450` is unexpired, has exactly 3,293,033,833 bytes and digest `sha256:58a5d9f8d17ed31718b6aff934e66a1cbfb10d28f19e3b0eb874efd94d00c737`, and is bound to that original run/producer/branch. The artifact was not downloaded by this reviewer. Existing whole-archive authentication and restore remain obligations of the hosted controller.

The repair13 validation branch returned 404 at the review preflight. The reviewer has not activated a branch or invoked a validation job. Root retains activation ownership.

## Practical conclusion

Both concrete blockers in the cited original diagnostic now have narrowly scoped source repairs. No concrete new blocker was found in the inspected source/API/controller scope. The final immutable controller is suitable for root's activation decision.

This review does not establish that the next run will compile. Future elaboration diagnostics must be read from their original records, and contribution acceptance still requires the unchanged complete twelve-root fresh build and the actual full mathematical contract/origin/body review. The repaired half-strip package and the full sliced-inverse action are not declared complete by this source/controller review.
