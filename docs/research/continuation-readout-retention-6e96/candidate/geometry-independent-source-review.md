# Independent source review: same-witness readout geometry

Reviewer: `evidence_review`, with an independent selection-module review by `compile_monitor`.

Decision: **PASS for the stated mathematical implications and the source-level comparison. The six files remain UNCOMPILED research.** This review is not kernel acceptance, an exhaustive axiom audit, or closure of `continuation-maps--breaking-sliced-inverse`.

The production reference is `4152c8c12dfbdfed2709d3403e1e2b4870d8000f`. The saved research reference is `73103deb539318eb30f35ec079e48039670fb175`. This review includes the two ordinary-comment corrections to the constructor import headers. No theorem statement or proof changed in those corrections.

## Exact reviewed sources

The logical module paths below are under `JainFirst/Pairwise/` in the proposed overlay; they are not installed production modules by this review.

| File | SHA256 |
|---|---|
| `NativeSelectedContinuationReadoutGeometry.lean` | `96bf677a5c3d8b59cbdf6219caba769300e261fdd8169c73a74b5236eb1328f0` |
| `NativeSelectedContinuationReadoutMovingInjective.lean` | `f8bd4cff3262f1edace33075634e478fc1f1eb434c7663f4551f1761ab34f9cd` |
| `NativeSelectedContinuationRegularityReadoutCompact.lean` | `a548f373dc90208b3f71d56d8b736dc2a13b56cb4133fe523c4b2d1846c1ea78` |
| `NativeSelectedContinuationRegularityReadoutMoving.lean` | `2583babada392381f144c0bb7a90a92a6c1fca52c7938b45e6da31bfb01c2a76` |
| `NativeSelectedContinuationRegularityChartProperty.lean` | `b3d080a90137f217a65d20aa3653fd7323d0886a7748267071166ef59d199b55` |
| `NativeSelectedContinuationReadoutFrameChange.lean` | `ba615d1ee8b0663dbb54e1e698315d29001c0c893a28178395daba93e3092b7a` |

The updated `source-provenance.json` has SHA256 `8081a6d78a000655d3a3b8331c3186a37a2c11c9f81e9287603771e43ce02435`.

## Constructor hypotheses and literal witnesses

I mechanically compared each complete new constructor statement with its frozen original. After removing exactly the appended conjunction `Nonempty (ChartReadoutGeometry incl C)`, the statements are byte-identical. The original assumptions, family, positive weight and spectral data, full input/output chords, moving boundary hypotheses, and free-region visit hypothesis are all preserved. The new finite-dimensional and properness instances are derived locally; they are not additional theorem assumptions.

Each proof calls its original `withGeometry` producer exactly once. The compact proof keeps the same literal chart record. The moving proof gives a name and explicit type to the same record previously returned inline. The record fields continue to use the same `S`, section, coefficient record, state and parameter linearizations, physical residual, centre, boundary tangent readbacks, state/native domains, and native zero homeomorphism. The geometry certificate is constructed before this richer existential witness is returned. Neither proof obtains a weak regular-chart witness and then attempts to recover erased data from it.

The compact producer already returns `S.radius ≤ T.radius`, immediately after `S.compactTube = T.tube`. The new `hRadius` binds that fact. The moving producer separately returns both `Raw.radius ≤ T.radius` and, after the equality `S = Raw.postcomposeContinuationGauge ...`, the physical inequality `S.radius ≤ T.radius`. The new moving `hRadius` binds this latter physical inequality. Thus `ball_subset_ball hRadius hv` applies to the displacement in the original physical `S`, with no replacement or reduction of its radius.

Compact fibre injectivity differentiates the actual fibre function with the extra clock coordinate held fixed; uniqueness of the derivative identifies it with `T.smoothReadout` at the same displacement. Moving fibre injectivity composes that derivative with the genuine derivative of `planarGaugeAmbientMotion` at its actual value. The existing opposite-time inverse proves injectivity of the latter derivative. There is no small-gauge or bounded-frame assumption.

## Geometry at the exact represented state

`ChartReadoutGeometry incl C` stores the finite feature/readout and their relation to this literal chart. Its background identity refers to `C.coefficients.background`, and its full-ball readout identity refers to `C.tube`. It does not contain a frame bound, coordinate derivative bound, substitute radius, or regularity conclusion.

`RetainedReadoutAt incl C x` adds smooth-core membership at this exact `x` and an ambient physical first-jet bound. The constructor `atNativeSolution` derives that bound from end jets of a solution `v` with the explicit equality `C.tube.map x = v.map`. The existing end-jet extraction therefore bounds the represented physical map, not merely `C.centre`. Existing all-native-solution end-jet hypotheses can be applied to that same `v`.

The strict margin follows from `core_subset_region` and the exact theorem `region_eq_fullBoundedValue_preimage`: it is `‖C.tube.fullBoundedValue x‖ < C.tube.radius`. Coordinate smoothness comes from the chart's smooth-core realization and the equality of its full bounded value with that realized coordinate. The feature first-jet bound comes from the norm of the existing bounded coefficient background.

The compact injective domain is

`range g.feature ×ˢ closedBall 0 ‖C.tube.fullBoundedValue x‖`.

Its compactness uses the compact source square and the finite-dimensional fibre. The strict margin puts every point of its fibre ball inside the original radius, where the certificate proves injectivity. No inclusion of an unavailable enlarged feature domain is used. `readout_of_state` identifies the actual displaced readout with `incl ∘ stripMap (C.tube.map x)` on the closed strip; `fderivWithin_congr'` then transfers the physical derivative bound, including both boundary traces.

## Actual off-centre frames, inverse, and trace planes

The two frame helper applications match the actual frozen signatures of `vertical_matches_frame` and `inverse_matches_frame` in `NativeSelectedContinuationSectionCoefficients`. These helpers use the readout identity on the full fibre ball. Their source-point hypothesis is membership in the closed strip, so they apply at both traces and at arbitrary admissible displacement.

The vertical identity is the true embedding derivative composed with the inverse physical tube frame. Fibre injectivity then makes the existing Gram left inverse return the physical frame on every included tangent vector. This conclusion uses the actual common tangent image; it does not infer an inverse merely from two unrelated injective ambient maps.

`chartReadoutFrameChange_eq_frames` uses the full bounded values of the original `x` and `y`. Region membership identifies those values with `tube.value` and makes `frame_eq_tubeFrame` applicable. The hypothesis `C.tube.map x = C'.tube.map y` gives equality of the actual physical point where the embedding derivative is evaluated. The resulting finite expression equals the literal composition of the second frame with the inverse first frame. Applying the same identity with the charts exchanged proves the displayed left-inverse theorem; exchanging them again supplies the other composition.

Both trace-plane equivalences use the retained `lower_tangent` and `upper_tangent` facts on the original cores. Rewriting the whole-map equality puts both sides in the same physical boundary-brane tangent plane. The frame/inverse cancellation is therefore sufficient in both directions. The theorem scope correctly keeps the same family, weight, target embedding, and full lower/upper brane data, while allowing different finite feature spaces for the two charts.

## Same-witness regular selection

I read the stronger predicate and its proofs, and `compile_monitor` independently compared the selection module with frozen Data, Selection, and Global. Its separate report has SHA256 `77291a3e14ea92588a0def40b792c56fa376edfdcf6e95f117128367f4846251`.

`NativeRegularAtWithChart` inserts `Property C` under the same existential chart binder and preserves every original regularity conjunct under the same state binder. Forgetting or weakening the property returns the identical `C` and `x`. The local Sard callback explicitly returns `C`, its supplied property, and `q.1`; it preserves the original Fredholm neighbourhood, zero homeomorphism, fixed-parameter derivative, and native smooth-core argument. The dense and residual versions strengthen the original chart-at-every-centre hypothesis in the same place and retain the same full-carrier selection argument.

This is a prospective stronger selection interface. It does not enrich a previously chosen witness of the weaker predicate. Concrete family/paper wrappers and the common-parameter selector must carry the new property before choosing the parameter if the final selected witness is to retain it.

## Source checks and remaining scope

All explicit project imports resolve against frozen `4152` plus the six-file overlay. Private frame helpers are imported with `import all`. The constructor import-header module comments were corrected to ordinary block comments before this review was frozen. A textual scan found no `sorry`, `admit`, or new `axiom` command. I found no remaining concrete mathematical or source-level import blocker. Actual elaboration, generated theorem binders, lint diagnostics, and exhaustive axiom checking still require the later compiler gate.

This package supplies source-level geometry retention, prospective same-witness selection, and exact pointwise frame/trace identities. It does not itself apply the regional analytic theorem to build completed Sobolev transition operators, establish conjugacy of the completed derivatives, prove a neck-uniform bound or small defect, construct the parametrix or sliced inverse, or upgrade an index. No paper change is justified by this source review alone.

No compiler, production-source edit, manifest edit, or workflow mutation was performed for this review.

## Frozen source references

| Reference file | SHA256 |
|---|---|
| `NativeSelectedContinuationRegularityCompact.lean` | `3a948759c6b41eace86d22b74ce3fa8799675bae13eba76dc34ae431adc5ae7f` |
| `NativeSelectedContinuationRegularityMoving.lean` | `2f101b817606c406e01e4a3ea1124243ca355022ecc00193748ca6b4e534d02d` |
| `NativeSelectedContinuationFredholmCompactChart.lean` | `b4d879f73e180cc88f9053001baf37a4c7e28069ea67e758280c81e97a00e885` |
| `NativeSelectedContinuationFredholmMovingChart.lean` | `591c9f6e2103f1dc30d63636fb43089bb4e66aa1847643fb82708211079237fc` |
| `NativeSelectedContinuationSectionCoefficients.lean` | `3721632355ad97d85af365833a7f89c29d5fae15cda96126ebced0402632b9f3` |
| `NativeSelectedContinuationSectionReadout.lean` | `a932d20d9151e43dae7ab31d1693efda00b4a429b0abd75c21278db736f8b0be` |
| `NativeSelectedContinuationRegularityData.lean` | `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507` |
| `JainFirst/Floer/V4/PairExistence/SpatialStripTube.lean` | `4d3d9dc8686dd10add936f375756df464f1676b1bb9415f614706462e57e8828` |
| `JainFirst/Unconditional/ContinuationEndJets/ConsumerFit.lean` | `7da5186ce923767d58e5bafdc211bb2c8e748b4506d3ddbe47a46d53cdc12824` |
