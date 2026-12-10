# Independent source review: the original ordinary phase patch

**Result: PASS for the bounded mathematical argument and the inspected source/API applications. Compiler acceptance remains pending.**

This review binds the complete 238-line implementation at [75dd6beb347b5a1521b741558696a4b5b7335eef](https://github.com/gexahedron/unit-vector-flows-lean/commit/75dd6beb347b5a1521b741558696a4b5b7335eef), tree `488886dc516990ca752a58bbd83a851ce4b4a95f`, direct parent `f618accb95a2909baa0b17c419577a08befce4af`. The complete comparison contains exactly the implementation, README and provenance as three research additions.

The implementation is `JainFirst.Pairwise.NativeContinuationPreglueOrdinaryPhasePatch`, stored under `docs/research/continuation-readout-retention-6e96/ordinary-phase-patch-candidate/`. Its exact UTF-8 size is 12,771 bytes, SHA256 `3114fc069257bd944f5bbc471ec911be823fc725396e38113d9db5e2f5b831ee`, Git blob `42c47a8f245b624b94102cfb98a91e71f949e5e3`. The README and provenance were independently read and rehashed as `f55dec51a8fca706b069a6c0081348cded423cb07ffa792f1817d622a0d76feb` and `e7f5cb91db42eb0ad50536f09acfa268b6bb702433f721bf504b8b033cf08551`.

## Exact mathematical scope

The source has two explicit public theorems, `exists_negative_originalOrdinary_phasePatch` and `exists_positive_originalOrdinary_phasePatch`, and one private helper, `ordinaryRecoveryCoordinates_zero_of_ambient_zero`. These are source-written counts; no generated declaration inventory was executed.

Both theorems keep the original ordinary strip `u`, completed section `C`, weight `δ`, original reference tube `S`, reference displacement `a₀`, reference phase `D`, recovery map `Q`, breaking-frame family `T`, and its actual member `T.frames R hR`. The reference remains indexed by the same `u` and original `δ`. The global zero certificate for this particular `Q` is an explicit declaration-local input. The theorem does not select a new recovery map or infer that certificate for a previously chosen weaker existential witness.

One radius `B ≥ 0` is obtained from the compact support of `D.test.cutoff`, before every later `R`, proof `hR`, and completed cutoff map `b`. The threshold is exactly `R ≥ max 64 (2 * B + 4)`. The map `b` is allowed precisely when its value is the already constructed scalar ordinary guard times the literal same-Q off-centre field. This defining equality is supplied by the corresponding frozen cutoff-map constructor; no desired frame comparison is assumed in its place.

## Support, physical equality and recovery zero

For the negative end, the proof evaluates at `z = q - (R, 0)`; the original support estimate gives `|z.1 + R| ≤ B`. For the positive end, `z = q - (-R, 0)` and the explicitly normalized identity `z - (R, 0) = q` gives `|z.1 - R| ≤ B`. Both preserve the transverse coordinate. The original test's interior-support field supplies the required open-strip membership, and the explicit component calculation supplies closed-strip membership.

The frozen scalar cutoff theorems at SHA256 `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c` imply the strict ordinary collar and guard value one at these two translated supports. Their `max 64 (2 * B + 4)` hypothesis also implies the weaker plateau threshold. I checked the exact pinned Mathlib API: `max_le_max_left c h` fixes the left argument, so the displayed application has the required orientation.

The actual `T.preglue_at.at_length R hR` beyond equality then makes the literal negative or positive ambient difference zero at `z`. This use is confined to the proved ordinary collar. It does not set the preglue residual to zero on its transition region.

The private helper evaluates the same `Q` on the original translated feature map. Once the actual ambient error is zero, the exposed feature-map definition identifies it with the compact feature function at the original strip/chord parameters. The retained global zero field of `Q` applies directly. Thus the same recovery coordinate `ξ z` equals zero; no inverse theorem, new chart, smaller geometric radius, or new decay input is introduced.

## Frame orientation and production APIs

Unfolding the two directly imported readout definitions shows that the off-centre field differs from the centre field only in the fibre argument `ξ z`. Rewriting the derived equality `ξ z = 0` gives the literal centre readout. The inspected collar theorem then gives exactly

`W.tube.frame 0 z ∘ (C.tube.frame 0 q)⁻¹`.

The negative translation is `+R` in the recovery and `q - (R, 0)` in the patch evaluation. The positive translation is `-R` and `q - (-R, 0)`. The positive subtraction/product-negation normalization is explicit. Both directions therefore have the exact orientation required by the `hPatch` input of `originalReferencePhase_actualPatch_translation_readback` in the frozen ReferencePhaseColumn owner, SHA256 `d765928d6ef83f986da80867905bfbed1318cfa41596e8d9efeafc8d5e2f37ae`.

I read the relevant complete source definitions and theorem telescopes in the pinned ordinary readout collar, centre and off-centre owners, including their implicit `u` versus explicit `T,C` call order:

| Inspected dependency | Exact SHA256 |
| --- | --- |
| OrdinaryReadoutCollars | `2127b09a3d942b03841c0a9592b2086c6baa1014a7eaebda14bd99d1fd753412` |
| OrdinaryReadoutUniform | `eab05a1e282b48d7461d460c0cc2f9a2480f9050112cbe5b0dc953c20ebeb072` |
| OrdinaryOffCentreReadout | `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45` |
| OrdinaryCutoffMaps | `c488e3d6a5f7d4e49fee761dfdfbee2a7ce28a69f11daa7695f2840171ef6b14` |
| Accepted OrdinarySpliceRecovery | `b831b36b0e2e2cf5f5f7a1fd91cf19b297efcd06666b08d3065cf1b1fa98e19a` |

The accepted recovery definition was independently compared with its original fresh source copy and immutable `0e2d5a7acaa1681f7e9e7fce921d92664c780691` Git object. The original cutoff constructors return exactly the value identity assumed for `b`; their signed source plane fields agree with the exposed `shiftedStripPlanes` definitions, with the usual positive subtraction normalization. Their stronger eventual-neck and boundary-trace requirements remain obligations of those constructors. This theorem adds only its fixed support threshold when applying the resulting map.

The public support-radius theorem in production [PhaseColumnResponse](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseColumnResponse.lean) is exactly `∃ B ≥ 0, ∀ q ∈ tsupport K.cutoff, |q.1| ≤ B`; its SHA256 is `c828ce48360bc625f44f25662efda7c7da5a27d1bff7e71028fe64df4545bba6`. It is publicly re-exported by ReferencePhaseColumn. The [exposed feature-map definition](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/MixedStageCompatibleCoreSpatialCoefficientDomain.lean) and [Mathlib max API](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/MinMax.lean) were checked against immutable local Git bytes, with SHA256 `79f6a6593e30e6ba76ef2500e414b6ea4526651224f633c03c33f8fea185b68d` and `3b84e780670e9ddb11d8c29cb626e699f5c537740e64a31da685dc3652bb9803`.

## Remaining integration and validation

This supplies the exact ordinary cutoff frame-value input to the original reference-phase column. The later caller must still retain the original current-to-reference tube comparison, the original functional pullback, and the actual completed translation's weighted value representative. The original smooth/directional scalar factors and the resulting finite-neck phase error remain in that later theorem. No kernel-rank conclusion or inverse is established here.

The author correctly pins [ReferencePhase](https://github.com/gexahedron/unit-vector-flows-lean/blob/ddf9be6c554ab60181fd0a97709930fd7aa34159/JainFirst/Unconditional/ContinuationPhysicalPhase/ReferencePhase.lean) to `ddf9be6c554ab60181fd0a97709930fd7aa34159`, blob `ff6991a991a512a87ba6aa12d525920748017118`, SHA256 `4a1f6ec3191c16a1f3fbb1423aa3f18f0d74de40969dea4bc86dac4a2cd97221`. That production owner is absent at `823065`, as independently checked by Git and the immutable GitHub path. The complete phase package therefore needs its actual reference-phase dependency at integration; this review does not certify an all-823 dependency closure.

Frozen research ancestors still carry their disclosed elaboration obligations, including old unqualified Floer-domain spellings in the collar owner. Their faithful migrations and full compilation remain pending. I found no additional concrete mathematical or inspected API blocker in this owner. No Lean/Lake command, cache mutation, source edit, production promotion, manifest activation, workflow launch, or compiled-binary replay was performed. The full breaking-sliced-inverse action remains Open.
