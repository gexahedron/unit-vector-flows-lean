# Independent source review: finite-H state index and nonnegative necks

Reviewer: `/root/paper_gap_review`, author of the disjoint RetainedK sources, not of the reviewed finite-H or nonnegative-neck files.

Base commit: `5e0de7207c015eea565b95e152b1b49ecfbeb31d`. Reviewed working-tree sources are pinned by SHA256 below. This is a source and original-contract review, **not compiler acceptance or an artifact review**. Any later source edit requires a refreshed review of the affected bytes.

## Finding

No mathematical blocker found in the eight reviewed sources. The finite-H theorem derives the normalized analytic index packet from the same physical tube, frame, original signed spectral/end-jet data, and actual section readout. It does not assume the target Fredholm property, index comparison, principal equality, coefficient convergence, frozen cancellation, trace projections, or the complete analytic-input record.

The six nonnegative-neck extensions legitimately replace `0 < T` by `0 ≤ T` while retaining the original clock, frozen features, coefficient pair, source weight, full transverse width, maps, complete endpoint chords and certified frames. The reviewed `FiniteHStateIndex.lean` and `FiniteHPacket.lean` now explicitly use the nonnegative versions and require only `0 ≤ T`; their analytic conclusions include the original zero-neck member.

## Checks of the nonnegative-neck extension

Compared each extension with its original source. Apart from names, namespace, imports, prose and the replacement of calls by the corresponding extensions, the proof text is preserved. The original `finiteH_frozenPhysicalFeature` and `finiteH_frozenZeroCoefficientPair` definitions are imported, not redefined.

- `NonnegativeFeatureTail`: all uses of the neck restriction are in the tail-clock argument. The bounded longitudinal clock requires `0 ≤ T+1`, which follows from `0 ≤ T`. The original `clock_negative_tail` and `clock_positive_tail` declarations require only `0 ≤ T`. Their eventual rays at `±(T+2)` remain valid at `T=0`.
- The inverse-centre argument uses `finiteHAbsoluteTubeGauge_recovers_center`, `finiteNeckInverseGraph_recover`, and `finiteNeckClockExtended_on_strip`, whose neck parameter is unrestricted. It keeps the absolute taper `(1-t) compactClock`, including the reverse orientation; it does not replace it by a relative zero-neck displacement.
- `finiteH_sameCertifiedFrame_signedMatrixProfile` also accepts an unrestricted real neck. Its positivity assumptions concern the unchanged exponential decay rate, not `T`.
- `NonnegativeRawTrace`, `NonnegativeProjectors`, `NonnegativeCoefficients` and `NonnegativeRates` propagate the same derived feature estimates. They do not divide by `T` or infer a positive neck. The combined decay rate is a minimum of the original positive rates and remains strictly above the original Sobolev weight.
- `NonnegativeEndPackage`: `translatedData_exact_tails` and both clock-tail lemmas require only nonnegativity. The actual original endpoint spectral witnesses and full end jets are retained at the zero-neck datum. The lower and upper trace labels and opposite selected comparison families remain those of the original producer.
- The `B₀/B₁/H₀/H₁/N₀/N₁` variable block in `NonnegativeCoefficients` is present in the reviewed bytes. No type binder was lost while reusing the original frozen coefficient definition.

## Checks of FiniteHStateIndex

The hypotheses identify the same original translated datum, compact inverse centre, certified frame, full tube readout, actual trace planes and unchanged source weight. Complete endpoint paths are identified with the supplied signed chords. Their stationarity follows from the actual spectral realizations; neither endpoint is replaced.

The proof derives compact principal compatibility, the actual principal readout, the full trace-projector estimates, native coefficient decay, frozen zero-Hamiltonian cancellation, normalized endpoint tests and the derivative identity. It then constructs all fields of `FiniteHNormalizedAnalyticInput` and invokes the proved generic index theorem. This discharges that record instead of moving it into the final hypotheses.

The conclusion uses the literal `fderiv ℝ Ψ 0` of the constructed `S.spatialSection`. Its physical residual identity includes the original exponential weight, actual frame, generally nonzero centre residual and original translated datum. The zero-weight normalized operator is an internal comparison, not a change to the original weighted state operator.

## Actual original packet application

`FiniteHPacket.lean` derives both signed end spectra and the full end jets at the unchanged packet weight from `finiteTranslatedSelectedH_endPackage_of_originalPacketWeight_nonnegative`. It retains the two original opposite comparison families, their fixed selected parameters, the actual nonnegative neck, both independent relative directions and the complete native input/output chord paths. The endpoint gauge-image equalities come from the original end-brane package. No endpoint spectrum, decay rate or end-jet certificate is added to the public packet theorem's hypotheses.

The derivative remains `fderiv ℝ Ψ 0` of the same physically realized section, with the original residual on its smooth core. The finite-H packet theorem introduces no Fredholm/index premise.

## Remaining original-action scope

These sources do not by themselves close `cylindrical-comparison--actual-index-attachment`.

1. The final producer must instantiate the remaining tube, readout, background, rotation, Lagrangian and trace certificates for the exact original retained K/H chart family. The existence of a suitable unrelated physical chart would not suffice.
2. If the original retained section was constructed independently, its derivative must be identified with the literal section derivative in this theorem, using the same datum, physical tube and source/target conventions. The current theorem does not posit such an identification.
3. The finite-H relative analytic loop must be related to the actual collared/capped geometric Maslov difference, with the same full endpoints and independently supplied necks/relative parameters.
4. The v2 paper requires the relative formula `ind D_u − ind D_v = μ([ũ]−[ṽ])`. It does not assign an uncalibrated absolute Maslov number to one open strip class. This distinction must remain explicit in the action review.
5. Fresh strict owned-root compilation, exhaustive actual-origin axiom/public-type audit and independent complete executable-evidence review remain required. This document supplies none of those results.

No manuscript correction is indicated by these source-level arguments.

## Reviewed source hashes

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHStateIndex.lean` | `f1a3590b42a6dc6843211ebbae61da2ee254b9c69ed1f6d5b55951450718224c` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPacket.lean` | `65092ecb3a66af0606a429f81142ac031e181b3251f6aa9a0453dd841fc52600` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeFeatureTail.lean` | `cdee91b4531d49e56526508852e06c92e64e79f73eaca326b5e3fd18fc466fc8` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeRawTrace.lean` | `3cc8513f7fe1f13a762c458c03e77e0c3f56579f7b315044a446bcc7848ed590` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeProjectors.lean` | `d44334859e6b1a3dcd71e8804f8e8e8dc79eb13219d54d2b2913ca327c9b60ad` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeCoefficients.lean` | `2a93a8c0a0aa12ce5ac450d24d95d3ce73cda66882789d2c1b06e98ed3426978` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeRates.lean` | `688449c1931301cf0e9c4a19efcd7d5cba550ad4bff021ecfab8015479a3438b` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/NonnegativeEndPackage.lean` | `f7ba291cd1becb2b684abcccb7021bf8172b134fea05e67592b109bdde879944` |
