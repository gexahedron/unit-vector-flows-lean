# Reusing the actual continuation endpoint construction

This handoff identifies the next paper-facing consumers. It makes no claim on
their actions. Acceptance of the endpoint contribution is recorded separately
in `verification.json`; a source review alone does not grant that acceptance.

## Objects to retain

Use the literal datum

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
```

with `c : HilbertParameters × HilbertParameters` and `0 ≤ T`. Keep both
comparison families, both selected base parameters, the original packet weight,
the complete original chord maps and the existing lower/upper labels. The
charts in the public applications precede the allowance, neck, both relative
parameters and solution. The later cut index may depend on the solution.

The two same-end relative cap clocks are the original starting clock. Do not
replace the second one by the finishing clock of a one-way comparison. The
physical tail thresholds remain `-T` and `T + 1`, including at `T = 0`.

## Public construction to consume

All application names below are in
`JainFirst.Pairwise.NativeCylindricalSelectedComparison`.

| Need | Existing declaration and source |
| --- | --- |
| Same selected one-way caps and canonical capped windows | `selectedContinuation_actualCappedWindows_of_originalPacketWeight` in `JainFirst/Pairwise/NativeContinuationEndpointRelativeApplication.lean` |
| Same literal relative-family caps and canonical windows | `selectedRelativeContinuation_actualCappedWindows_of_originalPacketWeight` in that file |
| The exact physical finite window | `actualSewnWindow`, `actualSewnWindow_readback` and `contMDiff_actualSewnWindow` in `NativeContinuationEndpointActualSewing.lean` |
| Both attaching paths and complete endpoint paths | `FullProductEndpointCaps.actual_sewn_readbacks` and `SameEndFullProductEndpointCaps.actual_sewn_readbacks` in `NativeContinuationEndpointActualCaps.lean` |
| The actual signed smooth chain at a retained cut | `FullProductEndpointCaps.cappedWindow` and `SameEndFullProductEndpointCaps.cappedWindow` in `NativeContinuationEndpointActualChainApplication.lean` |
| Exact physical strip-plus-collar area | `integral_nativeArea_actualSewnWindow` in `NativeContinuationEndpointActualWindowArea.lean` |
| Selected-family numerical correction and its zero limit | `selectedContinuation_endpointCorrection_of_originalPacketWeight` and `selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight` in `NativeContinuationEndpointActualAreaApplication.lean` |

The returned `SmoothCappedWindow` belongs to
`JainFirst.Pairwise.NativeContinuationEndpointChain`. Its `ambientChain` is
the literal negative-cap chain plus window chain minus positive-cap chain.
Its `polygonClass_eq_ofChains` and `polygonClass_boundary` identify the same
labelled chain and cancel both full attaching seams. The remaining endpoint
boundary is positive cap-centre path minus negative cap-centre path.

The three physical map equalities in the final construction are useful guards
against replacing this witness with an unrelated class or capped exhaustion.

## First consumer: invariant area evaluation of this chain

The endpoint area contribution proves an equality of an actual integration
cochain and physical integrals:

\[
\int C_k-(A_{\mathrm{strip},k}+A_{\mathrm{collar},k})
=A_-(k)-A_+(k).
\]

It also proves that the right-hand side tends to zero. This supplies the
numerical endpoint correction directly; it does not yet identify
`PolygonClass.areaEvaluation` with the ambient-chain integral.

The existing `PolygonClass.areaEvaluation_of_twoSmoothSides` is a useful
reduction target for that additional identification. It takes labels indexed
by `Fin 2` with one common boundary model. The actual native class here uses
`Bool` labels; retain the two distinct labels through `nativeClassUnrelabel`
in `JainFirst/Pairwise/StripNativeLabelledClass.lean`. If the actual lower and
upper branes have different models, use the existing
`JainFirst.Unconditional.Extraction.EnergyArea.areaEvaluationFamily_of_twoSmoothSides`
in `JainFirst/Pairwise/StripFamilyAreaClass.lean` instead. That file's
`JainFirst.Floer.nativeClassAreaFamily` already composes the model-dependent
area evaluation with the native label reindexing.

The proof of
`areaEvaluation_polygonClass_eq_setIntegral` in
`JainFirst/StripRelativeClassSmooth.lean` demonstrates its use: construct the
two intrinsic smooth side chains, identify their images with the literal
labelled sides, and apply the existing integration theorem. For the new
three-piece chain, retain the same signed combination of side chains.

The native application must supply the actual brane manifold structures,
smooth inclusions, vanishing pullback of the symplectic form, and its
closedness. Smoothness of an ambient side curve and membership in a support
alone are not the explicit intrinsic smooth-lift data required by that API.
There is already a lift lemma:
`contMDiff_stripCap_labelCurve` in `JainFirst/StripCapsChart.lean` derives
intrinsic smoothness from the actual label's `IsSmoothEmbedding`, ambient
curve smoothness, and membership. Apply it separately to the six side
restrictions, then use `intervalEdge` and
`smoothChainInclusion_intervalEdge` to obtain the corresponding intrinsic
smooth side chains. The new contribution supplies globally smooth ambient
maps and their complete side restrictions; the remaining task is to attach
the actual native brane structures and embeddings to those same maps and
execute this existing chain normalization.

## Second consumer: original class and independence of cuts

The original action is
`cylindrical-continuation-energy--class-identification`. Its unchanged inputs
are the original fixed-boundary collar, endpoint caps, and
`native-labelled-square`.

The explicit `actualSewnSquareHomotopy` and its readback theorem retain both
horizontal edges pointwise and reparametrize the complete vertical paths by
the same transverse parameter used on the caps and window. They do not prove
that each point of a vertical path remains fixed during the homotopy.

The current `LabelledSquare.polygonClass_eq_of_homotopy` in
`JainFirst/StripRelativeClassSquareCore.lean` requires the entire left and right
edges to be fixed **points**. The sewn cap-centre paths in the general API
need not be constant. Merely applying that constant-end theorem to a
continuous reparametrization would leave a genuine hypothesis unproved.

The required general full-path invariance theorem already exists:
`JainFirst.Floer.signedSquareClass_eq_of_fixed_end_homotopy` in
`JainFirst/Floer/SignedSquareHomotopy.lean`. It permits arbitrary complete
`output` and `input` paths and requires
`H (tau, (0,t)) = output t` and `H (tau, (1,t)) = input t` throughout the
homotopy, with the horizontal sides staying on their labels. Use this
theorem once the concrete comparison homotopy and these full-path readbacks
are proved; no new general homotopy-invariance theorem is needed. It still
does not apply directly to `actualSewnSquareHomotopy`, whose transverse
reparametrization varies the vertical paths. That application needs an
explicit comparison preserving the chosen paths or the corresponding
end-path correction chains.

For independence of cuts, compare canonical chains from the same retained cap
record and fixed charts, and track their full endpoint chains. For the
whole-strip class, identify the resulting witness with the original selected
collared continuation class. Neither comparison is supplied by the existence
of a `PolygonClass` value or by equality of boundary labels alone.

Existing composition APIs also match the three-piece representative:
`signedSquareClass_length_reverse` in
`JainFirst/Floer/SignedSquareReflection.lean` gives the positive-cap sign,
and `signedSquareClass_path_trans` in `SignedSquareHomotopy.lean` identifies
concatenation along matching full paths with addition of signed square
classes. Their application to the exact retained maps and seam equations
reduces the chain to a continuous concatenated square; the subsequent
same-end-path homotopy remains actual geometric construction work.

## Later consumers

After the original class is identified, the next unchanged actions are
`cylindrical-continuation-energy--collared-maslov` and
`cylindrical-continuation-energy--equal-end-area-degree`. Their existing
Maslov-character and compact-stage/vertex degree-area inputs should be applied
to that identical class. The cap construction supplies no new index or Maslov
premise.

The generic exhaustion theorem
`stripMetricEnergy_toReal_eq_areaEvaluation_compactStripClass` in
`JainFirst/StripRelativeClass.lean` illustrates a later area/energy reduction,
but its hypotheses include a pseudoholomorphic strip, finite energy, intrinsic
smooth labelled squares, constant ends and the required homotopies. A moving
continuation strip still needs its own original continuation energy identity
and analytic-correction attachment. The new zero endpoint-correction limit
alone does not discharge those inputs.

Finally, the selected-family/collar provenance remains with its original
upstream action. Once it is established for the same retained producer, the
universal cap and area theorems specialize at that selected parameter; no
reselection of the datum, packet weight or cap charts is needed.
