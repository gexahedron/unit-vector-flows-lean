# Preglue/component readout bounds: uncompiled research checkpoint

**Status: UNCOMPILED. Independent source/API/mathematical review passed on the frozen source hashes; compiler and audit acceptance remain pending.** These two Lean candidates are research source under the documentation tree, outside the production module tree and contribution manifests. They do not close action [#213](https://github.com/gexahedron/unit-vector-flows-lean/issues/213), and no build or axiom-audit acceptance is attached to them.

The files were reconstructed from retained tool output and the last successful source-edit transcript after the workspace went offline. Two explicit elaboration-normalization edits were then incorporated into the uniform-bound proof: typed projection maps with their range statements, and named derivative equalities before rewriting let-bound product functions. The unavailable workspace files could not be reread to certify byte equality with this reconstruction. The Git blobs and SHA256 values in [source-provenance.json](source-provenance.json) identify the published reconstruction itself.

## Files and exact scope

| Candidate | Intended result |
| --- | --- |
| [NativeContinuationPreglueReadoutUniformJets.lean](JainFirst/Pairwise/NativeContinuationPreglueReadoutUniformJets.lean) | From literal fixed preglue coefficients and geometry at one original component state, derive a single value and first-derivative bound for both finite readout expressions, before every admissible framed section and source shift. |
| [NativeContinuationPreglueReadoutRegionalFrame.lean](JainFirst/Pairwise/NativeContinuationPreglueReadoutRegionalFrame.lean) | Identify those same expressions with opposite actual frame compositions at each physical-coincidence point; derive their pointwise inverse identities and both trace-plane directions for the unshifted continuation component with the same branes. |

This is a quantitative step for the continuation component of a breaking. The autonomous endpoint component has its own ordinary stage chart, operator, index-one statement and kernel data. The current continuation-chart theorem does not supply or replace that endpoint model.

The research branch starts at `feb57f942cde3a9e2825a4074706e3d4eaa96a40`, tree `dc04137e1f0f3fda540610da17a050d756f048f2`. The intended analytic dependency is the separately published corrected [RegionalReadoutJets.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/4dd8c3d1a9bb53528d3d1195623e15d55562dca2/JainFirst/Analysis/RegionalReadoutJets.lean), SHA256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`. That dependency is still awaiting its fresh hosted rerun. The research base retains its prior analytic file; this checkpoint does not modify production to overlay the correction. Both versions' identities are recorded separately.

## 1. The quantitative statement and its quantifiers

Fix the original component chart `C`, its original completed state `x`, the original weight `δ`, one ambient embedding `incl`, and a retained certificate for the literal readout of `C`. Also fix one production `A : FixedCoefficients incl F`.

For any production framed preglue section `W`, let

\[
\chi_W(z)=\operatorname{stripMap}(W.\mathrm{features})(z),\qquad
\chi_C(z)=\operatorname{stripMap}(g.\mathrm{feature})(z),\qquad
\xi(z)=C.\mathrm{tube.fullBoundedValue}(x)(z).
\]

Write \(z_\sigma=z+(\sigma,0)\), where \(\sigma\) is any real source shift. Define the actual finite vertical derivatives

\[
V_0(f)=D_v A.\mathrm{readout}(f,0),\qquad
V_1(c,v)=D_v g.\mathrm{readout}(c,v).
\]

Let \(L(V)\) be the existing smooth Gram left inverse on the open domain of injective vertical maps. The two displayed fields are

\[
A^+_{W,\sigma}(z)
 =L(V_0(\chi_W(z)))\circ V_1(\chi_C(z_\sigma),\xi(z_\sigma)),
\]

\[
A^-_{W,\sigma}(z)
 =L(V_1(\chi_C(z_\sigma),\xi(z_\sigma)))\circ V_0(\chi_W(z)).
\]

The main theorem has the order

\[
\exists B\ge0,\quad
\forall\,\mathrm{centre},\quad
\forall W:\mathrm{FramedSectionAt}(\ldots,A,\mathrm{centre}),\quad
\forall\sigma\in\mathbb R.
\]

It concludes smoothness on the whole closed strip and, at every closed-strip point,

\[
\|A^+_{W,\sigma}\|,\ 
\|D_{\overline S} A^+_{W,\sigma}\|,\ 
\|A^-_{W,\sigma}\|,\ 
\|D_{\overline S} A^-_{W,\sigma}\|
\le B.
\]

Consequently, substituting the literal `frames R hR` of a fixed breaking frame family produces one bound before `R` and before the proof `hR`. The theorem requires neither continuity of the per-neck choice nor a preglue equation.

The constant may depend on the fixed component, its original state and original strict norm margin, and the fixed coefficient datum `A`. It is not a bound for arbitrary component states or charts that themselves vary with `R`.

## 2. How the estimate is derived

The component certificate gives the exact compact domain

\[
L_C
 = \operatorname{range}(g.\mathrm{feature})
   \times \overline B\bigl(0,\|\xi\|_\infty\bigr).
\]

The original region condition implies \(\|\xi\|_\infty<C.\mathrm{tube.radius}\). The retained whole-radius injectivity therefore applies on all of \(L_C\). This uses the original chart radius and the original state; no smaller chart or replacement witness is selected. The precise existing bridge is `SpatialStripTube.region_eq_fullBoundedValue_preimage`, together with the geometry candidate's `RetainedReadoutAt.strictMargin` and `exists_compact_domain`.

The component feature derivative is bounded by the same chart's retained bounded coefficient background. Its physical readout derivative is bounded at the same represented native solution. `RegionalReadoutJets.exists_readout_coordinate_deriv_bound` then derives a bound \(C_\xi\) for \(D_{\overline S}\xi\) by differentiating the literal readout and applying its Gram left inverse. A component-coordinate derivative bound is not a premise.

The preglue is evaluated at its centre coordinate \(0\). Its finite argument therefore lies in the fixed compact set `A.featureSet`, and `FramedSectionAt.features_deriv_le` supplies

\[
\|D_{\overline S}\chi_W(z)\|\le A.\mathrm{jetBound}
\]

for every `W`. This production lemma derives the inequality from `background_mem`, `backgroundSet_eq` and the true-jet identity `background_eq`.

On the compact product `A.featureSet × L_C`, both finite Gram expressions are smooth on an open neighborhood: the first vertical map is injective by `A.readout_injective`, and the second by the same retained component geometry. Compactness bounds both the expressions and their finite derivatives.

The joint source argument

\[
q_{W,\sigma}(z)
 =(\chi_W(z),\chi_C(z_\sigma),\xi(z_\sigma))
\]

has derivative bounded by

\[
D=\max\{A.\mathrm{jetBound},C_\chi,C_\xi\}.
\]

Longitudinal translation preserves the closed strip and has derivative the identity. The proof uses the existing exact within-derivative translation identity, so the bound has no \(\sigma\) dependence. The chain rule and operator-norm product inequality finish the estimate. The private compact-calculus helper is proved in the candidate rather than assumed as a target comparison package.

The final `exists_uniform_preglue_component_bounds_atNativeSolution` wrapper starts from the exact same `g : ChartReadoutGeometry incl C`, `x ∈ C.tube.core`, the actual parameter `a`, the native component `v : ContinuationStrip (family.data a) ...`, the exact equality `C.tube.map x = v.map`, and `ContinuationStripFullEndJets v δ`. It derives the physical-jet certificate using `g.atNativeSolution`. No native-solution or physical first-jet hypothesis is imposed on the preglue.

## 3. What the literal constructors retain

The relevant production fields are in [ContinuationBreakingFrames/Interfaces.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean).

| Retained data | Use in this candidate |
| --- | --- |
| `FixedCoefficients.readout`, `readout_smooth`, `featureSet_compact`, `readout_injective` | A fixed smooth Gram expression on a compact preglue feature set, evaluated at the actual centre coordinate \(0\). |
| `jetBound`, `backgroundSet_eq`, `FramedSectionAt.background_mem`, `background_eq` | A first-derivative bound for the literal features, fixed before every neck and framed section. |
| `FramedSectionAt.features_smooth`, `features_mem` | Smoothness and range of every actual preglue feature map. |
| `radius_pos`, `tube_radius`, `readout_tube` | The actual fibre derivative at \(0\) reads the actual tube frame through the ambient embedding, using an open ball of the original radius. |
| `readout_injective_ball` | Already retains injectivity on the whole original preglue radius. The present centre-only estimate needs its centre consequence; it does not ask for a new global regional displacement bound. |
| `lower_tangent`, `upper_tangent`, `centre_map` | Identification of the original trace planes with the same physical brane tangents at the preglue centre. |

The literal [compact constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/ContinuationBreakingFrames/UniformSections.lean), `exists_uniformFramedSections`, fixes the clock, compact feature set and jet bound before its centres. It uses the final radius from `exists_uniformCoefficientDomain`. Its `readout_injective_ball` field is proved by placing the zero feature-jet derivative in the same compact background domain and applying `hDom`.

The literal [moving constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/ContinuationBreakingFrames/MovingSections.lean), `exists_uniformMovingSections`, retains `continuationPhysicalReadout`, including the moving physical gauge. Its compact feature set includes the bounded source and tapered gauge clocks. Its final radius and whole-ball injectivity are again obtained from the physical coefficient domain. The candidate uses that retained physical readout, not an earlier pullback readout or an earlier radius.

Both production records already contain the uniform preglue data needed here. The missing component retention is the separate exact `ChartReadoutGeometry incl C` certificate on the literal selected chart. The earlier compact/moving research constructors retain this data when they build that same chart. A weaker existing `Classical.choose` witness does not retrospectively acquire this certificate merely because another richer chart exists.

## 4. Actual frame identification is regional

The analytic bound deliberately does not assume that the two physical maps agree. At unrelated physical points the two Gram compositions need not be inverses, even though both vertical derivatives are injective.

The geometric file adds only the pointwise equality

\[
\operatorname{stripMap}(C.\mathrm{tube.map}\ x)(z_\sigma)
 =\operatorname{stripMap}(\mathrm{centre})(z).
\]

Using the original whole-ball readout identities, it proves

\[
A^+_{W,\sigma}(z)
 =W.\mathrm{tube.frame}(0,z)
   \circ C.\mathrm{tube.frame}(x,z_\sigma)^{-1},
\]

and the reverse equality for \(A^-\). Both compositions use the actual same tangent image under the derivative of `incl` at the common physical point. Their two inverse identities follow by cancelling these actual continuous-linear equivalences.

The production [readout_vertical_centre_frame](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean) supplies the preglue half. The existing research `vertical_eq_tubeFrame` and `leftInverse_eq_tubeFrame` supply the component half at the original full bounded value.

The four trace corollaries specialize to shift \(0\) and identical original lower/upper branes. They permit different global endpoint paths for the preglue and component. At each coincident lower or upper point they identify both trace-plane preservation directions through the retained physical brane tangent. An arbitrary nonzero shift would additionally require the actual appropriate identification of the branes at the two source positions; physical point equality alone does not supply it.

These are pointwise frame and trace results. They are not a completed derivative-conjugacy theorem.

## 5. Connection to the actual breaking collars and existing cutoffs

The production [breaking preglue contracts](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean) give:

| Breaking | Region agreeing with the fixed continuation component | Far region |
| --- | --- | --- |
| Negative | \(s\ge -R/2+1\), with no shift of the continuation component | \(s\le -R/2-1\), agreeing with the ordinary component at \((s+R,t)\) |
| Positive | \(s\le R/2-1\), with no shift of the continuation component | \(s\ge R/2+1\), agreeing with the ordinary component at \((s-R,t)\) |

Thus the continuation-side frame and trace results use shift \(0\) and the genuine `central` identity. The far-side ordinary model must be handled through its existing stage readout/transport data. No ordinary component is converted into a newly regularized continuation family.

The existing [StripFibreCutoffUniform.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Native/StripAnalysis/StripFibreCutoffUniform.lean) already turns a smooth local comparison field, trace maps, uniform value and derivative bounds, and a supported cutoff into an actual `StripFibreMap`. With the present bound \(B\), cutoff size at most \(1\), and derivative bound \(k\), its estimates give value bound \(B\), derivative bound \(B+kB\), and the existing full raw-jet estimate gives \(2B+kB\). Its source-map norm theorem applies to the original weight `δ`. The current candidate does not duplicate that implementation or assume its resulting operator bound.

The existing [three-piece fibre-map assembly](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Native/StripAnalysis/StripThreePieceFibreMaps.lean) can consume the separately derived fields once the actual continuation splice patches and all relevant models are identified. Its ordinary-stage patch geometry should not be silently substituted for splice centres at \(\pm R/2\).

The source translation theorem in [StripSourceTranslation.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Native/StripAnalysis/StripSourceTranslation.lean) constructs an exact completed source isometry at weight \(0\). Here it is used only for the elementary closed-strip translation identity inside a finite field. No weighted completed source isometry or change of the original `δ` is asserted.

## 6. Remaining assumptions and original-contract limits

The new source is conditional on the same finite-dimensional fibre and ambient spaces, the same manifold and embedding data, and the literal retained component readout certificate. The concrete native wrapper additionally uses the original native component's full end jets and equality with the same represented `C,x`. These are visible premises.

No bound for a frame, inverse frame, comparison field, component coordinate derivative or per-neck operator is a premise. The only component physical-jet input is the one derived in the concrete wrapper from the original native end jets. The production preglue already has the fixed feature data needed for its half.

Several parts of the paper-facing action remain:

1. Retain the rich component geometry through the actual local regularity selector, preserving the literal selected `C,x`, and connect the constructive retention candidates to that selector. A replacement rich witness is insufficient.
2. Use the genuine continuation collar equalities and the actual ordinary endpoint stage model to assemble localized completed source and target maps on the original carriers.
3. Prove the full first-jet covariance or quantitative symbol defect on the relevant open patches. Pointwise frame coincidence alone does not prove it. On the splice window the preglue residual may be nonzero, so the residual-dependent correction must be retained and estimated.
4. Supply the original component inverse, ordinary endpoint index-one/kernel/phase data and the final sliced-inverse construction with its required neck-uniform defect estimate.

The existing [retained stage right-inverse interfaces](https://github.com/gexahedron/unit-vector-flows-lean/blob/feb57f942cde3a9e2825a4074706e3d4eaa96a40/JainFirst/Unconditional/StageGluing/RightInverse/Retained/Interfaces.lean) explicitly preserve a residual correction in the middle window. Their distinction between the true exterior solution regions and the residual-bearing window is also necessary here.

No mathematical contradiction with the paper was identified by this source audit. The issue addressed here is retaining and using exact constructor geometry and deriving its missing quantitative estimate. This does not establish that the full paper proof is unconditional, and it does not justify modifying the paper or marking the original action complete.

## 7. Review and validation boundaries

This author review checked the mathematical quantifiers, the original witness/radius/weight data, the distinction between analytic bounds and actual inverses, and the cited production APIs. The reconstructed sources contain no textual `sorry`, `admit` or new `axiom` declaration. That static observation is not an axiom audit.

The candidate imports private derivative/translation helpers through explicit `import all`, matching the repository's current module conventions. Actual elaboration still needs to check all inferred source types, definitional equalities, class instances and tactic rewrites. Both main proofs have typed projection intermediates where the separate analytic compiler run exposed a related inference ambiguity.

No Lean compiler was run for these candidates. No source closure was rebuilt for this package, no contribution root was added, no CI workflow was dispatched, and no production selector or blueprint was modified. The published Git identities define the exact source to be independently reviewed and eventually checked in an isolated approved build.

## Independent source review

The independent review of the exact two reconstructed Lean sources is saved in [independent-source-review.md](independent-source-review.md). It verifies the uniform quantifier order, literal compact domains, original radius/weight/state, regional frame identities, and trace scope. This review supplies no compiler or full-action acceptance.
