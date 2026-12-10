# Original ordinary endpoint frame comparison

**Status: UNCOMPILED SOURCE CANDIDATE; independent source/API review pending.**
This is a research-only continuation of action **#213,
continuation-maps--breaking-sliced-inverse**. The original production
roots, existing frozen candidates, workflows and contribution manifests
are unchanged. Source inspection is not compiler acceptance.

## Concrete result

The three modules use an already retained
`CompletedPhysicalSection G φ axes u δ` of the original ordinary
stage strip `u`. They do not select a regular continuation replacement
for `u` and do not reconstruct its linearization, Fredholm index,
translation-kernel direction, or phase functional.

| Module | Derived conclusion |
| --- | --- |
| `NativeContinuationPreglueOrdinaryReadoutUniform` | Two concrete finite readout fields; one common value and full first-derivative bound before every preglue section and longitudinal shift |
| `NativeContinuationPreglueOrdinaryReadoutFrame` | Exact opposite actual-frame compositions and mutual inverses at physical coincidence; both trace-plane directions for the literal original stage branes |
| `NativeContinuationPreglueOrdinaryReadoutCollars` | Physical equality supplied by the actual negative/positive preglue certificate; the corresponding original-frame, inverse and trace identities; strict-collar physical source germs, ambient derivatives and off-splice residual zero |

There are 18 public theorems, two public concrete definitions and five
private supporting theorems. No axiom, `sorry` or assumed comparison
record is introduced.

## Uniform estimate from original data

Write `χ_C` for the feature map of the original ordinary component and
`V_C` for the vertical derivative of its canonical physical readout.
Write `χ_W` and `V_W` for the features and vertical derivative of the
actual preglue section. The two fields are

\[
F_{W,a}(z)=\operatorname{Gram}_W(\chi_W(z),0)
            \circ V_C(\chi_C(z+(a,0)),0),
\]
\[
G_{W,a}(z)=\operatorname{Read}_C(\chi_C(z+(a,0)),0)
            \circ V_W(\chi_W(z),0).
\]

The ordinary reader is the original
`mixedStageCompatibleCoreSpatialRead`, including its original Hilbert
Gram construction. It is not silently identified with the generic
preglue Gram reader.

The common compact parameter set is

\[
A.\mathrm{featureSet}\times
\operatorname{range}(\mathrm{mixedStageCompatibleCoreSpatialFeatures}
  (u,C.\mathrm{frame})).
\]

Both vertical derivatives are evaluated at displacement zero.
The preglue's original `readout_injective` and the ordinary canonical
coefficient-domain theorem place this compact set inside the relevant
open reader domains. The auxiliary positive radius obtained from that
domain theorem is used only to certify the centre point. It does not
replace or shrink `C.tube.radius` or `A.radius`.

For the source feature derivative, production already proves

\[
\|D\chi_C\|\le 2\|C.\mathrm{background}\|.
\]

The actual preglue's true background gives
\(\|D\chi_W\|\le A.\mathrm{jetBound}\).
Longitudinal translation preserves the closed-strip set and has
derivative the identity, so the finite feature map has derivative
bounded by
\(\max(A.\mathrm{jetBound},2\|C.\mathrm{background}\|)\), independently
of the translation. Compact continuity bounds the two finite reader
functions and their derivatives; the chain rule then gives one
\(B\ge0\) with
\[
\|F_{W,a}\|,\ \|DF_{W,a}\|,\ \|G_{W,a}\|,\ \|DG_{W,a}\|\le B.
\]
The existential \(B\) precedes **every centre, W and a**.
No preglue physical derivative estimate, PDE, map coincidence,
native endpoint jet, or neck-dependent bound is added.

These are bounds on the finite fields. They do not claim that
translation is an isometry of the original weighted completed source.

## Geometric identification

The original `C.compactTube_eq` identifies its exact canonical
ambient vertical derivative with the inverse of `C.tube.frame 0`.
The original stage reader returns that same literal frame on ambient
physical tangents. The preglue identity is the production
`readout_vertical_centre_frame`.

At a genuine point coincidence, both ambient expressions therefore
factor through the same physical tangent space. The fields become
the actual compositions
\[
F=F_W\circ F_C^{-1},\qquad G=F_C\circ F_W^{-1}.
\]
Their inverse identities follow from these compositions, not just
from injectivity of two unrelated vertical maps.

For traces, `C.centre_boundaryPlanes` identifies the original stage
brane tangents, and the actual preglue's `lower_tangent` and
`upper_tangent` identify its trace planes. The theorem is stated for
the literal constant original stage branes. It does not infer equality
of brane tangent data merely from equality of supports.

## Actual production regions and signs

No physical-map-equality premise remains in the collar application
theorems. The preglue-at-length field supplies it:

| Breaking | Region | Ordinary source |
| --- | --- | --- |
| Negative | \(z_1\le -R/2-1\) | \(z+(R,0)\) |
| Positive | \(R/2+1\le z_1\) | \(z-(R,0)\) |

The strict inequalities and `z∈openStrip` supply full source-germ
equality. Differentiating the ambient source germ gives the original
ordinary derivative at the indicated translated point. The original
`off_splice` field proves residual zero there. No global preglue
equation is assumed.

The continuation component is unshifted. The same `T.frames R hR`,
ordinary `C`, endpoint paths, weight and carrier types occur throughout.

## Exact remaining premises and scope

The bound and pointwise comparison take the original graph and stage
data, a finite-dimensional preglue feature space, the original
`FixedCoefficients`, and the already retained ordinary
`CompletedPhysicalSection`. Pointwise comparison additionally takes
the stated physical-point equality; the actual collar wrappers derive
it from `T.preglue_at`. The trace wrappers use the literal original
stage branes. No extra parameter is chosen.

This directly covers ordinary stage endpoints, in particular the
ordinary constructor of `PaperContinuation`. It does **not** supply
the original endpoint models for every other paper constructor.
Compact physical/final endpoints with other branes and noncompact
moving edge-first endpoints must use their own original readout,
Hamiltonian-image, or cylindrical transport interfaces. They are not
replaced by ordinary stage sections here.

The two centre-to-centre finite fields are bounded everywhere, but
they are asserted inverse and plane-preserving only on actual
physical-coincidence collars. On the splice window the two centre
maps differ, so those stronger conclusions cannot be reused there.

## Remaining splice estimate and production route

Production already provides a promising next concrete step:

* `StageRegularity/Frame/SpatialRecovery`,
  `exists_mixedStageCompatibleCoreSpatialRecovery`, recovers any
  sufficiently nearby sphere-product point into the original canonical
  tube for **any prescribed positive radius**. The intended application
  uses exactly `r₀ = C.tube.radius`.
* `SpatialRecoveryEstimate` bounds the recovered coordinate's first jet
  by the actual ambient difference and its first derivative.
* `StageGluing/RightInverse/Retained/Comparison/Coefficients`,
  `completedSection_coefficients_eq_pair`, identifies the original
  ordinary finite coefficients with the actual pair coefficients on
  the whole original tube, using the original height-Hamiltonian
  equality.

A remaining implementation must derive the required ambient difference
and first-jet smallness from the original matched end jets, recover the
actual preglue at an off-centre ordinary coordinate, and prove the
full first-jet covariance including the nonzero residual correction.
The frozen residual-reader package bounds one actual correction term;
it is not the entire coefficient defect.

After that, the completed cut/patch maps and their weighted defects
must be assembled with the original ordinary operator, its index-one
translation kernel and the actual phase. None of these is asserted
to follow merely from the present frame identities.

## Dependency and validation record

The intended analytic dependency is the corrected
`RegionalReadoutJets.lean` at
[4dd8c3d1a9bb53528d3d1195623e15d55562dca2](https://github.com/gexahedron/unit-vector-flows-lean/blob/4dd8c3d1a9bb53528d3d1195623e15d55562dca2/JainFirst/Analysis/RegionalReadoutJets.lean),
SHA256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
The production file at this research branch's old base is not changed
by this publication. No compiler acceptance is claimed for that intended
dependency or these candidates.

Direct `import all` access is used for the frozen uniform compact-reader
calculus helper and preglue centre-frame helpers, plus the Regional
vertical-derivative smoothness helper and the production closed-strip
translation identity. The manifest records these private dependencies.

Author review checked source formulas, original witnesses, domains,
translation signs, strict versus closed collar boundaries, parameter
order and private visibility. It also corrected the prospective
`fderiv_comp_add_right` application to the actual production API.
No compiler, workflow, production mutation, or independent acceptance
occurred in this package.
