# Review of the original continuation universal derivative

## Review status

This is a source-level mathematical and contract review of the attachment for
`continuation-analysis--universal-onto`. The original seven-module deduction passed fresh
strict compilation in run 47724082823 at source efa821b2ab5f7b64b61968f8f7fca73724c2719b;
its audit enumerated 135 originating declarations, including 84 private declarations, and
checked all 35 required public heads with only the three standard axioms.

Current main now proves the same-section Fredholm predecessor. The new Readout and Actual
modules attach that result to the original universal derivative without a separately supplied
Fredholm or physical-readout premise. Their source-level review passes. **The complete
nine-root strict build and expanded eight-origin/42-public-head audit remain pending.**
This review alone does not authorize a blueprint status change before those checks finish.

The `paper_frontier` reviewer checked the generic surjectivity assembly, the physical parameter
identification, the supported approximation argument, the existing section exporters, and the
manuscript, and independently reviewed the new Actual module. The `open_action_audit` reviewer
independently checked the geometry, original target-specialization, new Readout module and
expanded audit. Root independently reviewed both new modules and their exact upstream APIs.
Compiler fixes must preserve the contracts reviewed here; fill the acceptance section below
from actual completed receipts before publication.

## Exact statement and predecessor inputs

The intended conclusion is surjectivity of the full derivative of the **retained native
continuation section**, in its original weighted state completion and original Hilbert
parameter space. The principal endpoint is
`NativeSelectedContinuationUniversal.surjective_nativeContinuation_fderiv`; its conclusion is
literally `Function.Surjective (fderiv ℝ Ψ (0, a₀))`.

The original state operator `L` and parameter operator `B` are the two blocks in the exported
identity `HasFDerivAt Ψ (L.coprod B) (0, a₀)`. The hypotheses identifying their physical
readouts are already conclusions of `continuation-analysis--sections`. They are not new
regularity assumptions or assumptions of surjectivity. The separate analytic predecessor
is **`L.IsFredholm` for this same `L`**. The generic theorem retains this explicit hypothesis.
The new actual-chart attachment discharges it from the now formalized original Fredholm
constructor, using its same section and the equality supplied by its state derivative.

The native section is centered at the actual geometric strip `u`. This attachment concerns
those actual solution centers. Recovery of arbitrary weak zeros of a completed nonlinear
section remains the separate recovery/chart obligation; no such recovery is inferred merely
from universal surjectivity here.

## Coverage of the original section constructors

| Actual problem | Existing section source | New universal consumer and retained data |
| --- | --- | --- |
| Fixed compact sphere products, including actual ordinary, physical end, and final-frame brane pairs | `NativeSelectedContinuationSectionCompact.lean` and `NativeSelectedContinuationSectionCompactCases.lean`; in particular `exists_fixedSphereProduct_nativeContinuationSection` and `exists_fixedPairNativeSection_of_actualEmbeddings` | `surjective_fixedSphereProduct_nativeContinuation_derivative` and `surjective_fixedSphereProduct_nativeContinuation_fderiv` use the genuine sphere-product inclusion and its symplectic form. The admissible family's target perturbation region is `univ`, so the original `sourceCore` supplies the free window automatically. |
| Original baseline moving comparison in both directions | `NativeSelectedContinuationSectionBaseline.lean`, `exists_baseline_nativeContinuationSection` | Its existing `baselineAsSelectedFamily` has `family := K.family` definitionally. It merely forgets the baseline's stronger everywhere-split condition. The selected consumer therefore applies without choosing a new family, datum, chord, tube, weight, or operator. |
| Moving comparison over the actual arbitrary selected datum `A`, including a nonsplit central region | `NativeSelectedContinuationSectionSelected.lean`, `exists_selected_nativeContinuationSection`, and the original-packet endpoint in `NativeSelectedContinuationSectionSelectedCap.lean` | `NativeCylindricalSelectedComparison.surjective_selected_nativeContinuation_derivative` and `surjective_selected_nativeContinuation_fderiv` use exactly `K.family`, `K.free_region_visit a₀ u`, and the full planar-and-round ambient inclusion. Both comparison directions are included through the unchanged `forward` parameter. |

The physical readouts `hMap`, `hState`, `hParam`, and `hDeriv` match the exporter conclusions.
In particular, the state readout contains the original `S.continuationPrincipalInFrame`, the
fiber derivative at zero of the original `S.continuationZerothResidualInFrame`, and the weighted
jet slots of the same source completion. The parameter readout uses the original residual
`continuationNativeResidual (K.family.data a') (S.map 0)` in the original frame.

The full input and output chord paths, fixed brane labels or moving tracks, original positive
weight, and physical tangent planes are retained by the section witnesses. None is existentially
reselected by the universal theorem. The target coordinate change is only the existing
Lebesgue isometry from real strip coordinates to complex strip coordinates; both source
factors and the physical operator are kept, and the conclusion is transferred back to the
native target.

## Attachment to the completed original Fredholm constructors

`NativeSelectedContinuationUniversalReadout.lean` recovers the physical state formula from
`ContinuationSectionCoefficients.stateLinearization_ae`. Its principal identity is evaluated
at the same zero displacement. Its zeroth derivative follows from the native coefficient
identity on the original radius ball, which gives equality of the two function germs there.
No coefficient, radius, state operator or tube is replaced.

For the parameter block, the same coefficient record identifies the nonlinear section with
its original `spatialRelativeSection`. The existing physical realization theorem gives that
section's parameter derivative. Composing the supplied full derivative with the inclusion
`a ↦ (0,a)` and using uniqueness identifies this derivative with the **original `B`**.
It is not a newly selected parameter map. The two recovered readouts are exactly the inputs
of the already checked generic universal-surjectivity theorem.

`NativeSelectedContinuationUniversalActual.lean` consumes each Fredholm witness once.
Its compact predicate retains all eleven original fixed-pair witness facts inside the same
existential tuple and appends surjectivity of both `L.coprod B` and `fderiv ℝ Ψ (0,a₀)`.
The generic compact upgrade accepts the exact `FixedPairFredholmWitness` returned by the
ordinary, compact physical/final, and ordinary/incoming constructors. Its native strip may
have the original arbitrary lower/upper paths, so the upgrade requires no artificial change
of strip merely to rewrite brane support expressions. The ordinary specialization applies
`exists_retainedOrdinaryFixedPairFredholm` directly.

The baseline application calls `exists_baseline_nativeContinuation_fredholm` once. The
selected application calls `selected_nativeContinuation_fredholm_of_originalPacketWeight`
once, with the original packet, retained datum, buffered window, parameter and weight.
Each preserves that returned `planes,S,Ψ,L,B,C` tuple, obtains the same-family free visit,
and applies the recovered readouts. Its literal fixed-state Fredholm conclusion becomes
`L.IsFredholm` only through the supplied `HasFDerivAt` identity. Both comparison directions
remain universally quantified, and the baseline family remains definitionally `K.family`.

Thus the new actual endpoints have no additional Fredholm, regularity, interior-test or
target-surjectivity premise. The original common-weight and endpoint inputs are exactly
those of the existing proved constructors. After the nine-root compiler/audit acceptance,
the correct action status is Formalized, with the same statement, three incoming arrows
and selected-witness identifiers. The old conditional recommendation is historical.

## Coefficients and intrinsic frame are proved for the original tube

`NativeSelectedContinuationUniversalGeometry.lean` uses a genuine smooth inclusion of the
target in a finite-dimensional ambient space. The vertical derivative of the included tube is
proved to equal the inclusion derivative composed with the **original** inverse tube frame.
It is injective. Its smooth Gram left inverse therefore reads every included physical tangent
vector as exactly that original frame; it is a proof device, not a replacement frame.

The smooth ambient retraction required to express the geometric coefficients is constructed
from the inclusion. It is not a new hypothesis. The resulting ambient formulas identify both
the principal and zeroth coefficients with their literal original definitions. The latter
formula includes both horizontal derivatives of the original tube, so the motion of the
moving boundary tube is retained. The proof uses the entire original interior displacement
region `openStrip ×ˢ ball 0 S.radius`, without shrinking the radius or selecting a new tube.

Consequently, the original coefficients are smooth on that region, and the original principal
operator squares to minus the identity. Continuity of the inverse frame on continuous
intrinsic tangent fields follows by composing the smooth tangent map of the inclusion with
the same smooth readback. No unjustified continuity of a coordinate-valued varying tangent
space is assumed.

For the linear zeroth coefficient, the assembly evaluates the smooth local
`fiberHadamardFactor Z` at displacement zero. The exact identity
`fiberHadamardFactor Z (z, 0) = fderiv ℝ (fun x ↦ Z (z, x)) 0`
gives precisely the original coefficient. It requires no additional vanishing assumption
and no smooth extension of the coefficients outside the genuine tube.

## Actual interior tests and permitted physical parameter variations

`NativeSelectedContinuationUniversalTests.lean` realizes every classical compact interior
test by an element of the original weighted source completion. Such tests have zero boundary
trace and therefore satisfy the original moving trace planes. Its action under `L` is the
literal weighted Cauchy--Riemann formula, derived from `hState`; no test-lifting premise is
assumed. The original weight is `exp (δ * |s|)`. The argument uses the weighted jet readouts
and does not differentiate the nonsmooth absolute value at `s = 0`.

`NativeSelectedContinuationUniversalParameters.lean` uses the original admissible family's
affine residual identity and its linearity in the Hilbert parameter. The original frame
direction estimate makes each physical parameter evaluation a bounded linear map. Hence
the pointwise parameter derivative at every `a₀` is the same allowed Hamiltonian direction.
The sign is correct for the native convention: the family uses `H - K`, and the residual
variation is `+J X_K`. The actual block `B`, after the fixed coordinate isometry, is identified
with this physical variation by its exported parameter readout.

`NativeSelectedContinuationUniversalDirections.lean` converts the original family's uniform
approximation of permitted directions into convergence in the actual weighted equation
target. The perturbations share the compact source support `closure sourceCore`; continuity
of the original weight bounds it on that support. This proves that each required localized
Hamiltonian direction lies in the closure of the **actual** parameter range. It does not
assume surjectivity of the parameter block or membership of arbitrary target vectors in its
range.

The existing weighted cokernel detection and adjoint unique-continuation theorem then apply
to the original state block and the exact identified parameter block. The same `L.IsFredholm`
provides the functional-analytic range step. The free perturbation window is automatic in
the compact case and is the existing original-family geometric visit theorem in the selected
cylindrical case. Stationary solutions are included: the allowed Hamiltonian bump depends
on the full source point `(s, t)`, so this continuation argument does not require an injective
point of the strip map.

## Manuscript consistency and remaining obligations

The fixed-boundary requirement in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`,
around lines 759–770 at the reviewed revision, fixes the boundary almost complex structures.
The formalized admissible family retains its entire original complex structure; its auxiliary
Hamiltonians are supported strictly inside the source window and away from both time edges.
Thus this attachment preserves the paper's boundary structures, endpoint collars, and branes.

The moving-comparison discussion around lines 1349–1370 retains the selected endpoint
equation, permits Hamiltonians in one interior source window and one enlarged compact target
window, and uses only exterior planar splitting for confinement. The selected target consumer
does exactly that. It requires no central planar splitting and changes neither test curve nor
endpoint. It also introduces no new parameter family that would invalidate the existing
curvature allowance. No manuscript correction is indicated by this attachment.

The same-section Fredholm theorem and nonlinear weak-zero recovery are now separately
formalized upstream; this attachment consumes the former and does not alter either action.
Geometric index attachment, generic regular-member selection, compactification and gluing
retain their separate obligations. Acceptance of this action does not assert an unconditional
formalization of the entire Jain theorem.

## Acceptance evidence to complete before publication

- Strict compilation of the exact final nine-source package: **pending**.
- Import/source hash stability and complete retained build receipts: **pending**.
- Exhaustive eight-origin/42-public-head axiom audit, including actual Fredholm consumers: **pending**.
- Final source review after any compiler-driven edits: **pending**.

The pending entries must be replaced with actual results and evidence references; they must
not be inferred from this source review or from acceptance of earlier, different operators.
