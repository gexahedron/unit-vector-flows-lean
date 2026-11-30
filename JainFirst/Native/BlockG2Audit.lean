module

public import JainFirst.Native.BlockG2Classes
public import JainFirst.Native.BlockG2ClassConcat
public import JainFirst.Native.BlockG2Gauge
public import JainFirst.Native.BlockG2Ghost
public import JainFirst.Native.BlockG2GhostClass
public import JainFirst.Native.BlockG2Preglue
public import JainFirst.Native.BlockG2Defect
public import JainFirst.Native.BlockG2ErrorLp
public import JainFirst.Native.BlockG2Residual
public import JainFirst.Native.BlockG2NativeError
public import JainFirst.Native.BlockG2Evaluation
public import JainFirst.Native.BlockG2EndpointModels
public import JainFirst.Native.BlockG2MarkedDisc
public import JainFirst.Native.BlockG2MarkedRepresentative
public import JainFirst.Native.BlockG2SmoothDiscCharts
public import JainFirst.Native.BlockG2NeckLinearization
public import JainFirst.Native.BlockG2NeckWeights
public import JainFirst.Native.BlockG2NeckCompletion
public import JainFirst.Native.BlockG2NeckContinuity
public import JainFirst.Native.BlockG2SourceWeights
public import JainFirst.Native.BlockG2TargetWeights
import all JainFirst.Native.BlockG2MarkedDisc

/-!
# SLG2: actual block pregluing, norm comparison, disc evaluation, and open collars

This is continued partial progress on U1/U2/U4/U5 for the fixed vertex block.
It does not prove either predecessor gluing adapter without its remaining
premises, V2 `NativeEndGluingAcceptance`, `DiscEndpointAcceptance`,
`VertexBlockStripSliceAcceptance`, finite native strip counts, or `mu1_sq_eq`.
Every proved public signature and its kernel axiom dependencies is printed below.
This work does not edit the fixed interface, predecessor files, or other lanes' files.

## What is discharged

U1: `exists_commonChart_pregluing` constructs an actual simultaneous boundary
chart and eventually smooth pregluing of arbitrary native block strips with
matching corner. It consumes SLF2's Lagrangian presentations and SLC2's actual
closed-strip CR equation and finite metric energy; these results are not reproved.
The integrated manifold end-decay theorem supplies the required C1 tails.
`exists_commonChart_neckError` gives exponential actual coordinate CR error.
`exists_growing_preglueErrorAcceptance` produces genuine Lp representatives with
the fixed growing target weight. `blockResidual_eq_v2` identifies the unperturbed
equation literally with V2's residual. The residual vanishes off the neck, and
`eventually_weightedNeckError_eq_native` identifies its neck expression with the
derivative of the actual target chart, almost everywhere on the whole strip.
`exists_native_preglueErrorAcceptance` states the resulting exponential error
acceptance in precisely V2's `StripLp` target, including its measure and block
coordinate norm. The derivative of the common chart is an invertible frame on
the neck; it is not asserted to be an invertible global frame off that chart.
`exists_commonChart_neckLinearization` additionally controls the full principal
and zeroth-order local jet coefficient error exponentially. This does not yet
identify a derivative of a nonlinear section on the full native Banach domain.

`continuous_neckJetLp` and `continuous_neckJetLp_apply` prove operator-norm and
fixed-vector parameter continuity of the actual norm-change operators themselves,
with explicit Lipschitz constant exp(delta)*delta. The corresponding inverse
operators have Lipschitz constant delta. These are coordinate changes,
not the translated CR right inverses excluded by the source remark.

The literal raw norm comparison is constructive. With rho(s)=sqrt(1+s^2),
the source weight exponent is rho(rho(s)-R). Multiplication of actual sections
by exp(delta*(rho(s)-rho(rho(s)-R))) acts on raw jets by a genuine shear whose
logarithmic derivative has absolute value at most 2 delta. Both completed
operators have exact inverse identities and uniform bounds, respectively
exp(delta)*(1+2 delta) and 1+2 delta. `neckStripCoordinateEquiv` maps the whole
frozen V2 completion onto the closure of the actual rescaled smooth
curved-boundary core, and has a bounded actual inverse. That target is defined
by its geometric core, not as a selected image. `neckStrip_uniformNormComparison`
is exactly V2's two-sided acceptance proposition for those full completions.
`sourceNeckJet_uniformNormComparison` compares the rounded and piecewise source
weights with constant exp(2 delta). The theorem
`not_identity_sourceGrowing_uniformNormComparison` proves the original identity
comparison false already at the thick-component centre. Neither an identity
comparison of the original weights nor an unproved weighted recovery estimate
is substituted for this map. The accompanying target change is also an actual
bounded equivalence of the entire literal V2 target. Its coefficient is
exp(delta*(rho(s)-abs(s))), independent of neck length after physical rescaling;
`movingTarget_rescale` proves that cancellation, and
`neckTarget_uniformNormComparison` gives exact uniform comparison with constant
exp(delta). The full quasilinear coefficient conjugation retains the logarithmic
weight derivative; `norm_neck_fullJetCoefficient_error_le` bounds this actual
zeroth-order change by 2*delta*exp(delta), uniformly in neck length.
Source boundary-plane parameters are prescribed literally. A
trivialization of the varying geometric plane family and realization of these
coordinates as the full native nonlinear gluing chart remain separate.

U2: the full integral labelled class descends to the actual translation quotient;
`stripClass_mk` discharges `hclassOf` in the predecessor adapters with the
canonical choice `stripClass`. Translation is free on every nonstationary
native strip, and its witness is unique. `polygonClass_eq_of_continuous_family`
proves genuine integral class invariance in a compactified continuous family.
`twoLevelConvergence_eventually_class` only exposes the class conservation
already included in the prescribed convergence relation. The universal square
subdivision theorem and `nativeConcatenationClass_eq_add` now prove genuine full
integral class addition for the actual continuous sewn square. The conditional
`polygonClass_eq_add_of_surgery` has precisely the actual compactified homotopy,
its two boundary-label laws and its two fixed-end laws as remaining premises;
constructing that homotopy for analytic smoothing remains separate.

U4: the ghost has an actual boundary node at strip length zero, distinct from
both punctures, and its translation stabilizer is trivial. SLC2's full integral
stationary class theorem gives `constantStripBubbleClass_eq_disc`; no area or
Maslov surrogate replaces that class. Actual marked quotient points have a
representative with mark one, including every evaluation fibre point.

For the equation/evaluation ingredient, actual scalar polynomial kernel fields
give single-boundary evaluation onto the required tangent plane. This yields
`SingleEvaluationAcceptance` for the three triangle model operators, their
holomorphic shear/frame transports, and the six hemisphere models. The
corresponding normalized nonlinear boundary charts are C-infinity, their
actual CR sections vanish at the base disc, their derivatives are the displayed
completed operators, and the derivative of actual trace evaluation is realized.
The scalar hemisphere's two source vectors fixing mark one are exactly
-i(1-w^2) and (1-w)^2 in its standard frame. They are genuine Sobolev kernel
elements vanishing at that mark. The displayed centre-value slice normalizes
them to (1,0) and (0,1), has codimension two, preserves equation/evaluation
under recovery, has index one, and becomes bijective after fixing evaluation.
These disc results use the existing weak graph completion. They do not assert
its identification with V2's closed raw-jet completion or the full native
lifted-brane evaluation. No `DiscEndpointAcceptance` is claimed.

U5: H=0 and the common boundary product J0 are used literally in the equation
realization. No nonzero-Hamiltonian transport or higher-arity result is claimed.
V2's unary `VertexBlockStripSliceAcceptance` is the assembler's relevant target.
The predecessor all-arities mismatch is not used to weaken that milestone.

## Source contracts: source, hypotheses, adaptation, acceptance

The local source PDFs were read through Python/pypdf; the arXiv sources were
also fetched directly from arxiv.org. Hashes, page counts and inspected pages
are in `.lake/scratch_SLG2/source_manifest.json`; extracted passages are
`Oh2.txt`, `Sch.txt`, and `BC07.txt` in the same directory.

U1 source: Oh II, Theorem 15.5.2, PDF page 157, and the inverse construction
on pages 160--162; Schmaeschke arXiv:1606.05327v1, Theorem 7.1, PDF pages
71--72, neck inverse pages 78--81 and quadratic estimate pages 82--84.
These require regular rigid components, matching ends, sufficiently small
weight and actual nonlinear charts. Adaptation here constructs the common
block boundary chart, actual pregluing/error, local coefficient comparison
and full norm change, but not the native global nonlinear section or inverse.
Acceptance remains `EndGluingAcceptance`, strengthened to the native V2
gluing and strip-chart realization propositions.

U2 source: Oh II, Propositions 15.5.9--15.5.10, PDF pages 163--164;
Schmaeschke, Lemma 7.13, PDF pages 87--90, and Lemma 7.14 on page 90.
The source uses PDE-specific long-neck exponential estimates from Lemma 3.8
to upgrade energy-conserving Gromov convergence to small weighted coordinates.
The displayed source norm has weight exp(delta*abs(abs(s)-a)), where a is
the actual half-length (the paper writes a=2R). Its identity comparison with
V2's exp(delta*abs(s)) is not uniform: at s=a their ratio is exp(delta*a),
and at s=0 the reverse ratio is exp(delta*a). The proved smooth coordinate
change repairs this norm-coordinate step, not the missing long-neck PDE
estimate. Remark 7.12 on page 87 explicitly excludes operator-norm continuity
of the translated right inverse; the predecessor pointwise-continuity argument
is retained. Acceptance still requires exhaustive geometric recovery, the
prescribed topology, open neighbourhood and the two-sided neck/convergence law.

U4/U5 source: Oh II, Theorem 16.4.4 and Remark 16.4.5, PDF pages 195--197;
Biran--Cornea arXiv:0708.4221v1, Assumption 4.1.1 and Theorem 4.1.2,
PDF pages 26--27, and the inverse/uniqueness proof on pages 51--58.
The latter assumes actual disc equation surjectivity and transverse evaluation
with its constraints, and imposes a dimension condition for uniqueness.
Its two discs have boundary on one Lagrangian; that is not already the
stationary-strip/two-label gluing theorem required here. The present work
supplies ghost stabilization, full nodal class bookkeeping, actual single
evaluation and smooth model charts. The disc-to-native-raw-completion bridge,
global strip/ghost inverse, quadratic bounds and smoothing recovery remain.
Acceptance remains the literal `ConstantStripBubbleGluingAcceptance` and V2's
`DiscEndpointAcceptance` / `NativeEndGluingAcceptance` for every actual fibre.

No missing paywalled source is being invoked. SOURCES TO DOWNLOAD: none
identified. The absent fixed-J0 coupled-strip regularity/classification and
boundary-preserving completion/recovery arguments are mathematical work,
not theorem numbers inferred from a citation.

## Every remaining premise of the predecessor adapters

The adapters themselves are unchanged. `hclassOf` is discharged by the canonical
quotient class. All remaining non-typeclass hypotheses are listed here. The
ghost adapter requires them for each actual nodal configuration.

* `hH`, `hC`, `hr`, `hsmall`: nonnegative inverse/quadratic/radius constants
  with 4*H*C*r <= 1. A radius can be selected once the actual bounds exist.
* `hDQ`, `hQ`: exact right inverses of the actual native derivatives on the
  full neck tail, uniformly bounded in the declared identical norms. No such
  native family has been constructed; disc model inverses do not replace it.
* `hquad`: one quadratic bound for the same actual nonlinear section f_R
  and its derivative D_R on the entire fixed correction ball. Local neck
  coefficients and smooth disc models do not discharge this global assertion.
* `hdefect`: H*norm(f_R(0)) <= r/2. The actual geometric base residual now
  has exponential target-norm acceptance, but identifying it with f_R(0)
  still needs the global native chart and uniform inverse bound.
* `hf`, `hDc`, `hQc`: continuity in R of that section at every fixed ball
  point, and of the derivative and inverse on each fixed vector. The abstract
  sufficient pointwise continuity theorem is not a geometric realization.
* `hrepr`, `hread`: continuity of actual representation and recovered neck
  coordinate on their prescribed sets in the frozen quotient topology.
* `hinto`: every small slice zero is a native strip in the specified set,
  including boundary regularity, ends, finite energy and representation.
* `hgauge`: reading a represented small zero recovers exactly its own neck.
  Free translation and the marked-disc slice do not separate arbitrary
  different necks in a smoothed strip moduli space.
* `hrecover`: every native strip in the independently defined neighbourhood
  has a small slice-zero representative with the recovered neck. This must
  cover the whole geometric neighbourhood, not a selected gluing image.
* `hclass`: actual represented smoothed strips have exactly the integral sum
  of the components' labelled classes. The actual sewn-square class sum is
  proved; identifying smoothing with that square still requires the precise
  boundary-preserving surgery homotopy of `polygonClass_eq_add_of_surgery`.
* `hopen`, `htrace`: that neighbourhood is open and eventually contains
  every sequence with the prescribed limiting building.
* `hneck`: every sequence in that neighbourhood converges geometrically to
  the building if and only if its recovered neck tends to infinity.

The full raw spaces and norm equivalences above are constructed. The global
native chart, section, derivative, inverse, representation/read maps,
independent neighbourhood and ghost convergence relation are still actual data
to construct, not unspecified theorem fields. Generic frame/evaluation results
retain precisely their displayed linear-equivalence and derivative hypotheses;
the concrete smooth triangle and hemisphere theorems discharge those hypotheses
inside the stated weak model. Smooth-witness hypotheses for raw jets mean
exactly the displayed closed-strip differentiability and ae jet identity.
Geometric tilt conditions t!=0 and t^2<3 hold at t=1; admissible exponent four
and any chosen nonnegative weight discharge the corresponding numeric inputs.

## Mathematical impediment and remaining size

SLF2 proves the upper trine tangent projects onto the full two-dimensional
tangent of every sphere factor. Thus its boundary problem does not split into
three real-line problems merely because J0 is a product. Its explicit rank-three
index-one/index-two examples with a negative partial index demonstrate that
numerical low index alone does not imply surjectivity; those examples are not
asserted to be native strip counterexamples. The actual fixed-J0 strip derivative,
regularity, end inverse and global charts remain absent from that lane's ledger.
U1/U4 cannot honestly construct exact uniform inverses from those inputs yet.

For recovery, even C-infinity local convergence plus vanishing unweighted
energy is insufficient for the required weighted conclusion for arbitrary
sections: exp(-delta*R/2)*phi(s-R,t), with nonzero smooth compactly supported
interior phi, converges locally to zero with unweighted energy tending to zero,
while its growing weighted norm grows as exp(delta*R/2). These are not asserted
to be holomorphic solutions. The example isolates why the missing PDE-specific
long-neck estimate cannot be replaced by a purely topological implication.
SLC2's neck estimate still requires whole-neck proximity and small cut speeds;
its ledger does not yet supply maximal stable extraction or the full topology.

Uncalibrated additional-line estimates, with overlap and after valid component
regularity/completion inputs: native strip atlas/section and uniform splice
inverse/quadratic comparison 2500--6000; weighted recovery, separated neck read,
open geometric neighbourhood and integral surgery 2500--6000; native endpoint
raw-completion/evaluation bridge and ghost smoothing 2500--6000. These overlap
SLF2/SLC2 and must not be summed as independent tasks. The missing fixed-datum
coupled-strip mathematical argument has no responsible line estimate. No frozen
block-interface contradiction is proved by the present work.
Within the recovery work, the explicit surgery homotopy alone is estimated at
300--800 additional lines after the native reconstruction maps are available.
-/

public noncomputable section

set_option format.width 98

-- BlockG2ClassConcat
#check @JainFirst.Native.BlockG2.squareMapClass
#print axioms JainFirst.Native.BlockG2.squareMapClass
#check @JainFirst.Native.BlockG2.squareMapClass_of_labelledSquare
#print axioms JainFirst.Native.BlockG2.squareMapClass_of_labelledSquare
#check @JainFirst.Native.BlockG2.halfMap_lower
#print axioms JainFirst.Native.BlockG2.halfMap_lower
#check @JainFirst.Native.BlockG2.halfMap_upper
#print axioms JainFirst.Native.BlockG2.halfMap_upper
#check @JainFirst.Native.BlockG2.squareMapClass_subdivision
#print axioms JainFirst.Native.BlockG2.squareMapClass_subdivision
#check @JainFirst.Native.BlockG2.squareConcat
#print axioms JainFirst.Native.BlockG2.squareConcat
#check @JainFirst.Native.BlockG2.squareConcat_comp_half_false
#print axioms JainFirst.Native.BlockG2.squareConcat_comp_half_false
#check @JainFirst.Native.BlockG2.squareConcat_comp_half_true
#print axioms JainFirst.Native.BlockG2.squareConcat_comp_half_true
#check @JainFirst.Native.BlockG2.squareConcat_polygonClass
#print axioms JainFirst.Native.BlockG2.squareConcat_polygonClass
#check @JainFirst.Native.BlockG2.nativeConcatenationMap
#print axioms JainFirst.Native.BlockG2.nativeConcatenationMap
#check @JainFirst.Native.BlockG2.nativeConcatenationClass
#print axioms JainFirst.Native.BlockG2.nativeConcatenationClass
#check @JainFirst.Native.BlockG2.nativeConcatenationClass_eq_add
#print axioms JainFirst.Native.BlockG2.nativeConcatenationClass_eq_add
#check @JainFirst.Native.BlockG2.polygonClass_eq_add_of_surgery
#print axioms JainFirst.Native.BlockG2.polygonClass_eq_add_of_surgery

-- BlockG2ClassFilling
#check @JainFirst.Native.BlockG2.ofChains_eq_zero_of_contractible_sides
#print axioms JainFirst.Native.BlockG2.ofChains_eq_zero_of_contractible_sides

-- BlockG2ClassSubdivision
#check @JainFirst.Native.BlockG2.stripSquareLabels
#print axioms JainFirst.Native.BlockG2.stripSquareLabels
#check @JainFirst.Native.BlockG2.halfSquare
#print axioms JainFirst.Native.BlockG2.halfSquare
#check @JainFirst.Native.BlockG2.squareSubdivisionClass
#print axioms JainFirst.Native.BlockG2.squareSubdivisionClass
#check @JainFirst.Native.BlockG2.squareSubdivisionClass_eq_zero
#print axioms JainFirst.Native.BlockG2.squareSubdivisionClass_eq_zero

-- BlockG2Classes
#check @JainFirst.Native.BlockG2.polygonClass_eq_of_translation
#print axioms JainFirst.Native.BlockG2.polygonClass_eq_of_translation
#check @JainFirst.Native.BlockG2.stripClass
#print axioms JainFirst.Native.BlockG2.stripClass
#check @JainFirst.Native.BlockG2.stripClass_mk
#print axioms JainFirst.Native.BlockG2.stripClass_mk
#check @JainFirst.Native.BlockG2.polygonClass_eq_of_continuous_family
#print axioms JainFirst.Native.BlockG2.polygonClass_eq_of_continuous_family
#check @JainFirst.Native.BlockG2.twoLevelConvergence_eventually_class
#print axioms JainFirst.Native.BlockG2.twoLevelConvergence_eventually_class

-- BlockG2Defect
#check @JainFirst.Native.BlockG2.exists_commonChart_neckError
#print axioms JainFirst.Native.BlockG2.exists_commonChart_neckError

-- BlockG2EndpointModels
#check @JainFirst.Native.BlockG2.singleEvaluation_acceptance_of_frame
#print axioms JainFirst.Native.BlockG2.singleEvaluation_acceptance_of_frame
#check @JainFirst.Native.BlockG2.chartBoundaryEvaluation
#print axioms JainFirst.Native.BlockG2.chartBoundaryEvaluation
#check @JainFirst.Native.BlockG2.hasFDerivAt_chartBoundaryEvaluation
#print axioms JainFirst.Native.BlockG2.hasFDerivAt_chartBoundaryEvaluation
#check @JainFirst.Native.BlockG2.rotatedTriangle_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.rotatedTriangle_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.exists_triangleChart_evaluation_acceptance
#print axioms JainFirst.Native.BlockG2.exists_triangleChart_evaluation_acceptance
#check @JainFirst.Native.BlockG2.exists_hemisphere_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.exists_hemisphere_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.exists_hemisphereChart_evaluation_acceptance
#print axioms JainFirst.Native.BlockG2.exists_hemisphereChart_evaluation_acceptance

-- BlockG2ErrorLp
#check @JainFirst.Native.BlockG2.weightedNeckError
#print axioms JainFirst.Native.BlockG2.weightedNeckError
#check @JainFirst.Native.BlockG2.exists_growing_preglueErrorAcceptance
#print axioms JainFirst.Native.BlockG2.exists_growing_preglueErrorAcceptance

-- BlockG2Evaluation
#check @JainFirst.Native.BlockG2.boundaryEvaluation
#print axioms JainFirst.Native.BlockG2.boundaryEvaluation
#check @JainFirst.Native.BlockG2.boundaryEvaluation_apply
#print axioms JainFirst.Native.BlockG2.boundaryEvaluation_apply
#check @JainFirst.Native.BlockG2.split_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.split_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.hemisphere_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.hemisphere_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.triangle_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.triangle_singleEvaluation_acceptance

-- BlockG2Gauge
#check @JainFirst.Native.BlockG2.translation_eq_zero
#print axioms JainFirst.Native.BlockG2.translation_eq_zero
#check @JainFirst.Native.BlockG2.translation_parameter_unique
#print axioms JainFirst.Native.BlockG2.translation_parameter_unique
#check @JainFirst.Native.BlockG2.exists_unique_translation
#print axioms JainFirst.Native.BlockG2.exists_unique_translation

-- BlockG2Ghost
#check @JainFirst.Native.BlockG2.exists_unique_node_translation
#print axioms JainFirst.Native.BlockG2.exists_unique_node_translation
#check @JainFirst.Native.BlockG2.bubbleBoundary
#print axioms JainFirst.Native.BlockG2.bubbleBoundary
#check @JainFirst.Native.BlockG2.ghostNode
#print axioms JainFirst.Native.BlockG2.ghostNode
#check @JainFirst.Native.BlockG2.ghostNode_evaluation
#print axioms JainFirst.Native.BlockG2.ghostNode_evaluation
#check @JainFirst.Native.BlockG2.ghostNode_ne_output
#print axioms JainFirst.Native.BlockG2.ghostNode_ne_output
#check @JainFirst.Native.BlockG2.ghostNode_ne_input
#print axioms JainFirst.Native.BlockG2.ghostNode_ne_input
#check @JainFirst.Native.BlockG2.ghost_stabilization
#print axioms JainFirst.Native.BlockG2.ghost_stabilization

-- BlockG2GhostClass
#check @JainFirst.Native.BlockG2.constantStrip_polygonClass_eq_zero
#print axioms JainFirst.Native.BlockG2.constantStrip_polygonClass_eq_zero
#check @JainFirst.Native.BlockG2.stationaryBubbleMain_class_eq_zero
#print axioms JainFirst.Native.BlockG2.stationaryBubbleMain_class_eq_zero
#check @JainFirst.Native.BlockG2.bubbleDiscClass
#print axioms JainFirst.Native.BlockG2.bubbleDiscClass
#check @JainFirst.Native.BlockG2.constantStripBubbleClass_eq_disc
#print axioms JainFirst.Native.BlockG2.constantStripBubbleClass_eq_disc

-- BlockG2MarkedDisc
#check @JainFirst.Native.BlockG2.markedOrbitPolynomial
#print axioms JainFirst.Native.BlockG2.markedOrbitPolynomial
#check @JainFirst.Native.BlockG2.markedOrbit
#print axioms JainFirst.Native.BlockG2.markedOrbit
#check @JainFirst.Native.BlockG2.representative_markedOrbit
#print axioms JainFirst.Native.BlockG2.representative_markedOrbit
#check @JainFirst.Native.BlockG2.rotatingDbarL_markedOrbit
#print axioms JainFirst.Native.BlockG2.rotatingDbarL_markedOrbit
#check @JainFirst.Native.BlockG2.boundaryEvaluation_markedOrbit
#print axioms JainFirst.Native.BlockG2.boundaryEvaluation_markedOrbit
#check @JainFirst.Native.BlockG2.markedCentreEvaluation
#print axioms JainFirst.Native.BlockG2.markedCentreEvaluation
#check @JainFirst.Native.BlockG2.markedModelSlice
#print axioms JainFirst.Native.BlockG2.markedModelSlice
#check @JainFirst.Native.BlockG2.markedSliceSpace
#print axioms JainFirst.Native.BlockG2.markedSliceSpace
#check @JainFirst.Native.BlockG2.markedModelSlice_orbit_zero
#print axioms JainFirst.Native.BlockG2.markedModelSlice_orbit_zero
#check @JainFirst.Native.BlockG2.markedModelSlice_orbit_one
#print axioms JainFirst.Native.BlockG2.markedModelSlice_orbit_one
#check @JainFirst.Native.BlockG2.markedModelSlice_surjective
#print axioms JainFirst.Native.BlockG2.markedModelSlice_surjective
#check @JainFirst.Native.BlockG2.markedModelSlice_codimension
#print axioms JainFirst.Native.BlockG2.markedModelSlice_codimension
#check @JainFirst.Native.BlockG2.markedModelSlice_recovery
#print axioms JainFirst.Native.BlockG2.markedModelSlice_recovery
#check @JainFirst.Native.BlockG2.markedSliceNormedAddCommGroup
#print axioms JainFirst.Native.BlockG2.markedSliceNormedAddCommGroup
#check @JainFirst.Native.BlockG2.markedSliceNormedSpace
#print axioms JainFirst.Native.BlockG2.markedSliceNormedSpace
#check @JainFirst.Native.BlockG2.markedEquation
#print axioms JainFirst.Native.BlockG2.markedEquation
#check @JainFirst.Native.BlockG2.markedEvaluation
#print axioms JainFirst.Native.BlockG2.markedEvaluation
#check @JainFirst.Native.BlockG2.markedSingleEvaluationAcceptance
#print axioms JainFirst.Native.BlockG2.markedSingleEvaluationAcceptance
#check @JainFirst.Native.BlockG2.markedModelSlice_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.markedModelSlice_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.markedIndexOne
#print axioms JainFirst.Native.BlockG2.markedIndexOne
#check @JainFirst.Native.BlockG2.markedModelSlice_index
#print axioms JainFirst.Native.BlockG2.markedModelSlice_index
#check @JainFirst.Native.BlockG2.markedFixedEvaluationBijective
#print axioms JainFirst.Native.BlockG2.markedFixedEvaluationBijective
#check @JainFirst.Native.BlockG2.markedModel_fixedEvaluation_bijective
#print axioms JainFirst.Native.BlockG2.markedModel_fixedEvaluation_bijective

-- BlockG2MarkedRepresentative
#check @JainFirst.Native.BlockG2.exists_mark_one_representative
#print axioms JainFirst.Native.BlockG2.exists_mark_one_representative
#check @JainFirst.Native.BlockG2.exists_mark_one_fibre_representative
#print axioms JainFirst.Native.BlockG2.exists_mark_one_fibre_representative

-- BlockG2NativeError
#check @JainFirst.Native.BlockG2.stripMeasure_eq_v2
#print axioms JainFirst.Native.BlockG2.stripMeasure_eq_v2
#check @JainFirst.Native.BlockG2.blockErrorCoordinates
#print axioms JainFirst.Native.BlockG2.blockErrorCoordinates
#check @JainFirst.Native.BlockG2.exists_native_preglueErrorAcceptance
#print axioms JainFirst.Native.BlockG2.exists_native_preglueErrorAcceptance

-- BlockG2NeckCompletion
#check @JainFirst.Native.BlockG2.movingStripCore
#print axioms JainFirst.Native.BlockG2.movingStripCore
#check @JainFirst.Native.BlockG2.movingStripW1p
#print axioms JainFirst.Native.BlockG2.movingStripW1p
#check @JainFirst.Native.BlockG2.neckStripCoordinateEquiv
#print axioms JainFirst.Native.BlockG2.neckStripCoordinateEquiv
#check @JainFirst.Native.BlockG2.neckStripCoordinateEquiv_apply
#print axioms JainFirst.Native.BlockG2.neckStripCoordinateEquiv_apply
#check @JainFirst.Native.BlockG2.neckStripCoordinateEquiv_symm_apply
#print axioms JainFirst.Native.BlockG2.neckStripCoordinateEquiv_symm_apply
#check @JainFirst.Native.BlockG2.neckStrip_uniformNormComparison
#print axioms JainFirst.Native.BlockG2.neckStrip_uniformNormComparison

-- BlockG2NeckContinuity
#check @JainFirst.Native.BlockG2.abs_neckLogDerivative_sub_le
#print axioms JainFirst.Native.BlockG2.abs_neckLogDerivative_sub_le
#check @JainFirst.Native.BlockG2.norm_neckJetCoefficient_sub_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetCoefficient_sub_le
#check @JainFirst.Native.BlockG2.norm_neckJetInverseCoefficient_sub_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetInverseCoefficient_sub_le
#check @JainFirst.Native.BlockG2.norm_neckJetLp_sub_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetLp_sub_le
#check @JainFirst.Native.BlockG2.norm_neckJetLpInverse_sub_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetLpInverse_sub_le
#check @JainFirst.Native.BlockG2.continuous_neckJetLp
#print axioms JainFirst.Native.BlockG2.continuous_neckJetLp
#check @JainFirst.Native.BlockG2.continuous_neckJetLp_apply
#print axioms JainFirst.Native.BlockG2.continuous_neckJetLp_apply
#check @JainFirst.Native.BlockG2.continuous_neckJetLpInverse
#print axioms JainFirst.Native.BlockG2.continuous_neckJetLpInverse
#check @JainFirst.Native.BlockG2.continuous_neckJetLpInverse_apply
#print axioms JainFirst.Native.BlockG2.continuous_neckJetLpInverse_apply

-- BlockG2NeckLinearization
#check @JainFirst.Native.BlockG2.exists_commonChart_neckLinearization
#print axioms JainFirst.Native.BlockG2.exists_commonChart_neckLinearization

-- BlockG2NeckWeights
#check @JainFirst.Native.BlockG2.neckRadius
#print axioms JainFirst.Native.BlockG2.neckRadius
#check @JainFirst.Native.BlockG2.movingNeckExponent
#print axioms JainFirst.Native.BlockG2.movingNeckExponent
#check @JainFirst.Native.BlockG2.neckRescaling
#print axioms JainFirst.Native.BlockG2.neckRescaling
#check @JainFirst.Native.BlockG2.neckLogDerivative
#print axioms JainFirst.Native.BlockG2.neckLogDerivative
#check @JainFirst.Native.BlockG2.contDiff_neckRescaling
#print axioms JainFirst.Native.BlockG2.contDiff_neckRescaling
#check @JainFirst.Native.BlockG2.hasDerivAt_neckRescaling
#print axioms JainFirst.Native.BlockG2.hasDerivAt_neckRescaling
#check @JainFirst.Native.BlockG2.abs_neckLogDerivative_le
#print axioms JainFirst.Native.BlockG2.abs_neckLogDerivative_le
#check @JainFirst.Native.BlockG2.BlockJet
#print axioms JainFirst.Native.BlockG2.BlockJet
#check @JainFirst.Native.BlockG2.neckJetCoefficient
#print axioms JainFirst.Native.BlockG2.neckJetCoefficient
#check @JainFirst.Native.BlockG2.neckJetInverseCoefficient
#print axioms JainFirst.Native.BlockG2.neckJetInverseCoefficient
#check @JainFirst.Native.BlockG2.norm_neckJetCoefficient_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetCoefficient_le
#check @JainFirst.Native.BlockG2.norm_neckJetInverseCoefficient_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetInverseCoefficient_le
#check @JainFirst.Native.BlockG2.neckJetInverseCoefficient_apply
#print axioms JainFirst.Native.BlockG2.neckJetInverseCoefficient_apply
#check @JainFirst.Native.BlockG2.neckJetCoefficient_inverse_apply
#print axioms JainFirst.Native.BlockG2.neckJetCoefficient_inverse_apply
#check @JainFirst.Native.BlockG2.movingNeckJet
#print axioms JainFirst.Native.BlockG2.movingNeckJet
#check @JainFirst.Native.BlockG2.movingNeckJet_rescale
#print axioms JainFirst.Native.BlockG2.movingNeckJet_rescale
#check @JainFirst.Native.BlockG2.neckJetLp
#print axioms JainFirst.Native.BlockG2.neckJetLp
#check @JainFirst.Native.BlockG2.neckJetLpInverse
#print axioms JainFirst.Native.BlockG2.neckJetLpInverse
#check @JainFirst.Native.BlockG2.neckJetLp_ae
#print axioms JainFirst.Native.BlockG2.neckJetLp_ae
#check @JainFirst.Native.BlockG2.neckJetLpInverse_ae
#print axioms JainFirst.Native.BlockG2.neckJetLpInverse_ae
#check @JainFirst.Native.BlockG2.norm_neckJetLp_apply_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetLp_apply_le
#check @JainFirst.Native.BlockG2.norm_neckJetLpInverse_apply_le
#print axioms JainFirst.Native.BlockG2.norm_neckJetLpInverse_apply_le
#check @JainFirst.Native.BlockG2.neckJetLpInverse_apply
#print axioms JainFirst.Native.BlockG2.neckJetLpInverse_apply
#check @JainFirst.Native.BlockG2.neckJetLp_apply_inverse
#print axioms JainFirst.Native.BlockG2.neckJetLp_apply_inverse
#check @JainFirst.Native.BlockG2.neckJet_uniformNormComparison
#print axioms JainFirst.Native.BlockG2.neckJet_uniformNormComparison

-- BlockG2Preglue
#check @JainFirst.Native.BlockG2.exists_commonChart_pregluing
#print axioms JainFirst.Native.BlockG2.exists_commonChart_pregluing

-- BlockG2Residual
#check @JainFirst.Native.BlockG2.blockResidual
#print axioms JainFirst.Native.BlockG2.blockResidual
#check @JainFirst.Native.BlockG2.blockResidual_eq_v2
#print axioms JainFirst.Native.BlockG2.blockResidual_eq_v2
#check @JainFirst.Native.BlockG2.chartPreglue_residual_zero_off_neck
#print axioms JainFirst.Native.BlockG2.chartPreglue_residual_zero_off_neck
#check @JainFirst.Native.BlockG2.chart_blockResidual
#print axioms JainFirst.Native.BlockG2.chart_blockResidual
#check @JainFirst.Native.BlockG2.eventually_weightedNeckError_eq_native
#print axioms JainFirst.Native.BlockG2.eventually_weightedNeckError_eq_native

-- BlockG2SmoothDiscCharts
#check @JainFirst.Native.BlockG2.exists_smooth_triangleDisc_boundaryChart
#print axioms JainFirst.Native.BlockG2.exists_smooth_triangleDisc_boundaryChart
#check @JainFirst.Native.BlockG2.exists_smooth_triangleChart_evaluation_acceptance
#print axioms JainFirst.Native.BlockG2.exists_smooth_triangleChart_evaluation_acceptance
#check @JainFirst.Native.BlockG2.hemisphereModelPhase
#print axioms JainFirst.Native.BlockG2.hemisphereModelPhase
#check @JainFirst.Native.BlockG2.hemisphereModelCoordinates
#print axioms JainFirst.Native.BlockG2.hemisphereModelCoordinates
#check @JainFirst.Native.BlockG2.hemisphereModelBoundary
#print axioms JainFirst.Native.BlockG2.hemisphereModelBoundary
#check @JainFirst.Native.BlockG2.hemisphereModelCoordinates_realizes
#print axioms JainFirst.Native.BlockG2.hemisphereModelCoordinates_realizes
#check @JainFirst.Native.BlockG2.exists_smooth_hemisphereModel_boundaryChart
#print axioms JainFirst.Native.BlockG2.exists_smooth_hemisphereModel_boundaryChart
#check @JainFirst.Native.BlockG2.hemisphereModel_singleEvaluation_acceptance
#print axioms JainFirst.Native.BlockG2.hemisphereModel_singleEvaluation_acceptance
#check @JainFirst.Native.BlockG2.exists_smooth_hemisphereModel_evaluation_acceptance
#print axioms JainFirst.Native.BlockG2.exists_smooth_hemisphereModel_evaluation_acceptance

-- BlockG2SourceWeights
#check @JainFirst.Native.BlockG2.sourceNeckExponent
#print axioms JainFirst.Native.BlockG2.sourceNeckExponent
#check @JainFirst.Native.BlockG2.movingNeckExponent_sub_source_le
#print axioms JainFirst.Native.BlockG2.movingNeckExponent_sub_source_le
#check @JainFirst.Native.BlockG2.movingNeckWeight_le
#print axioms JainFirst.Native.BlockG2.movingNeckWeight_le
#check @JainFirst.Native.BlockG2.sourceNeckWeight_le
#print axioms JainFirst.Native.BlockG2.sourceNeckWeight_le
#check @JainFirst.Native.BlockG2.sourceNeckJet_uniformNormComparison
#print axioms JainFirst.Native.BlockG2.sourceNeckJet_uniformNormComparison
#check @JainFirst.Native.BlockG2.not_identity_sourceGrowing_uniformNormComparison
#print axioms JainFirst.Native.BlockG2.not_identity_sourceGrowing_uniformNormComparison

-- BlockG2TargetWeights
#check @JainFirst.Native.BlockG2.neckTargetCoefficient
#print axioms JainFirst.Native.BlockG2.neckTargetCoefficient
#check @JainFirst.Native.BlockG2.neckTargetInverseCoefficient
#print axioms JainFirst.Native.BlockG2.neckTargetInverseCoefficient
#check @JainFirst.Native.BlockG2.movingTarget_rescale
#print axioms JainFirst.Native.BlockG2.movingTarget_rescale
#check @JainFirst.Native.BlockG2.neck_fullJetCoefficient_conjugation
#print axioms JainFirst.Native.BlockG2.neck_fullJetCoefficient_conjugation
#check @JainFirst.Native.BlockG2.norm_neck_fullJetCoefficient_error_le
#print axioms JainFirst.Native.BlockG2.norm_neck_fullJetCoefficient_error_le
#check @JainFirst.Native.BlockG2.neckTargetLp
#print axioms JainFirst.Native.BlockG2.neckTargetLp
#check @JainFirst.Native.BlockG2.neckTargetLpInverse
#print axioms JainFirst.Native.BlockG2.neckTargetLpInverse
#check @JainFirst.Native.BlockG2.neckTargetLp_ae
#print axioms JainFirst.Native.BlockG2.neckTargetLp_ae
#check @JainFirst.Native.BlockG2.neckTargetLpInverse_ae
#print axioms JainFirst.Native.BlockG2.neckTargetLpInverse_ae
#check @JainFirst.Native.BlockG2.neckTargetLp_norm_bounds
#print axioms JainFirst.Native.BlockG2.neckTargetLp_norm_bounds
#check @JainFirst.Native.BlockG2.neckTargetLp_inverse
#print axioms JainFirst.Native.BlockG2.neckTargetLp_inverse
#check @JainFirst.Native.BlockG2.neckTargetCoordinateEquiv
#print axioms JainFirst.Native.BlockG2.neckTargetCoordinateEquiv
#check @JainFirst.Native.BlockG2.neckTarget_uniformNormComparison
#print axioms JainFirst.Native.BlockG2.neckTarget_uniformNormComparison

-- BlockG2Translation
#check @JainFirst.Native.BlockG2.lengthShift
#print axioms JainFirst.Native.BlockG2.lengthShift
#check @JainFirst.Native.BlockG2.continuous_lengthShift
#print axioms JainFirst.Native.BlockG2.continuous_lengthShift
#check @JainFirst.Native.BlockG2.lengthShift_start
#print axioms JainFirst.Native.BlockG2.lengthShift_start
#check @JainFirst.Native.BlockG2.lengthShift_finish
#print axioms JainFirst.Native.BlockG2.lengthShift_finish
#check @JainFirst.Native.BlockG2.lengthShift_stripParameter
#print axioms JainFirst.Native.BlockG2.lengthShift_stripParameter

-- Definitions of the literal interface proposition and index.
#print JainFirst.Native.BlockG2.markedSingleEvaluationAcceptance
#print JainFirst.Native.BlockG2.markedIndexOne
#print JainFirst.Native.BlockG2.markedFixedEvaluationBijective
