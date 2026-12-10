# Next native operator step for the retained continuation inverse

Source investigation by `peer_coordination`, independently checked and
finalized by `native_review` on 10 December 2026. Scope is the
remaining native part of `continuation-maps--breaking-sliced-inverse`, claim
[#213](https://github.com/gexahedron/unit-vector-flows-lean/issues/213). This
report does not promote the action or assert that operator conjugacy has been
proved. `PlateauData.lean` is now included in the local six-module,
33-public-head manifest and audit source. Its independent source review is
in [review-plateau-data.md](review-plateau-data.md); a completed fresh kernel
check and audit execution remain separate acceptance requirements.

## Result of the investigation

The original records retain enough geometric information to pursue the
component-plateau comparison without choosing a different preglue or growing
frame. They do **not** contain the completed operator intertwining as a field,
and the existing theorem `SpatialStripTube.spatialSection_fderiv_intertwines_fibreMap`
does not manufacture it: its hypothesis is the full raw first-jet symbol
identity. The next genuine step is a native coefficient covariance theorem
for the supplied continuation tubes and the actual fixed component transports.

There is a useful native deduction already implemented in the new source:
the retained all-neck preglue certificate itself forces exact endpoint
Hamiltonian and complex-structure data on a whole half-collar. A new exact
collar premise is unnecessary. That deduction holds for every target point,
not only along the solution image, so it is strong enough for subsequent
fibre differentiation.

At the zero state used by this action, the first-jet symbol has three terms.
The general fourth term involving a derivative of the principal coefficient
times the state transverse derivative vanishes because the zero state has
zero transverse derivative. This simplification is a consequence of the
actual base state; it must not be used for an arbitrary corrected state.
It also does not remove `dJ·(u_t−X)` from the derivative of the native
zeroth residual: that is a different term, retained by the exact framed
calculus theorem below.

## Exact source pins

The original investigation used
`60a2d5de57e6b5275a4334156f2cbcee14b90028`. The independent reread used
`663d9fe4fb59b9fece9033ef264710a639aed758`; the unchanged merged source
files below retain these SHA256 values. The new `PlateauData.lean` has
SHA256 `bc60a7824a8a13d16acca6243d7a333a585ae985a1e2f1c00c059ba73890e9b9`.

| Source relative to `JainFirst/` | SHA256 |
| --- | --- |
| `Unconditional/ContinuationBreakingPreglue/Main.lean` | `a46506114bff6039acdacbc66171f666ef42318f1476d8f2ff4fd77467a327a2` |
| `Unconditional/ContinuationBreakingFrames/Interfaces.lean` | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` |
| `Unconditional/ContinuationBreakingFrames/Assembly.lean` | `fa5dbcd6e1a93374f5f7664812c373a58fa21cab3411d5c410490e56580496e5` |
| `Unconditional/ContinuationBreakingFrames/MovingAssembly.lean` | `68a8885d2726744befe7db0db59f7c10a370baebad0a80fe772429f53034dc59` |
| `Unconditional/ContinuationBreakingFrames/Paper.lean` | `3e6b137d1954fb301e3a1480b8c6a5383a56b214023326625dae8136c8314dbd` |
| `Floer/V4/PairExistence/SpatialStripFrameConjugacy.lean` | `646a812aa5f0bd15561991b306e7925ab109513a784d285ea2ac042c2983187d` |
| `Pairwise/NativeSelectedContinuationFredholmCovariantDerivative.lean` | `a9c8842a5d16e3b24244e883dc0b40bec14293cf5ad41759078d312a8ae88ec9` |
| `Floer/V4/PairExistence/SpatialStripShiftFrameCovariance.lean` | `5c6ef13e9a610bb844d724b2b424d4d35f838b0781d5d02e8e5fe8a7c95631a0` |
| `Floer/V4/PairExistence/SpatialSpliceLinearSymbol.lean` | `1f8f66f5136a4b830266d21d30cb9afdc73f682e255f93a9f960f6bcbee1f602` |

The peer sources below were read at immutable commits; they are not imports
of `PlateauData.lean` or of the five phase modules:

- [PR134 retained choice](https://github.com/gexahedron/unit-vector-flows-lean/blob/ce64be11f681e2d7f4a14d503af8c8fc723df174/JainFirst/Unconditional/ContinuationEquationContinuity/Retained.lean),
  plus `FramesNaturality.lean` and `CompactSelection.lean`, at
  `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
- [PR193 original frame data](https://github.com/gexahedron/unit-vector-flows-lean/blob/fad1dfdc9ab55bcd47ef39905b62b969df99fc2f/JainFirst/Unconditional/ContinuationCoherentCorrections/OriginalFrameData.lean)
  at `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.

The independent reread retrieved those exact peer sources, rather than
inferring their content from PR descriptions. Git blob IDs are
`74fdbf123e5975453b7855bc33289a45bd100019` for PR134's `Retained.lean`,
`738ccb034fe87a7af68c9deef8cf71173b96e513` for `FramesNaturality.lean`,
`d1f3c10fd99e4bdc8ff0365d707fadcc565174a3` for `CompactSelection.lean`,
and `d254c0e43875c279123736d4284a40ad6c323bf9` for PR193's
`OriginalFrameData.lean`.

## What the actual retained records supply

`FramedSectionAt` retains the literal source planes and tube, its original
centre map, smooth fixed readout on the whole fibre ball, actual feature jet,
native principal and zeroth coefficients on the whole ball, actual physical
residual, and both actual brane tangent readbacks. `section_eq` keeps the
original restored offset; `FramedSectionAt.hasFDerivAt_sectionMap_zero` proves
that differentiating the restored section gives its own spatial linearization.
The offset is not silently discarded at the level of the nonlinear equation.

`NegativeCompactFrames` and `PositiveCompactFrames` additionally retain the
fixed certified transports `spliced.Tu` and `spliced.Tw`, their certified
tails, the spliced rotation fields, and their constant-in-the-strip O3
alignments. `features_eq` and `readout_centre` identify the actual vertical
frame at zero with the ambient frame of that field. In the compact case the
flow rotation must remain in this identity. The corresponding moving records
retain the fixed sphere transports directly, the planar gauge readout,
`baseReadout_centre`, and `features_eq` for `movingAmbientFrame`.

The exact plateau signs and regions are:

| Breaking | Endpoint plateau | Component coordinate | Central plateau | Continuation coordinate |
| --- | --- | --- | --- | --- |
| Negative | `s ≤ −R/2−1` | `(s+R,t)` | `−R/2+1 ≤ s` | `(s,t)` |
| Positive | `R/2+1 ≤ s` | `(s−R,t)` | `s ≤ R/2−1` | `(s,t)` |

These are both native-map equalities and actual frame-field identities,
except that the latter include the retained constant fibre alignment. They
are not equalities to an independently selected regularity chart's frame.

## New exact collar deduction

`PlateauData.lean` has sole import
`ContinuationBreakingPreglue.Main`. Its four public heads are:

- `negative_retained_collar_data`
- `positive_retained_collar_data`
- `negative_retained_preglue_plateau`
- `positive_retained_preglue_plateau`

For negative `h : NegativeBreakingPreglueAt C w u start`, the first theorem
proves `K.ExactOnStripData P (Iic (−start/2+1))`, together with the original
two physical tracks there. Given a source `s` in that half-line, choose
`R = max start (−2*s)`. Then `start ≤ R`,
`−2*s ≤ R ≤ −2*s+2`, and hence
`−R/2−1 ≤ s ≤ −R/2+1`. The retained `h.at_length R` supplies both exact-data
fields at this `s` and every transverse time and target point. The positive
proof uses `R = max start (2*s)` and yields exact data on
`Ici (start/2−1)`. The closed endpoints are included.

For the framed family `T`, apply these heads to its literal `T.preglue_at`.
Every exterior at any `R ≥ T.start` lies inside the proved half-collar. The
two final heads also return the original endpoint map with its correct shift
and the unchanged central map. Rewriting the existing
`(T.frames R hR).centre_map` gives the same conclusion for the actual
retained tube centre. No new frame adapter import is needed for this step.
The sufficient threshold is exactly the stored `start`; all eventual uses
may simply restrict `eventually_ge_atTop start`.

## The equations still to prove

Write `T_R` for the supplied growing tube, `S_i` for the chosen fixed
component tube, and `a_i` for its shift (`+R`, `−R`, or zero as above).
Orient the fibre comparison `e_R` from growing coordinates to component
coordinates. The desired physical vertical-frame identity on an open
plateau neighbourhood is

`vertical(T_R)(z,0) = vertical(S_i)(z+(a_i,0),0) ∘ e_R`.

The frame must be extracted from the same O3 field and the supplied fixed
component transport. It is not legitimate to assert this for an unrelated
`RetainedNativeChart` selected by regularity. At the two boundary lines one
also needs the actual trace identity

`P_R side s = (P_i side (s+a_i)).comap e_R.toLinearMap`.

The retained tangent readbacks, centre identification, and frame equality
give a route to this trace law; a plane-preserving `StripFibreMap` still has
to be constructed and proved smooth and bounded in all three jet slots.
For the differential calculation, use a strictly interior plateau point
and an actual neighbourhood, or prove the required almost-everywhere
statement after excluding the seam lines. A closed half-line equality at
its endpoint does not by itself give the open tube germ required by the
calculus lemmas. The boundary trace law is a separate statement and must
be retained for both physical sides.

Let `G_R(z)` be the actual native principal coefficient at zero and
`C_R(z) = d_x F_R(z,0)` the derivative of the **native displaced zeroth
residual**. The necessary zero-state equations are

`G_R(z) = e_R⁻¹ ∘ G_i(z+(a_i,0)) ∘ e_R`,

`C_R(z) = e_R⁻¹ ∘ C_i(z+(a_i,0)) ∘ e_R`.

They imply the complete raw centre-symbol identity

`M_R(z) ∘ stripFibreJetField(const e_R⁻¹)(z)
  = e_R⁻¹ ∘ M_i(z+(a_i,0))`.

The constant fibre map has zero strip derivative. For a varying map `A(z)`,
`stripFibreJetField` also contains `(∂s A)j₀` and `(∂t A)j₀`; those terms
must be retained. At an arbitrary state the symbol has the fourth term
`dG(bg,x)(0,j₀)·tx` as defined in `Analysis/SpatialCoefficientFirstJet.lean`.
The centre-only proof does not give that arbitrary-state theorem for free.
Precisely, the completed intertwining theorem asks for equality for every
raw jet `j = (j₀,j_s,j_t)` almost everywhere of the full expression

`j_s + G(bg,x)j_t + dG(bg,x)(0,j₀)tx + d_xF(bg,x)j₀`.

Identifying the centre map or the principal coefficient alone cannot
discharge this hypothesis.

There are two honest approaches to the zero-order equation:

1. Prove an exact tube germ
   `T_R.tube =ᶠ[𝓝(z,0)] (p ↦ S_i.tube(p.1+(a_i,0), e_R p.2))`,
   retain equality of the actual continuation datum on that plateau, then
   differentiate the resulting displaced native coefficient covariance.
   Main's `tube_frame_horizontalShift_symm` is already generic in the target
   and is reusable. `pairCoefficients_horizontalShift` and
   `spatialCentreJet_conjugates_on_exterior` show the proof pattern, but their
   published statements concern autonomous `pair*` coefficients; they do
   not directly prove the continuation comparison.
2. At the true component plateau, prove covariance from the centre frame
   and its strip derivatives, using the zero residual. The already merged
   `JainFirst.Pairwise.NativeSelectedContinuationFredholm.fderiv_spatialContinuationResidual_in_frame`
   contains precisely the needed differential calculation in an ambient
   chart. It keeps both frame derivatives and the full physical term
   `dJ·(u_t−X)−J dX`. The derivative of the inverse frame disappears only
   because the actual residual is zero. A native manifold/readout adapter
   to this calculation is still required. This route can accommodate
   different nonlinear readouts sharing the same true centre frames.

The new collar theorem supplies all-target endpoint datum equality for
either approach. Central comparison uses the same `K` at the same `s`, so
there is no longitudinal shift of the continuation datum.

## What PR134 and PR193 retain

PR134's `continuousRetainedPaperFrames` is a projection from a strengthened
subtype of the unchanged original `RetainedPaperFrames`. Its theorem
`continuousRetainedPaperFrames_continuous` certifies that very projected
value. For each matched pair it preserves whole-fibre readout naturality
*before* the base-neck and source-gauge quantifiers.

For compact data, `CompactReadoutNatural A` gives a single base readout
independent of the bounded longitudinal clock. `FullFibreReadoutNatural`
says that equal transverse time, centre position and physical displacement
give equal readout values. Its `change_frame` theorem turns an exact
ambient frame composition into an equality on every fibre value. For
moving data the same naturality is retained for the original base readout;
the physical planar gauge still has to be read through the given
`continuationPhysicalReadout` and exact endpoint collar.

Thus the selected continuous family does retain enough comparison data
to pursue a same-readout tube-germ proof with component tubes carrying
that readout. Constructing or identifying those component tubes, and
transferring their regularity, are still obligations. Bare main `NegativeCompactFrames` does
not assert whole-fibre naturality: it stores its zero fibre derivative.
Neither interface equates its readout to an independently selected native
regularity chart's readout. Such an equality must not be invented.

PR193's `OriginalFrameData.ofFrames` copies `BreakingFrameFamily` literally
(`ofFrames_frames` is `rfl`). It erases the stronger compact/moving type and
therefore does not itself carry the O3 transports or the naturality
certificate. Carry their proofs through the paper-specific branch before
packaging a heterogeneous finite collection. Replacing the certified
continuous family by a convenient independent selector would violate the
original action contract.

## Reusable cut-and-patch infrastructure and its limits

`SpatialStripFrameConjugacy.spatialSection_fderiv_intertwines_fibreMap`
finishes a completed intertwining once the actual raw symbol identity and
actual `StripFibreMap` have been proved. `FibrePartition` and
`StripFibreSpliceOperator` then turn genuine plane-preserving maps into
completed cut/patch maps, exact partitions, and norm bounds from their raw
symbol defects. These tools apply to the continuation setting without
changing the original strip norm.

The ordinary retained comparison modules under
`StageGluing/RightInverse/Retained/Comparison/` are useful templates:
`ShiftedOn.tube_eventuallyEq` and `coefficient_conj_ae` explicitly derive
coefficient covariance from the actual canonical tube law. They depend on
the ordinary mixed-stage canonical tube and its Hamiltonian; applying them
to a continuation tube requires a new native identification, not a type
cast or an assumed operator equality.

The cylindrical `NativeCylindricalIndexTwoBoundaryPhysicalPatches` theorem
`exists_eventually_cylindricalSplice_physicalPatches` constructs genuine
cutoffs and both commutators, but assumes a true trace readback, uniform
frame/inverse-frame derivative bounds, and a pre-cutoff local symbol
comparison. `RetainedPhysicalPatches.exists_retained_neck_physicalPatches`
discharges these for its actual `DirectSplice` geometry and retained raw
coefficient packet; it does not identify a continuation preglue with that
geometry. `ThreePatch.exists_cylindricalSplice_threeFibreMaps` is likewise
tied to the actual `DirectSplice.tracePlanes`. The lower-level
`exists_threeStripFibreMaps` construction is reusable after proving the
continuation trace, support, inverse and norm laws.

The cylindrical exterior theorem
`exteriorCentreSymbol_weightedSlope_exact` is already generic in the raw
symbols and constant fibre equivalence. After the genuine native plateau
identity it isolates exactly the smooth-weight slope discrepancy. Its
`norm_exteriorCentreSymbol_weightedSlope_le` gives the existing
`δ/(R/16)^2` bound on a suitably distant patch. No additional unscaled
translation norm factor should be inserted into `nativeFibrePatch`.

## Remaining original-action obligations

The original blueprint requires the derivative at the centre of the
**same retained restored continuation equation** to be an isomorphism on
the **same original one-phase kernel**, uniformly over every allowed
breaking in the full finite carrier. Its dependencies explicitly include
continuation regularity and Fredholm index, all endpoint regularity/index
inputs, actual carrier finiteness, frames and physical phase.

In particular `NativeRegularAt` retains an actual regularity chart and
possibly an off-centre represented state. It supplies onto-ness and
Fredholm information for that derivative, not for an arbitrarily selected
fixed transport. Transporting its information requires the actual
bounded source/target equivalences and the full corresponding symbol
identity. The O3 field is expressly only gauge-equivalent to that chart.
The source investigation has not proved that missing transfer.

After the plateau identity one still needs the transition-region
comparison, actual cuts/patches and both commutators, compatible component
inverses and kernel dimensions at the retained weight, the actual
translation-column equation defect, and final finite-carrier assembly.
The phase norm and response modules remove separate analytic obligations;
they do not supply these geometric ones. Nothing found here requires a
manuscript change. The mismatch to avoid is claiming the full action from
an operator-level input assumption that has not been attached to the
paper's retained native geometry.
