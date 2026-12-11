# End-breaking finite energy through the canonical relative boundary gauge

11 December 2026. Target: `continuation-homotopies--end-breaking-finite-energy`. This review fixes one implementation of the still-open existential producer `continuation-homotopies--end-breaking-uniform-frames`, then deduces finite energy of its actual correction. It does not alter an accepted theorem quantified over arbitrary frame families.

## The original obligation and the permitted normalization

For each retained e=(v,w,tau0), tau0>0, the original producer must construct a fixed completed state source at every large gluing neck R, a parameter neighborhood independent of R, a tube T_(R,sigma), the original weighted residual of H_(tau0+sigma), uniform frame/tube bounds, and a boundary trivialization fixed near the autonomous phase test. Its central map is the accepted literal preglue U_R. The original source and target are `StripW1p delta planes_R 4` and `StripLp 4`, with the physical multiplier exp(delta*abs(s)). The basic retained frame at sigma=0 is the `FramedSectionAt` construction used by `ContinuationBreakingFrames.Restored`; its centre need not solve an equation.

Construct the sigma family by the existing function, for that same retained base tube S_R:

```lean
relativeMovingTube W forward S_R tau0 (tau0 + sigma)
```

Here W is the already selected buffered cylindrical window, `forward` is the direction of the same selected round trip, and the original physical target is the complete complex-plane and sphere product. Choose the parameter radius once as a positive number at most min(1/2,tau0/2). No endpoint, coefficient, relative parameter, weight, brane, preglue or source completion is replaced.

All further frame, inverse, remainder, correction, recovery, phase, class, index and coverage actions use this one constructed family. This is a specified witness for an unconstructed existential producer; it is not an assertion that any boundary-compatible tube equals this tube.

## Exact existing typed construction

The definitions in `NativeRelativeContinuationSectionMovingTube.lean` have the types

```lean
relativeContinuationTubeGauge W forward tau0 tau :
  ContinuationTubeGauge Model (M := Target)

relativeMovingTube W forward S_R tau0 tau :
  SpatialStripTube Model (M := Target) delta planes_R
```

They take an arbitrary `SpatialStripTube`, not a tube at a solution. In particular there is no attempt to instantiate `MovingReferenceReadout` or `nativeRelativeContinuation_gaugeSection_realizes` at U_R: those convenience results have a native-solution centre hypothesis, which the preglue does not meet.

The constructor is

```lean
S_R.postcomposeContinuationGauge
  (relativeContinuationTubeGauge W forward tau0 tau)
```

`SpatialStripTube.postcomposeContinuationGauge` in `NativeSelectedContinuationSectionTube.lean` leaves the completed coordinate reader, radius and trace-plane-indexed source unchanged. Its actual tube is the old tube followed by a genuine pointwise smooth diffeomorphism. Its inverse frame is the chain rule, built into the constructor. In `NativeSelectedContinuationSectionTangents.lean`, `postcomposeContinuationGauge_frameAt_displaced` identifies it at every regional state with the old inverse frame composed with the inverse derivative of that same diffeomorphism. It is not a newly selected frame.

The following equalities are proved by `rfl` in the relative-tube module:

```lean
relativeMovingTube_value
relativeMovingTube_fullBoundedValue
relativeMovingTube_radius
relativeMovingTube_core
relativeMovingTube_region
```

Consequently the source norm, the trace-plane carrier, every completed state, the original region and the radius are identical for all sigma. The target is the same fibre-valued `StripLp 4`. No weight is recentered, and no weighted translation is declared isometric. The physical multiplier remains exp(delta*abs(s)); the source coordinate s has not changed.

## Boundaries, full chords and phase support

`relativeMovingTube_lower_iff` is an equivalence with the exact selected profile at tau0+sigma. `relativeMovingTube_upper` is equality of the whole upper boundary map. `relativeMovingTube_chords` fixes both complete chord paths pointwise for every completed state. Thus the original side and end certificates of S_R transfer directly to the prescribed physical H tracks.

For the tangent statement use the generic

```lean
SpatialStripTube.postcomposeContinuationGauge_tangentAt_displaced
```

from `NativeSelectedContinuationSectionTangents.lean`. It requires only the original boundary tangent characterization and smooth brane embedding. Together with `referenceBraneImage_cocycle` in `NativeRelativeContinuationSectionMovingReferenceTransport.lean`, it gives the tangent of the original brane embedding at the actual parameter. The underlying brane carrier/model is unchanged; `BraneData.continuationGaugeImage` changes its embedding by the explicit diffeomorphism. This generic argument has no native-centre assumption. The same lower equivalence and upper equality hold on fibre points, so the `lower_fibre` and `upper_fibre` clauses are retained as well as regional-state membership.

The stronger local identity needed by a physical phase is already proved:

```lean
relativeContinuationTubeGauge_eventually_identity
  (tau0 : Real) (hTau : tau ∈ Ioo (tau0-1) (tau0+1))
  (z : Point) (hfar : abs tau0 + 3 ≤ abs z.1) :
  ∀ᶠ w in nhds z, ∀ y,
    (relativeContinuationTubeGauge W forward tau0 tau).action
      (stripParameter w.1, chordParameter w.2) y = y
```

Thus the gauge is identity on a source neighborhood, for every target point, not just at the centre or on the boundary. All physical derivatives and vertical frames agree there. `postcomposeContinuationGauge_frame_eq_of_identity` and `postcomposeContinuationGauge_zeroth_eq_of_eventually_identity` make the two needed first-order assertions explicit.

If the fixed physical phase test on v has longitudinal support in [-L,L], its translated test in a negative (respectively positive) gluing lies in [-R-L,-R+L] (respectively [R-L,R+L]). For R at least L+abs(tau0)+4 the entire support has a neighborhood in the identity region. The original construction already permits increasing the sufficiently-large-neck threshold. This assertion holds for every fixed compact test before choosing one, so it creates no circular dependence of the frame producer on the later phase choice. The test and its normalization, then the phase slice and parameter direction, remain exactly the original ones. There is no phase condition on w or sigma.

## Uniformity adds no new long-neck estimate

Write c_tau(s) for the actual round-trip clock, and

    theta(s,t,sigma) = (1-t) * (c_(tau0+sigma)(s)-c_tau0(s)).

The actual gauge fixes all sphere coordinates and acts on z=x+iy as

    (x,y) ↦ (x, y + theta(s,t,sigma) d(x)),
    d(x) = incomingProfile(x)-outgoingProfile(x).

These are the literal definitions `sectionGaugeClock`, `planarGaugeMotion` and `cylindricalTestComplexShear`, not an auxiliary transformed equation. The inverse replaces theta by -theta. At sigma=0 theta=0 exactly.

For abs(sigma)≤eta≤1/2, theta vanishes for abs(s)≥abs(tau0)+2 by `sectionGaugeClock_local_tails`. The profile difference d vanishes outside [-W.C-2,W.C+2] by `cylindricalTestProfiles_equal_left/right`. Both functions are smooth; `contDiff_relativeFiniteClock` and `contDiff_cylindricalTestComplexShear` are the source proofs. Therefore for each finite derivative order all derivatives of the displacement theta*d, with respect to sigma,s,t,x, are bounded uniformly on the compact set

    [-eta,eta] × [-abs(tau0)-2,abs(tau0)+2] × [0,1]
      × [-W.C-2,W.C+2].

Outside it the nontrivial displacement and its derivatives vanish. Its y derivative is zero, and sphere derivatives vanish. The gauge and inverse consequently have uniform derivatives of every positive order; the identity part contributes only the fixed first derivative. These constants depend on the original e and window, not on R. For a finite configuration carrier take their maximum, as already permitted by the original finite-family uniform-frame action.

The old uniform frame and tube bounds are thus preserved by the chain rule, with larger constants chosen once. The same statement gives continuity in R of all tube and frame data whenever it holds for S_R: the extra gauge has no R dependence. It also gives uniform mixed parameter/state/source derivative bounds used in the unchanged nonlinear-remainder producer. It does not prove that producer's inverse or remainder estimate; those remain the same original obligations. There is no new analytic estimate to be formalized separately for the boundary gauge, only compactness applied to this explicit smooth finite-dimensional formula.

For the coefficient readout the existing theorem is stronger than an informal chain-rule assertion. `moving_coefficients_of_retained_readout` in `NativeRelativeContinuationSectionMovingCoefficients.lean` takes an arbitrary base tube S, the same smooth finite readout, actual first-jet background and original domain. It constructs smooth principal and zeroth coefficients and proves their native formulas on the whole original ball for exactly `relativeMovingTube`. `relativePhysicalReadout_eq_tube` reads the whole original physical source by the exact bounded clock. `domain_relativePhysicalReadout_eq` states equality with the old coefficient domain; the invertible ambient shear preserves both injectivity and the original sphere normalization domain, so no additional radius or feature neighborhood is selected. If a separate bounded-clock feature is needed, it is the already defined `continuationBoundedLength (abs(tau0)+2)` with fixed bounded jets; its product with the existing finite features is still a compact fixed feature set.

The base frame producer already supplies the finite readout/background and compact bounds needed in these statements. The required sigma-zero full residual is restored with the original offset, not set equal to zero.

## The restored nonsolution section is the existing relative section plus the original offset

The full jointly smooth equation can be defined at the same producer by

    F_R(x,sigma) = spatialRelativeSection_R(x,tau0+sigma) + offset_R,

using the actual native coefficients just described, reference parameter tau0, and fixed cutoff L=abs(tau0)+3. `spatialRelativeSection_contDiffOn` in `JainFirst/Native/SpatialRelativeSection.lean` has no centre-solution hypothesis. The original offset is the weighted base centre residual, already supplied by the end-preglue-error and restored-frame construction. Its addition preserves smoothness and all parameter/state derivatives.

On smooth states the defining coefficient subtraction gives

    e^(delta|s|) [d_s xi + G_tau d_t xi + F_tau - F_tau0(0)]

and the offset restores the last missing term. Exact coefficient freezing on abs(s)≥L is `moving_gaugeZeroth_local_tails`, so the relative cutoff changes nothing. This is the same elementary expansion proved by `restoredSection_physical`; it does not invoke the native-centre realization theorem, whose zero-centre assumption would be false here. The section has the actual H_(tau0+sigma) Hamiltonian and moving lower boundary throughout. Only its coordinates are gauged.

## Finite energy of the retained correction

Now take the original correction (x_R,sigma_R) in this family, with its already recovered closed-strip smoothness and original physical equation. Set tau=tau0+sigma_R, f=S_R.map x_R, and g=(relativeMovingTube W forward S_R tau0 tau).map x_R.

1. **The original centre has longitudinal L2.** For the native H_tau0 component w, `movingRelativeContinuation_fullEndJets_of_retainedRates` supplies the exact original full end jets for every finite tau0 and retained relative parameter. The complete outer chords are those already present in e, so their smoothness is an existing field. Apply `SpatialStripTube.continuation_centre_memLp_longitudinal_two`. The autonomous component v has `autonomous_longitudinal_memLp_two_of_original_rate`. `negativePreglue_longitudinal_memLp_two` or `positivePreglue_longitudinal_memLp_two` consumes the actual accepted `BreakingPreglueAtLength` certificate, preserving w, its translated partner and the original common chord. This gives L2 for the ambient longitudinal derivative of U_R.
2. **The base physical map f is smooth.** `relativeMovingTube_map` identifies g with `sectionGaugePhysicalMap ... f`. `sectionGaugePhysicalMap_inverse` identifies f with the inverse relative gauge applied to g. `sectionGaugePhysicalMap_jointSmooth`, restricted to its fixed inverse parameter, gives the required closed-strip smoothness of f. No equation or finite energy of f is assumed.
3. **The original positive weight gives L2 for f.** Apply `ContinuationFiniteEnergy.framedSection_physicalLongitudinal_memLp_two` to the same sigma-zero `FramedSectionAt`, positive delta, regional x_R, the smoothness just obtained and U_R's L2 estimate. This theorem uses no PDE. It derives coordinate smoothness in that very retained tube and yields the L2 ambient longitudinal derivative of f.
4. **The actual sigma map has the same L2 tails.** `relativeMovingTube_local_tails` gives g=f for abs(s)≥abs(tau0)+2, for every completed state and all t∈[0,1]. Apply `memLp_two_longitudinal_of_exterior` with f on both ends and compact middle [-abs(tau0)-2,abs(tau0)+2]. Closed-strip smoothness supplies the compact-middle bound. The actual ambient longitudinal derivative of g is in L2. No exterior description of a newly chosen sigma-dependent preglue is needed.
5. **Convert L2 into the actual density's integrability.** `translatedData_sameComplexStructure` identifies J_Htau with J_A, independent of s and tau. By the recovered original equation and `continuationDensity_eq_tame_square_of_equation`, the density is omega(v,J_A v), v=partial_s g. The original compactified map g has compact image. Smoothness of the ambient almost complex structure on [0,1] times that compact image and the existing compact-image two-form bound give `abs density ≤ B * norm(partial_s(incl∘g))^2` for a finite B. As in the accepted composition-energy deduction, B is for this fixed correction; no uniform energy bound or energy-convergence theorem is used. `MemLp.integrable_norm_pow`, scalar multiplication and domination give integrability.
6. **Native readback.** The same map g has the already recovered smoothness and equation, the actual boundary labels and complete chord paths, and now the energy field. It is exactly the required native strip of H_tau. Neither the strip nor any of its selected data is replaced.

## What this does and does not discharge

This deductive proof resolves the sigma gap explicitly identified in `proof-reduction-963e/composition-energy-review.md`. It removes one independent finite-energy task once the producer is normalized to this concrete existing construction. The original end-breaking frame, error, continuity, inverse, nonlinear-remainder and phase tasks remain with their complete estimates. Neither physical-jet convergence nor energy convergence follows from this argument. Those require the separate original estimates and remain open.

No new end-to-end Lean compilation is claimed by this document. The sources named above are existing proofs; the producer normalization and compactness/finite-energy composition are an inlined mathematical reduction. The original-contract reviewer should reject the reduction if the active producer is left abstract, because arbitrary boundary-compatible tube families do not imply the exact tail identity used here.
