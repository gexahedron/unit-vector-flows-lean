# Same-chart readout retention: source-level mathematical review

**UNCOMPILED SOURCE CANDIDATES. No compiler was run. These files are saved
as research outside the production module tree and contribution manifests.
No production selector, blueprint status, or proof controller was modified.**

The candidates advance the constructive design beyond an abstract property
wrapper: both concrete regular-chart constructors retain the finite readout
geometry on the literal chart they construct. A separate candidate identifies
the finite Gram expression with the actual geometric frame change and proves
preservation of both original trace planes. This is not proof acceptance and
does not close the sliced-inverse action.

## Files

All Lean paths are under `JainFirst/Pairwise` in this isolated candidate
directory. They form a prospective overlay, not a production change.

| File | Role |
| --- | --- |
| `NativeSelectedContinuationReadoutGeometry.lean` | Saved six-field certificate and state-specific consequences; adds explicit local properness instances derived from finite dimensionality over ℝ, without new hypotheses |
| `NativeSelectedContinuationReadoutMovingInjective.lean` | Saved arbitrary-displacement moving-readout proof, byte for byte |
| `NativeSelectedContinuationRegularityReadoutCompact.lean` | Concrete stronger compact constructor |
| `NativeSelectedContinuationRegularityReadoutMoving.lean` | Concrete stronger moving constructor |
| `NativeSelectedContinuationRegularityChartProperty.lean` | Same-chart property retained through the existing local/dense/residual Sard argument; imports only existing production modules |
| `NativeSelectedContinuationReadoutFrameChange.lean` | Exact vertical/readback identities, actual frame composition, reverse inverse, and both trace-plane equivalences |

The source provenance JSON records all candidate and input hashes. The two
constructor diffs expose the entire change against immutable production source
`4152c8c12dfbdfed2709d3403e1e2b4870d8000f`.

## Concrete constructor retention

The stronger theorems are
`exists_actualCompactContinuation_regularChart_withReadoutGeometry` and
`exists_actualMovingContinuation_retainedRegularChart_withReadoutGeometry`.

A text comparison verifies that every original argument and every original
conclusion is unchanged, with exactly one added conjunct:

```lean
Nonempty (ChartReadoutGeometry incl C)
```

Each proof calls its original `withGeometry` producer once. It retains the
same `S`, coefficient record, section, linearizations, centre, zero
homeomorphism, full ends, boundary tracks, and tangent readbacks. It does not
invoke the weaker regular-chart theorem and then attempt to recover data that
the weaker existential erased.

| Certificate field | Compact producer | Moving producer |
| --- | --- | --- |
| `feature` | Existing `χ := ℓ.prodMk base` | Existing `compactContinuationPhysicalFeature forward c base` |
| `readout` | Existing `fun p ↦ T.smoothReadout (p.1.2, p.2)` | Existing `continuationPhysicalReadout W T.smoothReadout` |
| `readout_smooth` | Existing `hReadSmooth` | Existing `hReadout` |
| `background_jet` | Original `hbg` | Original `hbg` |
| `fibre_injective` | Compact tube derivative injectivity at arbitrary v | Compact injectivity composed with the actual ambient gauge derivative at arbitrary v |
| `readout_eq_tube` | Original whole-ball `hPhysical` | Original whole-ball physical `hRead` |

The only newly retained constructor fact is `S.radius ≤ T.radius`, already in
both production conclusions. `ball_subset_ball` transfers an arbitrary v in
the original S ball to the compact T ball. No radius is decreased.

In the moving case this is the physical S radius bound after postcomposition
by the actual gauge. The distinct earlier `Raw.radius ≤ T.radius` is not
substituted for it. The taper, gauge, physical shear, and coefficient
background are unchanged. The arbitrary-displacement proof uses the existing
opposite-time inverse to establish ambient gauge derivative injectivity; no
motion smallness or new frame bound is assumed.

This retains literal witnesses inside the new proof. It does not identify its
C with an earlier `Classical.choose` from the weaker existential.

## Same C and x through selection

`NativeRegularAtWithChart` puts `Property C` inside the same existential over
C as the original state-domain, core, physical map, zero, Fredholm, index, and
onto facts. All those facts use the same existential state x. This is stronger
than a conjunction that asserts regularity and an unrelated certified chart.

The local Sard proof retains the original section, open region, Fredholm
neighborhood, native zero homeomorphism, and regularity callback. The callback
returns `⟨C, hProperty, q.1, ...original facts...⟩`. The dense Gδ and residual
versions require certified charts at every original centre and reuse the
existing generic native-carrier results. Forgetful and monotonicity results
discard only the extra property and preserve both existential witnesses.

For readouts, instantiate
`Property C := Nonempty (ChartReadoutGeometry incl C)`. The concrete stronger
constructors provide this property. Family/paper wrappers still need to use
this stronger predicate before common-parameter selection. No already fixed
weak selection is changed by the candidates.

After a represented native solution v is selected, its same core/map proofs
and `hAllEnd a v` feed `g.atNativeSolution`. This yields
`RetainedReadoutAt incl C x` at the same off-centre x, same family parameter,
and original weight. It does not use the centre's jets for another solution.

## Exact frame identification and boundary planes

Production `NativeSelectedContinuationSectionCoefficients.lean` already
proves private `vertical_matches_frame` and `inverse_matches_frame` at an
arbitrary displacement on the closed strip. Their local chain rule uses
equality on the original open fibre ball, which the certificate supplies.
The candidate accesses these genuine existing proofs with `import all`.

The resulting vertical identity is

\[
D_v R(\chi(z),v)
 = d\iota_{S(z,v)}\circ(\operatorname{frame}_{S,z,v})^{-1}.
\]

The Gram reader consequently returns the exact tube frame on each included
physical tangent vector. This holds at nonzero displacements and both strip
boundaries. No extra geometric certificate field is required.

For two original regional states with `C.tube.map x = C'.tube.map y`, the
candidate combines the production full-coordinate readback and
`frame_eq_tubeFrame` to identify

\[
L_2(\chi_2(z),\eta(z))D_vR_1(\chi_1(z),\xi(z))
 = \operatorname{frame}_2(y,z)\circ
   \operatorname{frame}_1(x,z)^{-1}.
\]

Different finite feature spaces X and Y are allowed. The target, embedding,
family, and weight are the same. Interchanging the two certificates and states
gives the pointwise inverse by the continuous-linear-equivalence identities.
The expression is exactly the one estimated by the regional analytic module.

At states in their original smooth cores, the existing `lower_tangent` and
`upper_tangent` equivalences identify both chart planes with the tangent of
the same retained physical boundary brane. The same-map equality then gives

```lean
chartReadoutFrameChange g g' x y (s, 0) a ∈ C'.planes false s ↔
  a ∈ C.planes false s

chartReadoutFrameChange g g' x y (s, 1) a ∈ C'.planes true s ↔
  a ∈ C.planes true s
```

These equivalences give both directions at both boundaries. They assume no
new boundary geometry. These base-file results are pointwise trace-plane statements. The separately
reviewed extension below supplies prospective completed maps, and the new
first-jet package supplies prospective original derivative conjugacy; all remain
uncompiled.

## Remaining requirements and limitations

- All candidates need actual compilation, fresh owned-root checks, exhaustive
  origin/axiom audits, and independent contract/evidence review. Source review
  and statement comparison do not supply any of those acceptances.
- The concrete family adapters, the paper's case wrappers, and the common
  parameter selector still need coordinated migration to the stronger
  predicate. No old weaker choice is retroactively enriched.
- The saved end-jet construction gives a bound at each represented state. It
  does not provide one constant uniform across all necks.
- The completed-map and original-derivative constructions are now explicit
  source candidates described below. They still need kernel validation and
  integration. They do not prove an operator defect tending to zero, a
  parametrix, or the original uniformly bounded one-phase sliced inverse.
- No Fredholm index is upgraded. Continuation index zero and the endpoint
  translation kernel/index-one issue remain distinct.

No contradiction with the paper was identified in this retention problem.
The reduced formal regularity interface discards geometry needed downstream.
These candidates preserve it constructively, subject to future kernel and
integration acceptance.

## Reproducing the prospective overlay

The ten files now under this directory’s `JainFirst/Pairwise/` subtree are a
prospective overlay for frozen source `4152c8c12dfbdfed2709d3403e1e2b4870d8000f`.
They have deliberately not been copied into the production module tree.
The independent regional analytic contribution is still awaiting compiler
acceptance in PR #226. Source comparisons and mathematical review are not
substitutes for fresh Lean checks and exhaustive original-contract/axiom review.

The two early constructor status comments use ordinary block comments so
that the remaining imports stay inside Lean’s import header. This correction
changes no theorem statement or proof. The provenance file records the updated
source hashes. The full sliced-inverse action remains Open.

## Completed-equivalence extension (still uncompiled)

The candidate now also contains `NativeSelectedContinuationReadoutCompletedEquiv.lean`.
It constructs both bounded fibre maps and the actual completed source and target
equivalences from the same two retained readouts, original states, physical solution,
and original end jets. It derives all value and first-jet bounds, preserves both
trace planes, and retains the complete three-slot weighted source action.

The extension compares two charts of one whole continuation component. That extension alone does not prove derivative conjugacy. The new first-jet
package below proposes the missing same-component identity. Neither gives a
collar-only preglue comparison, a neck-uniform bound, or the sliced inverse. The six-file base and this extension have separate
independent source reviews in this directory. They remain uncompiled research;
no compiler acceptance or blueprint-status change is implied.

## Original derivative extension (still uncompiled)

Three further candidate files derive the complete first-jet covariance and the
state derivative of each literal original relative section:

| File | Role |
| --- | --- |
| `NativeSelectedContinuationReadoutGeometricJet.lean` | Same native solution, full fibre germs, and the four-term first-jet identity; reuses the existing geometric theorem only at the evaluated source point |
| `NativeSelectedContinuationRelativeStateDerivative.lean` | Derives the uncut completed formula at every original regional state and proves the exact constant-offset identity before identifying the genuine off-centre state derivative |
| `NativeSelectedContinuationReadoutDerivativeConjugacy.lean` | Exact conjugacy through the frozen actual completed equivalences and surjectivity equivalence for the two original derivatives |

The original reference parameter and current parameter remain distinct. In
particular, the candidate proves

\[
C.\mathrm{sectionMap}(b,a)=C.\mathrm{sectionMap}(0,a)+S_C^a(b)
\]

throughout the original open region. It does not assume the actual constant
`C.sectionMap (0,a)` vanishes. Existing native centre and exact-tail lemmas
supply the normalization and all-displacement freezing; no new zero or freezing
premise is added. The full derivative retains the principal-coefficient
derivative term at the displaced state, and the coordinate change retains
both source-direction product-rule terms.

The proposed conjugacy compares two charts of the same whole native solution
at one actual family parameter and the original weight. It preserves both
original boundary planes and uses the actual end jets of that represented
solution. It does not turn a preglue into a native solution or replace regional
collar agreement with whole-map equality.

`first-jet-author-review.md` explains the proof and every premise;
`first-jet-source-manifest.json` is a clearly derived public source manifest.
The three new files passed independent source/API/mathematical review at the
frozen hashes. The complete report is `first-jet-independent-source-review.md`.
No compiler has run on them; production and blueprint statuses remain unchanged.
This source review does not grant kernel or full-action acceptance.
