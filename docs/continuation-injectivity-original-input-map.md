# Original-input map for continuation neck injectivity

This note explains the mathematical input map for action
`continuation-maps--breaking-injectivity`. The implementation is in
`JainFirst/Unconditional/ContinuationInjectivity/`. It proves a statement
about the supplied original correction states and their original fixed
physical phase. It does not construct the coherent correction family or
replace it by a choice with additional properties.

## The original conclusion

For each allowed breaking `b`, retain the original frame family `T`, the
original threshold `N`, and the original source state
`state R hR : StripW1p δ (T.frames R ...).planes 4` for every `R ≥ N`.
Its physical map is literally

```lean
(T.frames R ...).tube.map (state R hR)
```

The conclusion is that some later `B ≥ N` makes this map injective in
`R ≥ B`. Equality is equality of these continuous maps on the original
compactified square. The original smooth native recovery has this same
map, so the conclusion is also the original native-recovery statement.
The theorem does not quotient by translation and does not change the
two component maps, the full chord endpoints, the boundary tracks, or
the retained frame and tube choices.

The blueprint asks for a threshold for each breaking. It does not ask
for a common injectivity threshold for every breaking simultaneously.
Accordingly no finite-carrier premise is introduced in the proof.

## Fields of the supplied original data

`OriginalSlicedCorrections T u shift` exposes exactly the fields used by
the proof. Its record contains no uniqueness, injectivity, comparison,
convergence, or inverse field. In the negative case `shift = id`; in the
positive case `shift R = -R`. The same signs apply to compact and moving
families.

| Record field | Original input | Identity retained |
| --- | --- | --- |
| `threshold`, `start_le` | The coherent producer's neck threshold, above the supplied frame family's start | The same later-ray source spaces |
| `rate`, `constant`, `rate_pos` | The positive exponential rate and constant in the original correction clause | The same constants; no extra rate requirement |
| `state` | The coherent producer's selected state function | The exact supplied state at each neck |
| `regional` | Membership of that state in the original tube region | The original full-radius region |
| `norm_le` | `‖state R hR‖ ≤ constant * exp (-(rate * R))` | The original weighted `StripW1p` norm and weight |
| `referenceNeck`, `reference_start` | The original physical phase slice's `neck` and `start_le` | One actual reference tube from the same supplied family |
| `test`, `chart` | The original reference phase's `test` and `chart` | The same cutoff, covector, and inverse chart |
| `chart_source` | The reference phase's full-source equality | `openStrip ×ˢ ball 0 S.radius` for the original reference tube `S` |
| `chart_graph` | The reference phase's graph equality | The exact `augmentedTube S` |
| `centre` | `reference.centre_tube (reference.test_support hz)` | The original autonomous strip `u` on the fixed cutoff support |
| `normalized` | The original reference phase's `normalized` | The original tube frame applied to the actual derivative of `u` |
| `functional` | The original physical phase slice's `functional`, evaluated at the same later neck | A functional on the exact current original weighted source |
| `pullback` | The equality component of `whole_region_pullback` | The same fixed physical phase agrees with that functional on the whole original region |
| `slice` | The coherent producer's membership in the original one-phase slice | `functional R hR (state R hR) = 0` |

The current implication is independent of the proof that these fields
are jointly produced. They are the original correction and phase
predecessor conclusions, not conclusions newly asserted by this action.
The original producer also carries equation, right-inverse, continuity,
and uniqueness data; none is an additional premise of this implication.

The reference phase's centre equality is originally stated on its
`componentPhaseWindow`. The test's `test_support` includes its support
in that window. Restricting that existing equality to the support gives
the `centre` field; no stronger centre agreement is requested.

## Exact source-level phase correspondence

The original phase contract inspected for this contribution is
`ContinuationPhysicalPhase.OriginalPhysicalPhaseSlice`, in
`JainFirst/Unconditional/ContinuationPhysicalPhase/PaperPhaseContract.lean`,
with reference data in `ReferencePhase.lean`. These are the physical-phase
lane's source files, independently reviewed against its supplied source
snapshot. The injectivity proof does not import or alter that peer lane.
Instead it is quantified over the identical primitive data, so it remains
applicable to the supplied phase when that producer is integrated.

For an original phase slice `P`, its reference phase is definitionally

```lean
physicalPhase P.reference.test P.reference.chart (shift P.neck)
  (ContinuousLinearEquiv.refl ℝ X)
```

and its source functional is `P.functional` on the same included neck
ray. The record's `pullback` is the second conjunct of

```lean
P.whole_region_pullback R state regional
```

The first conjunct, membership in the reference phase domain, is part
of the original producer and is not needed as a separate hypothesis in
the injectivity proof: the proof independently constructs a suitable
open physical-map neighbourhood from the supplied reference tube and
the original correction estimate. The full-region equality retained in
the second conjunct is used at the supplied correction itself.

The phase's source threshold precedes the coherent correction threshold
in the original common data. Reindexing `Ici` subtypes therefore uses
the original inequality and proof irrelevance only. No functional is
replaced and no fresh phase is chosen.

## Why the conclusion follows

The proof has two independent analytic parts and a short composition.

First, the original finite-dimensional readout of the retained frame
turns the exponential source estimate into uniform physical displacement
from the original preglue on the entire closed strip. At the negative
exterior `s ≤ -R/2 - 1`, the preglue is exactly `u(s+R,t)`; at the
positive exterior `s ≥ R/2 + 1`, it is exactly `u(s-R,t)`. These are the
original preglue formulas. Nonstationarity of the allowed autonomous
component gives finite-window translation separation. Equality of two
corrected maps then forces the two neck parameters to be arbitrarily
close once both are sufficiently large. The use of the entire exterior
avoids an unproved bound on the neck difference.

Second, the supplied full-radius inverse chart defines the same physical
phase near the original autonomous component. A smooth scalar kernel is
constructed near its compact support using a manifold cutoff. This
kernel agrees with the original phase on an open neighbourhood of the
component; it is only an analytic representation of that phase. The
normalization of the supplied original covector makes the translation
derivative nonzero. A continuous scalar derivative argument therefore
gives uniqueness of a sufficiently small translation at which this
same phase vanishes. No unique-root statement is supplied as a final
hypothesis.

The exterior estimate also gives compact-open convergence to `u` at the
original end translation. Thus both corrected maps eventually lie in
that fixed phase neighbourhood. Their original phase equations vanish
by `pullback` and `slice`. Equality of the physical maps turns those two
equations into two small translation zeros of the same phase. Local
uniqueness forces `R = R′`.

This proof uses only value convergence derived from the source bound;
the stronger original physical-jet convergence is not an extra premise.
It also does not require the energy-convergence or actual-index actions.
The original blueprint predecessor records are a separate integration
decision and are not rewritten in these source modules.

## Original paper coverage

`PaperNeckInjectivity` is a dependent match on the exact
`PaperContinuation` type and the supplied `RetainedPaperFrames`.

| Original constructor | Family consumed |
| --- | --- |
| `ordinary` | The supplied compact family for every stored member |
| `compactPhysical` | The supplied compact family for every stored member |
| `compactFinal` | The supplied compact family for every stored member |
| `ordinaryToIncoming` | The supplied compact family for every stored member |
| `incomingToOrdinary` | The supplied compact family for every stored member |
| `selectedCompact` | The supplied compact family for every stored member |
| `ordinaryToSelectedIncoming` | The supplied compact family for every stored member |
| `selectedIncomingToOrdinary` | The supplied compact family for every stored member |
| `selectedMoving` | The supplied moving family for every stored member and its supplied direction |

Each family statement quantifies both signs and every matched pair of
full endpoints. It requires the autonomous component to be nonstationary,
as for an allowed broken end level. `paperNeckInjectivity` uses the
original positive paper weight through its nonnegativity consequence.
`retainedPaperNeckInjectivity` specializes the universal theorem to the
named original retained choice; the universal theorem also applies to a
supplied coherent refinement of that choice.

The compact and moving ambient readers are the original isometric
inclusions. The moving isometry proof is the elementary product
factorization already used in
`CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry`;
it is reproduced locally to avoid importing independent compactness
results. The inclusion itself is unchanged.

## Acceptance boundary

This note records the field and coverage correspondence. It is not build
acceptance evidence. Source-bound compilation, exhaustive origin and
axiom auditing, and independent original-contract/evidence review are
recorded separately by this contribution's build and review process.
Until those gates pass, the new files are implementation work in progress.

No alteration to the paper's mathematical claim is required by this
argument. The proof makes explicit why nonstationarity, the original
fixed phase, and the original correction estimate together imply the
claimed per-breaking neck injectivity. Existence of the coherent
correction family remains the separate original producer obligation.
