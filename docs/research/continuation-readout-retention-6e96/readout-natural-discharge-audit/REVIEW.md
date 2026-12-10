# Same-family readout naturality and initial ordinary recovery

## Result and scope

This is a bounded source/API audit for the native physical-column caller at `a623c799411ae5cfa09485817a13cfc34b41f062`, source SHA256 `c08ca052aaeea2973577a5ea726998ab55d1d39598bf30cc4b252a423b47a461`. It introduces no Lean source, parameter choice, frame selection, compiler run, workflow or acceptance claim.

Both requested inputs have an existing faithful construction route:

1. The equation-continuity producer retains the full nonlinear naturality law of the **same** selected compact frame family. The existing physical-phase base-readout theorem turns that certificate into `ClockIndependentDisplacementReadout` for its literal coefficient readout. A previously published integration adapter already performs this transfer, so a second generic proof is unnecessary.
2. The accepted stronger initial ordinary recovery supplier returns one `Q` with all the global recovery, zero, smoothness, first-jet and two-edge trace certificates required by the caller. The original `C`, its frame, weight and tube radius remain fixed.

The distinction between an initial certified choice and an earlier weak choice is essential. Neither route proves equality with an arbitrary previously chosen family or recovery map. The new physical-column theorem remains conditional for such an arbitrary old value unless the corresponding same-value certificates were retained.

## Immutable inputs

`SOURCE-PINS.json` records the complete bytes, Git blob IDs and SHA256 values of seven decisive files. The five equation/readout files were read in full at main snapshot `a40020929e8b19a92a1dfdb6c37bc96179a9a3e1` and independently compared with complete immutable public raw readbacks. The recovery source was read at accepted comparison proof `186535f42dd220a4ef9715283ddbd906f8a5deed` and compared with its original readable source member. The existing phase adapter was read in full from its separate immutable integration commit.

- [PhysicalPhase/Readout](https://github.com/gexahedron/unit-vector-flows-lean/blob/a40020929e8b19a92a1dfdb6c37bc96179a9a3e1/JainFirst/Unconditional/ContinuationPhysicalPhase/Readout.lean).
- [EquationContinuity/FramesNaturality](https://github.com/gexahedron/unit-vector-flows-lean/blob/a40020929e8b19a92a1dfdb6c37bc96179a9a3e1/JainFirst/Unconditional/ContinuationEquationContinuity/FramesNaturality.lean).
- [EquationContinuity/FramesSections](https://github.com/gexahedron/unit-vector-flows-lean/blob/a40020929e8b19a92a1dfdb6c37bc96179a9a3e1/JainFirst/Unconditional/ContinuationEquationContinuity/FramesSections.lean).
- [EquationContinuity/CompactSelection](https://github.com/gexahedron/unit-vector-flows-lean/blob/a40020929e8b19a92a1dfdb6c37bc96179a9a3e1/JainFirst/Unconditional/ContinuationEquationContinuity/CompactSelection.lean).
- [EquationContinuity/Retained](https://github.com/gexahedron/unit-vector-flows-lean/blob/a40020929e8b19a92a1dfdb6c37bc96179a9a3e1/JainFirst/Unconditional/ContinuationEquationContinuity/Retained.lean).
- [OrdinaryRecoveryTrace](https://github.com/gexahedron/unit-vector-flows-lean/blob/186535f42dd220a4ef9715283ddbd906f8a5deed/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryRecoveryTrace.lean).
- [Existing EquationPredecessor adapter](https://github.com/gexahedron/unit-vector-flows-lean/blob/e781f88e356706c1aa09a6e30b2601e0ef811de2/JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean).

## Exact readout route

`FullFibreReadoutNatural base` says that equal transverse time, equal physical centre and equal represented physical displacement give equal values of `base`, for all fibre values. The production retraction recipe proves this directly in `fullFibreReadoutNatural_retracted`. The strengthened initial tube supplier `exists_uniformCompactNativeTube_natural` returns this law with its original readout. The next supplier `exists_uniformFramedSections_natural` retains that same base readout while introducing the longitudinal clock.

`CompactReadoutNatural A` is precisely the existential statement

```lean
∃ baseReadout,
  FullFibreReadoutNatural baseReadout ∧
  ∀ f v, A.readout (f, v) = baseReadout (f.2, v)
```

Consequently `clockIndependentDisplacementReadout_of_base base hbase hread` proves the requested property of `A.readout`. It does not change `A`, its radius, its centre, its branes or any frame.

`exists_negativeCanonicalCompactFrames` and its positive analogue return the original admissible frame type together with `CompactReadoutNatural T.coefficients`. Their construction obtains the richer section tuple once; the retained coefficient object is exactly that tuple's `A`.

At the retained-family level, `RetainedCompactIsContinuous T` stores, for each supplied matched pair, the conjunction

```lean
let S := T.negative input x y w u
CompactReadoutNatural S.coefficients ∧ ...
```

and the corresponding positive conjunction. Thus the caller's negative `hNatural` can be obtained by destructuring `(hContinuous.1 input x y w u).1` and applying `clockIndependentDisplacementReadout_of_base`; the positive proof uses `.2`. No neck, gauge, source state or phase is reselected.

This exact argument is already present in `retainedCompactIsContinuous_phasePredecessor` at integration commit `e781f88e`. The same file projects the actual native C1 gauge tuple to C0, preserving its gauge, radius, neighbourhood and region clause. Its nine-case theorem `paperRetainedIsContinuous_phasePredecessor` acts on a supplied original `T` and its certificate. Its `equationRetainedPaperPhaseContract` applies that theorem to the named certified family.

The named selector is `continuousRetainedPaperFrames`, the value of the stronger subtype `retainedPaperFramesWithContinuity`. Its theorem `continuousRetainedPaperFrames_continuous` proves the certificate for that exact value. `retainCompactContinuousFrames` and its moving analogue make each matched-pair choice from the joint existential itself; `choose_spec` retains the property of the selected witness. This preserves the original paper family, member, endpoint data, weight and common upstream parameter. It does not invoke a new regularity/parameter choice.

The old `ContinuationBreakingFrames.retainedPaperFrames` remains a different, weaker selector. No equality between the two selectors is stated or follows merely because both inhabit the original retained-data type. For an already fixed old `T`, the legitimate interface is a same-`T` certificate such as `RetainedCompactIsContinuous T` or its already-projected `hNatural`, not an assertion that `T` was constructed by the newer recipe.

## Exact initial-Q route

For the supplied original ordinary chart `C`, the accepted theorem `exists_originalOrdinary_regionalRecovery_withTrace G φ axes u C` returns one tuple `ρ, U, Q, B, ε` with:

- `ρ > 0`, open `U`, the entire original compact feature range contained in `U`, and smooth `Q` on `U × ball 0 ρ`;
- `Q(feature(q), 0) = 0` for every compactified source point;
- recovery of every sufficiently close physical point into the **original** ball of radius `C.tube.radius`, with the exact original compact tube;
- a positive bound `B`, a positive trace radius `ε ≤ ρ/2`, and the regional full first-jet estimate for every real source shift;
- one trace-radius certificate for both complete boundary edges, with values in the exact original `C.planes side s`.

The supplier obtains the canonical recovery tuple once and calls production `exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius` on that same `Q`, `C.tube` and `C.compactTube_eq`. It then takes the minimum of the half-radius and the trace radius. This changes only an ambient smallness threshold; it does not shrink the original tube or replace its frame.

Every strong-Q argument of the `a623` caller is a projection of this tuple. Set `Brec := B` and `rTrace := ε`. Its required `rTrace ≤ ρ` follows from `ε ≤ ρ/2` and `ρ > 0`. Its `hRecovery` forgets only the supplier's additional physical readback clause, retaining smoothness and both the value and source-derivative bound. The complete physical recovery remains available through the independently retained `hRecover`. These projections do not change the selected `Q`.

This closes the construction obligation when clients choose the recovery tuple once through this stronger initial supplier. It does not certify an unrelated earlier `Q` chosen from the old weak existence statement. Such a client must retain its existing constructor certificates or prove a same-Q identification; replacing its `Q` would change the theorem's witness.

## Remaining interface and paper scope

The original `a623` column caller assumes an arbitrary original compact family `T`, a fixed original compact phase, and `hNatural`. Its readout assumption can now be supplied from the existing certified family interface. The old fields inspected in `FixedCoefficients`, `NegativeCompactFrames` and `PositiveCompactFrames` retain centre values and first fibre derivatives, not this complete nonlinear law. Centre and first-derivative equalities alone do not identify a whole nonlinear readout. This audit is not a formal independence proof about every possible combination of old fields; it identifies the precise missing certificate in the existing selection pipeline.

The main snapshot's catalogue explicitly separates the phase deduction from the equation-continuity predecessor and identifies `e781f88e` as an integration-only adapter. This audit did not re-run or newly accept that integration or its predecessor. Availability of its source must not be relabelled as fresh compiler acceptance of the entire constructor chain.

No manuscript error has been established by this audit. Selecting coherent tubes with their actual formula at the initial construction is compatible with the mathematical construction. The obstruction arises if a formal interface first discards that formula and later claims it for an arbitrary old selected witness. The faithful next integration step is to retain the existing certified choice upstream and pass that exact same value through frame, trace, phase and inverse consumers; alternatively obtain an explicit certificate for the already fixed original value. The original phase, `C`, `Q`, weight and native preglue must not be replaced silently.

The action `continuation-maps--breaking-sliced-inverse` remains Open. This audit neither proves the final sliced inverse nor removes the remaining component/rank/commutator assembly and moving-family obligations.
