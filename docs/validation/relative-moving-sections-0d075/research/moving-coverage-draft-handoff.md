# Moving native coverage: completed source draft

The source is `NativeRelativeContinuationSectionMovingCoverage.lean`, SHA256
`cc8b5c0adf4408a8e5e92cd3f964717b0fe2dae2ea7b86b008a100c942a3c849`.
It has 395 lines and five public theorems. It remains outside the active
manifest, uncompiled, with independent source review pending. No earlier
research proof or active implementation source was changed.

## Exact new result

`RetainedMovingSectionCoefficients.exists_joint_native_coverage` takes the
same selected reference packet `C`, the same construction-time attachment
`A` for the literal G/F/Ψ/L, and the original outgoing/incoming spectral-rate
certificates. For every `r > 0` it constructs an open set

```lean
O : Set (Parameter × C(Square, Target))
```

containing `(p₀, u.map)` and lying over `movingNeckNeighborhood p₀.1`.
Every actual original continuation strip `v` at parameter `q` whose pair
`(q, v.map)` belongs to `O` yields

```lean
∃ x ∈ C.tube.region, x ∈ C.tube.core ∧
  ‖C.tube.fullBoundedValue x‖ < r ∧
  (relativeMovingTube WB forward C.tube p₀.1 q.1).map x = v.map ∧
  Ψ (x, q) = 0.
```

The `x` in all five conclusions is exactly the state returned by the
existing raw inverse supplier. Its smooth representative and weighted
jet equality construct its core witness. The gauge changes its physical
map, preserving the same state, plane family, weight and coordinate value.

## Four supporting theorems

1. `CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_variableRate_of_tracePlanes_eq`
   adds only an explicit equality between the displayed plane family and
   the literal frame-derived planes. It eliminates that equality and
   applies the existing variable-rate inverse theorem. There is no second
   completion or newly selected frame.
2. `sectionGaugeClock_to_zero_local_tails` proves the actual `T → 0`
   clock is zero on `sourceTails (|T₀| + 2)` for `T` near `T₀`. Its inputs
   are `compactClock_zero` and `moving_compactClock_local_tails`; it does
   not assume zero lies near `T₀`.
3. `sectionGaugePhysicalMap_to_zero_eventually_identity` strengthens the
   physical identity to a source germ in all of `Point` beyond
   `|T₀| + 3`. The neighborhood is defined by the strict inequality
   `|T₀| + 2 < |w.1|`. This supports within-derivative equality even on the
   closed time boundary.
4. `exists_referencePullback_joint_neighborhood` combines the Topology
   draft's both-neck compact-open continuity with continuous postcomposition
   by the ambient inclusion. An open sup-norm ball on the compact source
   gives the raw pointwise smallness needed by the inverse estimate.

## Exact composition

The inverse supplier is applied to `C.referenceFrame`,
`C.referenceCompactTube`, `C.referenceLower`, `C.referenceUpper`,
`C.referenceFeature_firstJetBound`, `C.planes_eq_reference`, `C.rawTube`
and `C.raw_compactTube`. The smaller radius is
`min (r / 2) (C.rawTube.radius / 2)`.

The raw maps are literally the gauges `q.1 → 0` of `v.map` and
`p₀.1 → 0` of `u.map`. Their smoothness is the existing
`referencePullback_smooth`. The exact selected lower range follows from
`lowerEmbedding_range`, `profile`, and `compactClock_zero`; the upper
embedding is unchanged by the gauge.

The original retained-rate theorem supplies full end jets for both native
strips at the same `δ`. The same-chord decay theorem allows their actual
different data and tracks. The two raw tail germs give equality of their
ambient difference and its `fderivWithin` to the original difference.
Only the source cutoff is enlarged to `max Rdec (|p₀.1| + 3)`; the chosen
rate and multiplicative constant are unchanged.

The raw inverse's smooth representative yields the original state's
`fullBoundedValue` bound and core membership by the existing fixed-region
argument. `C.tube_eq_relative_raw` transports region, core and coordinate
value; the physical cocycle composes `0 → p₀.1 → q.1` and cancels the
candidate pullback `q.1 → 0`. Finally
`A.core_zero_iff_nativeEquation` and `v.equation` give the original `Ψ` zero.

## Residual scope

The construction-time `A` must still be retained with the chosen G/F/Ψ/L;
it cannot be extracted from the outer existential that erased those
equalities. No new positivity, smoothness, decay, energy, weighted-norm
closeness, or equation for a raw pullback is an input to this coverage
theorem. The native candidate supplies its own original smoothness and
equation through its existing `ContinuationStrip` fields.

This theorem concerns coverage. Continuous weighted inverse coordinates,
the native zero homeomorphism, and the final atlas remain separate work.
No frame/index ownership is changed and the original parameter-sections
action remains Open. No manuscript mismatch has been identified.

## Import closure and validation boundary

`moving-coverage-draft-import-review.json` records the current exact source
hashes, rather than the older two repaired root hashes retained in some
historical research reports. The 2,492 project dependencies excluding
this new root consist of:

- 2,456 exact qualified inherited matches;
- 11 current active owned sources;
- six uncompiled research predecessors;
- 19 base project sources absent from the selected inherited map.

There are no source mismatches, missing project files or new direct
external boundaries. The additional base source relative to
SelectedRecovery is `NativeSelectedContinuationZeroChartsNativeRecovery`.
The detailed report does not equate selected-map absence with absence of
all compatible receipts; build-scout separately qualified the two energy
prerequisites from PR77.

No local compiler or new hosted target has been run. All theorem elaboration,
strict linter behavior and final acceptance still require the qualified
hosted process. The proof file is frozen for independent source review.
