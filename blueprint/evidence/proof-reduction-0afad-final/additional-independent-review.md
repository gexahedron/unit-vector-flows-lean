# Independent review of continuity and fixed-K coverage

Reviewer: `proof_reduction`. Source baseline:
`3457495a14692575cef443df1410c23c4cba1e09`.

This review accepts the mathematical deductions in
`native-continuity-review.md` and `fixed-k-coverage-review.md`. It does not
claim a new Lean compilation, a new full-family wrapper, or unconditional
construction of any retained Open supplier.

## The two homotopy native-continuity actions

**Accept** retirement of
`continuation-homotopies--composition-native-continuity` and
`continuation-homotopies--end-breaking-native-continuity`, with the common
natural tube recipe recorded in the existing Open uniform-frame actions
before their correction families are chosen.

The original uniform-frame contracts are existential constructions, and no
produced tube or correction family is replaced. Their original bounds,
spliced transports, original completion, weight, trace spaces, coefficient
domains and nonzero preglue residual remain required. The natural readout
recipe specifies a witness for those constructions. In particular, it does
not assert that an arbitrary neckwise choice of tubes is continuous, or
that a bound on first jets at zero proves full nonlinear continuity.

I checked `FramesNaturality.exists_uniformCompactNativeTube_natural`
directly. Its one radius and globally smooth readout are chosen before
every admitted centre and frame map. The original compact feature range,
actual invertible frames and boundary position sets remain inputs to the
uniform-frame construction. The returned full-fibre naturality is an
identity for every fibre value. The statement supplies literal tube-radius
and smooth-readout equalities; it is not merely an existence theorem for
some unrelated tube with matching derivatives.

The original frame-continuity actions require uniform continuity of the
actual preglue maps and transport matrices on the whole closed strip.
Their compactified uniform-distance estimate extends from the dense
physical strip to the full square. Coupled with the same clock, these are
the features of the natural readout, so their continuity suffices for its
entire nonlinear value. No extra continuity of a selected inverse is used.

I checked the following exact source steps independently:

- `EquationGaugeReaders.sourceGaugeValueReader_eq` is quantified over
  every spatial tube with the actual new trace spaces. It equates the
  original full bounded-value reader composed with the actual weighted
  gauge to the reference reader, on the whole clamped source including
  both boundaries. `continuous_actualSourceGaugeValues` consequently
  proves operator-norm continuity without any continuity premise on the
  arbitrary tube family.
- `NativeTube.dist_compactValues_le_dist_fullValues` compares two
  arbitrary spatial tubes, even with different trace spaces. It controls
  their actual compactified coordinate maps by those full readers, with
  the entire chord faces included. Thus source-coordinate continuity
  gives uniform continuity of the compactified coordinate values.
- The common smooth readout applied to the continuous features and
  coordinate values gives joint continuity of the literal embedded
  physical maps. The actual embedding and the compact-square exponential
  law then give continuity into the original continuous-map space.
  The proof of `continuous_familyNativeMap` supplies exactly this
  geometry. Its fixed-K coefficient packaging is not falsely applied to
  the varying H datum. The generic
  `continuous_nativeMap_of_sourceCoordinates` is the exported final
  interface after its regional readout premise has been discharged.
- `moving_compactClock_local_tails` gives the same constant clock on
  `sourceTails (abs(T0)+2)` for every parameter in `(T0-1,T0+1)`.
  `sectionGaugeClock_local_tails` gives zero for the relative clock.
  Thus the smooth physical-strip formula is jointly continuous also at
  the complete compactified end faces; pointwise parameter smoothness
  alone is not being substituted for this argument.
- The original end-breaking frame contract already prescribes
  `relativeMovingTube W forward S_R tau0 (tau0+sigma)` with the original
  sigma-zero tube. Its core, region, radius and value reader are
  definitionally retained. `relativeMovingTube_map` supplies exactly
  the claimed full compactified map. The prescribed gauges act as the
  identity on the scalar parameter coordinate, so continuity of the
  product correction gives continuity of the actual selected sigma.
  Composing the jointly continuous shear and adding `tau0+sigma`
  proves continuity of the required pair, not just of its state map.

The original nonsolution-centre residual readback remains in force. No
solution-centred chart, new phase, recentered norm, threshold-dependent
replacement of the correction, or centre-zero residual is introduced.

### Accepted-source provenance

The current SHA256 values of the three central geometric sources are:

| Source under `JainFirst/Unconditional/ContinuationEquationContinuity/` | SHA256 |
| --- | --- |
| `FramesNaturality.lean` | `3e752e116b35f2b765bb94010bcbe38e654ed2ecebe35a4b28a887aa73a70750` |
| `EquationGaugeReaders.lean` | `09fd14ec2a2c998b5a60592c42ded7c0b026c38615efa919cbf3044377b16f96` |
| `NativeTube.lean` | `7b4d3e7e0cc7826163695db100ab5a2917584b5474e989d989b61cbfe19ed3bd` |

I compared these with `ownedSourceHashes` in
`continuation-equation-continuity-830f/integration-20261211/pr134-prepared-candidate-acceptance.json`.
They match its approved source integration, which records zero source
mismatches, 57 unchanged owned roots and accepted proof head
`ce64be11f681e2d7f4a14d503af8c8fc723df174`. They are not certified merely
because a `.lean` file is present. The additional relative-tube/clock/
readout and generic-interface bindings are documented separately in
`native-continuity-source-bindings.json` by `external_reuse`.

## Fixed-K every-tail coverage

**Accept** retirement of `continuation-maps--breaking-coverage` on its
complete original contract. I independently checked its original statement
and prerequisites, the generic proper-ray statement and the exact native
preglue, coordinate and value-uniqueness interfaces.

For the forward implication, the original phase normalization gives
`R_n -> infinity` and `R_n - abs(a_n) -> 0`. The exact
`NativeBreakingPreglueCloseness` statement consumes the original smooth
readings at centres `a_n`, the unchanged central reading and total energy,
together with this scalar error. It already proves whole-square distance
to the preglue tends to zero; it requires neither adjusted-centre smooth
jets nor an unproved promotion of local convergence to uniform convergence.

`nearby_original_contract` supplies the state in the original region and
core, exact native map equality, and the full bounded-value estimate.
The original restored-zero readback and exact phase pullback put this
state in the same equation zero set and phase kernel.
`paperValueUniqueness` quantifies over arbitrary supplied retained frame
families for all nine paper constructors and consumes the original
correction data. Its unknown state requires small continuous values, so
the application does not assume the missing Sobolev-smallness conclusion.
Uniqueness identifies the original correction at `R_n`; their divergence
proves membership in every old physical tail.

For the converse, the generic proper-ray supplier remains Open. Its
original statement gives an injective gamma, exact strict old-tail images
and one pointwise old-time reader theta which tends to infinity at
infinity. Eventual membership in every old tail places the sequence on
gamma. Its unique gamma parameters eventually exceed each integer by the
exact tail-image equalities. These parameters, and hence their theta
values, diverge. The accepted physical jets and total-energy convergence
along that same cofinal sequence are exactly the original strip-level
limit. Arbitrary raw preimages need not diverge and are not used.

The recovered-index-one construction, full class addition, original
locally real native target, original escape/uniqueness suppliers, proper
ray and source gauges all remain. The full original coverage assumptions
and **both** phase-normalization conditional clauses must be forwarded
directly to `cylindrical-comparison--identify-end-complexes` when the two
intermediate rows are removed.

## Simultaneous substitution

These deductions are compatible with the two H coverage deductions. The
native-continuity arguments use the already required frame, inverse,
remainder and equation-continuity producers. They use no coverage,
compactification collar or boundary atlas. Coverage uses the original
topology and quantitative coordinates/uniqueness, with continuity only in
the forward raw-curve/proper-ray application. All replacements therefore
point to original prerequisite ancestors. Recursively substituting those
ancestors introduces no new mathematical supplier and no cycle.

## Further candidate checked and rejected

I also checked whether either H source-identification action could be
retired by the accepted generic projection-gauge construction.
`FramesProjectionProfiles.sourceGaugeFromFeatureJets` and
`MovingSourceGauge.nonempty_sourceGauge_ofMovingTrace` do produce the full
`ContinuousWeightedSourceGaugeFamily`, including all six bounded-function
coefficient profiles and the exact original planes. Their input, however,
is uniform convergence of the **full first feature jet**, which includes
first spatial derivatives of the transport matrix as well as derivatives
of the centre.

The original H neck-continuous-frame statements explicitly give preglue
maps, transport matrices and first jets of the straightened preglue core.
They do not explicitly identify those core jets with every derivative
slot of the full framed feature. Merely knowing that each spliced
transport is smooth does not establish bounded-function norm continuity
of its derivatives as the neck moves. That exact formula and estimate
would still need an adapter or an additional proof. The new common
nonlinear readout choice supplies no such derivative continuity.

Both H source-identification actions therefore remain Open. This is
compatible with the native-continuity deduction, which uses their
original gauge conclusions as existing prerequisites and needs only
zero-order continuity of the physical centre and transport in its final
readout step. `external_reuse` independently agreed with this rejection.
