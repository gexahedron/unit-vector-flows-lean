# Disc recovery reductions and excluded candidates

## Scope and accounting

The audit baseline is `b8a70fa9593ce6608692b0c32701b776537c02a9`.
Its active `blueprint/milestones.json` contains 779 nodes: 615 proved,
155 Open, and 9 conditional. Counts in the historical catalogue are not active
counts. The separate lane 2653 owns disc nonstationarity and the disc collar
parameter limit; neither is included in the reductions below.

This review finds three additional unnecessary Open actions. Each is a direct
consequence of retained hypotheses and accepted theorems about exactly the
selected `W` and correction family `C`. Retire their node records and replace
their consumers' dependencies by the indicated existing inputs. Do not mark an
unbuilt Lean declaration as proved, change witnesses, or introduce a new action.

| Retired Open action | Replacement inputs | Open actions removed | New actions |
| --- | --- | ---: | ---: |
| `collar-coverage--disc-class-addition` | Genuine smoothing, then the accepted class-neighbourhood theorems in `local-index-gluing--disc-face-index` | 1 | 0 |
| `collar-coverage--disc-native-continuity` | `face-pregluing--disc-coherent-corrections`, `face-pregluing--disc-scale-continuous-frames` | 1 | 0 |
| `collar-coverage--disc-recovery-smoothing` | `face-pregluing--disc-corrections`, `face-pregluing--disc-coherent-corrections`, `face-pregluing--disc-centre-residual`, `nonlinear-estimates--disc-value-control`, `nonlinear-estimates--disc-uniform-frames` | 1 | 0 |

After recursively substituting the third row into the first, the class action
depends directly on the third row's inputs and the accepted class theorem.
The net reduction attributable to these rows is **3 Open actions, 0 new
actions**. Applied alone to this baseline, the Open count is 155 to 152.
Combining independent changes requires computing the final active graph again.

The `external_reuse` reviewer independently accepted all three reductions after
checking the source types, retained witnesses, domains, and endpoint conditions.
No new Lean compilation or axiom audit is claimed here: the statements used
are accepted existing declarations, with source hashes checked below.

## 1. The disc class is already determined by the accepted neighbourhood theorem

`JainFirst/Unconditional/DiscClassSurgery/Ordinary.lean` contains:

- `JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryLowerSmoothing_class_nhd`;
- `JainFirst.Unconditional.DiscClassSurgery.exists_ordinaryUpperSmoothing_class_nhd`.

They cover every ordinary stage, including the empty stage, and both sides of
the original fibre evaluation. For the original face representative, full
chord, node, and positive scale, they provide positive thresholds `epsilon_1`
and `r` such that **every** native strip within uniform distance `r` of that
same `ordinaryPreglue` has class

```
(chordStationaryStrip (P.data s) z).polygonClass
  + PolygonClass.disc (stripLabels G.vertexConstraint (edgeStage s)) side a.1.val.
```

`JainFirst/Unconditional/DiscClassSurgery/Trine.lean` contains
`exists_trineSmoothing_class_nhd` and
`exists_trineSmoothing_closedClass_nhd`. They supply the same conclusion for
the original local trine datum and both sides, with the original
`trineFibrePreglue` and `(trineNativeBoundaryClosedClass side b.1.val).val`.
The stationary summand is zero by
`chordStationaryStrip_polygonClass_zero`.

The genuine smoothing conclusion supplies, for this `r`, a positive scale
threshold `epsilon_r`. Restrict the existing family to the minimum of
`epsilon_C`, `epsilon_1`, and `epsilon_r`. Take a finite minimum over the
complete face carrier to obtain the old action's common threshold. For an
empty carrier, use `epsilon_C`. These restrictions retain the original
corrections, disc representatives, nodes, signed boundary-labelled classes,
and actual maps. No new geometric attachment or class comparison is needed.

At the baseline, the sole direct consumer of the retired action is
`collar-coverage--disc-nonstationarity`. Substitute the existing inputs there;
if that consumer has been independently retired, propagate the same inputs to
its surviving consumers. Do not reintroduce the nonstationarity action.

The class-neighbourhood declarations are already included in the accepted
`local-index-gluing--disc-face-index` evidence, together with the original
class and smoothing modules. The record includes strict builds, 81 public
declaration standard-three guards (48 class and 33 smoothing), and the
independent compiled referee `blueprint/evidence/disc-face-index-referee.md`.
The current source hashes match `discFaceSmoothingIndex.sourceSha256` in
`blueprint/atomic/manifest.json`:

| Source | SHA-256 |
| --- | --- |
| `DiscClassSurgery/Ordinary.lean` | `e71ae1962d0ebfd66fb32a2cc83be6eb7a4d48032cde6adfd444870f9b38bf2d` |
| `DiscClassSurgery/Trine.lean` | `c8e35408bad3b31811b7b3351d6e490593dccaa25fb17abcc8f37c7c29b6fa05` |

## 2. Continuity is an existing readout of the retained source identifications

In `JainFirst/Unconditional/DiscScaleFrames/LocalChart.lean`,
`JainFirst.Unconditional.DiscScaleFrames.DiscScaleFrameFamily.map_continuous`
has exactly the required compactified target:

```lean
theorem map_continuous {K : Type} [TopologicalSpace K]
    (parameter : K → D.gauge.neighborhood) (hParameter : Continuous parameter)
    (v : K → X₀) (hv : Continuous v)
    (hRegion : ∀ k, D.source (parameter k) (v k) ∈ (Q (parameter k).val).region) :
    Continuous (fun k ↦ (Q (parameter k).val).map (D.source (parameter k) (v k)))
```

The output is the original `C(ChordInterval × ChordInterval, M)`, so its
continuity is precisely the old action's compact-open continuity, equivalently
uniform continuity of the parameterized maps on the compact square.

`DiscScaleFrames/Main.lean` provides `ordinaryFrames`, `trineFrames`, and
`original_disc_scale_frames` for the same retained `W`, original ordinary
stages (including the empty stage), trine datum, carriers, nodes, and positive
scales. The lemmas `ordinaryFrames_source_eq` and `trineFrames_source_eq`
identify their source maps with the retained local source identifications.

The still-Open coherent correction action explicitly supplies continuity of
the single selected `x_epsilon` under those identifications. On a frame
neighbourhood of any positive scale, take

```
v_epsilon = (D.source epsilon).symm x_epsilon.
```

The hypothesis `hv` is exactly that retained continuity. The closed ball is
inside the coordinate region by the same coherent correction contract, hence
`hRegion`. Applying `map_continuous` returns the literal tube maps, with no
change in source norm or choice of family. The local conclusions give
continuity throughout `(0, epsilon_C]`; at `epsilon_C` use the relative
topology. There is no assertion of a frame equivalence uniform at scale zero.
Native strip assembly, where needed to type subsequent constructions, remains
a dependency through its surviving action.

Thus replace the retired continuity action by
`face-pregluing--disc-coherent-corrections` and
`face-pregluing--disc-scale-continuous-frames`. Its old separate dependence on
the value bound is unnecessary for this exact theorem.

The accepted record `discScaleFramesAccepted31c2` in
`blueprint/evidence/complete-source-audit.json` identifies source commit
`7c5437510c8e23d97f8fcff31157587dfa9e7c5c`, integration
`8d7c92793c2cdb32e3654ae0fea3f22507e66087`, CI run `48146402132` attempt 1,
and source-preserving merge `c920366c05d0904ac995f808b89d850b30dac08b`.
Its acceptance evidence contains 16 fresh owned strict roots and exhaustive
15-origin, 397-declaration (152 private), 120-public-head auditing.
`map_continuous` is an enforced public head in `DiscScaleFrames/Audit.lean`.

| Source | SHA-256 |
| --- | --- |
| `DiscScaleFrames/LocalChart.lean` | `430e71aa47d314289fbe53fb8092be80dab9f7b728e9bb628ce237331fe43757` |
| `DiscScaleFrames/Main.lean` | `f4c2237029d5e627726b543a29944dadd43f6c6b8f8c75cc214ccdccdb35ba1a` |
| `DiscScaleFrames/Audit.lean` | `95c6058a3efa7e29ad73b6b0e71e85c92b73dbef09123e42f5013ebeed803240` |

## 3. Uniform physical fibre bounds already turn small corrections into smoothings

The old smoothing action says the unprovided step is passage from the small
sup norm of the tube coordinate to small sup distance of the tube map. The
proved uniform-frames action already supplies exactly that comparison, for
the actual tube of `W`, uniformly at every positive scale.

`JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean`
defines `RetainedJointOriginalUniformFrames W` with a common positive
`radius`, positive `bound`, `radius < W.radius`, and fields

```lean
ordinaryInverse : OrdinaryPhysicalFibreInverseAt W radius bound
trineInverse : ∀ j : TTag, W.TrinePhysicalFibreDifferenceBound j radius bound
```

Although the names mention inverses, these predicates include **both** the
forward and reverse physical ambient fibre difference bounds on the common
ball. For the forward estimate, every point of the original closed strip and
every fibre pair `v,w` in this ball satisfy

```
norm (iota (Q.tube.tube (z,w)) - iota (Q.tube.tube (z,v)))
  <= B * norm (w-v).
```

For the ordinary datum the concrete theorem
`RetainedJointOriginalDiscW.exists_ordinary_fixed_tube_biLipschitz_below`
in `RetainedJointOriginalDiscWOrdinaryUniformInverse.lean` fixes its constants
before every stage, face, node, and positive scale, and proves the comparison
for the original midpoint physical tubes. For the trine datum the
`nonlinearInverse` field of `CompletedTrineFaceWUniformPacket` supplies the
same actual-tube comparison, assembled into the joint field above.

Take `v=0` and `w=readValue(x_epsilon)(z)`. The accepted uniform physical value
bound, in the same measured source norm, and the retained correction estimate
give

```
dist (g_epsilon(z), preglue_epsilon(z))
  <= B * norm (readValue(x_epsilon)(z))
  <= B * C_value * norm (x_epsilon)
  <= 2 * B * C_value * M * norm (F_epsilon(0)).
```

The centre-residual theorem gives an envelope proportional to
`exp(delta * (abs(node)+1/4)) * sqrt(epsilon)`. This tends to zero for each
fixed node. The same estimate first ensures
`C_value * norm(x_epsilon) < radius`, so the fibre bound's ball hypothesis
holds, and then makes the displayed distance less than any specified `r>0`.
All statements concern the already selected family for
`0 < epsilon <= epsilon_C`; decrease the threshold below `epsilon_C`.
There is no assertion uniform over all unbounded node values. The finite
node assignment is fixed before scale selection, and a finite minimum gives
the common carrier threshold when a subsequent consumer requires it.

The physical map identification is exact, not an unproved coordinate change:

- `ConformalRetainedDiscSection.map_centre` in
  `RetainedNativeDiscMeasuredData.lean` identifies the zero correction map with
  the original published preglue.
- `SpatialStripTube.stripMap_eq_tube`, the retained section's `map_eq`, and
  the source equivalence identify the actual physical correction readout.
- `sphereProductInclusion_isometry` in
  `JainFirst/GraphNativeStripConcentration.lean` and
  `trineSpatialInclusion_isometry` in
  `JainFirst/Pairwise/TrineHeightSelectedProfiles.lean` identify the ambient
  estimate with the original native metric.
- `ConformalRetainedDiscSection.map_ends` gives both full compactified ends as
  the original chord for every correction. The preglue has those same ends,
  so their distance there is zero. The finite strip and these ends cover the
  compactified square. The bound is consequently a uniform bound on that
  entire square.

The retained `face-pregluing--disc-corrections` action still supplies native
strip membership, including regularity, the original equation and energy.
No smoothness theorem is inferred merely from a norm bound. With that input,
the result is exactly `IsOrdinaryDiscFaceSmoothing` or
`IsTrineDiscFaceSmoothing`, on the original face and preglue.

The replacement inputs are the native correction action, coherent correction
action, centre-residual action, uniform value action, and uniform-frames
action, exactly as listed in the accounting table.

| Accepted source | SHA-256 | Evidence |
| --- | --- | --- |
| `RetainedJointOriginalDiscWUniformFrames.lean` | `e7a500562baeab5ff28d240abc9ac40d10d9b777c12a3bf6852203e2e072b76f` | `joint-original-disc-uniform-frames.json`, verified source `86e8c7335d362713da2f0c5b4af56cac511abdc0` |
| `RetainedJointOriginalDiscWMeasuredValueControl.lean` | `c2241cbd80a4b8b9006f12b8a57100dbacc0dc9beaeebabcd1c0bdb8a6baf13f` | `joint-original-disc-measured-value-control.json`, verified source `b5a05c1c8da45a0f73ac5069be4b417481fc4b6f` |
| `RetainedJointOriginalDiscWMeasuredCentreProfile.lean` | `951316f2ccade7e70fde9624aaeaa256cc9e367390f3c506a66c19a157fb404e` | `joint-original-disc-centre-residual.json`, verified source `0880e04ad7df880fbfcac550f0da1f3c88919b55` |

The named value theorem is
`RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound`.
The named centre theorem is
`RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile`.
All paths in this table are under `JainFirst/Unconditional/DiscNonlinear/`;
the evidence files are under `blueprint/evidence/`.

## 4. Further candidates resolved in the subsequent supplementary reviews

### Vertex covariance

The exact finite-height matrix vanishing theorems
`nativeHeightFiniteMatrix_eq_zero` and
`nativeHeightFinite_count_eq_zero` already handle the actual symmetric
height matrix and its full finite fibres, conditional on the displayed parity
and coefficient covariance assumptions. The generic circulation source gives
`GenericCirculation.exists_vertex_involution` on the actual generic
coefficient field: the automorphism fixes the distinguished coefficient and
exchanges the other two. The initial review conservatively withheld a
retirement until the exact inverse-coefficient specialization was checked.
The subsequent `vertex-and-base-specialization-review.md` supplies that
check: `Units.ext`, the three values of `Equiv.swap 1 2`, and `map_inv` for
the existing unit homomorphism are the exact required application. Independent
review accepted retirement of `vertex-model`, retaining the same selected
datum, full carriers, weights, and conditional square-zero premise.
That subsequent retirement is outside this initial three-action subtotal.

### Empty-stage zero and native strip assembly

`GraphCoefficients.nativeBaseCounts_matrixOver_zero` proves the product-matrix
zero formula for native base counts. The initial review withheld the
canonical-count identification. The subsequent
`vertex-and-base-specialization-review.md` verifies the constructors have
identical data and exponents, differing at most by subsingleton finite
instances; the existing compiled ordinary-stage referee already checks their
equality by `rfl`. Independent review accepted retirement of `joint--base-zero`.
That subsequent retirement is outside this initial three-action subtotal.

The local trine action
`RetainedJointOriginalDiscW.actual_trine_measured_zero_exists_strip` constructs
a native `Strip` with precisely the measured map. A matching ordinary-stage
assembly uses existing smoothness, physical equation, energy, full ends, and
original boundary clauses. The subsequent supplementary audit
`native-assembly-and-square-zero-review.md` checks the exact compactified-side
extension and native constructor, with independent acceptance. It retires
that assembly action separately and propagates its actual prerequisites
through the three readouts above. The three-action subtotal in this initial
review does not count that subsequent retirement.

No change is justified here to the remaining actual regularity, normalized
slice, full-building convergence, rescaling, collar coverage, injectivity,
or native-end acceptance constructions. Their selected witnesses and full
contracts remain intact.
