# Native strip assembly and square-zero consequences

## Review scope

This is the supplementary source and original-contract audit at baseline
`b8a70fa9593ce6608692b0c32701b776537c02a9`. It concerns three further
retirements, separate from the three accepted disc readouts in
`ordinary-class-vertex-review.md` and the separate lane 2653. No Lean source
or active graph has been edited by this reviewer. The `external_reuse`
reviewer independently accepted all three after reading the exact sources,
checking the original labels and full endpoints, and confirming the unchanged
conditional square-zero premise. The integration record determines the
final combined graph count.

| Retired action | Existing replacement inputs | Net reduction |
| --- | --- | ---: |
| `face-pregluing--disc-corrections` | The same retained face sections, coherent zeros, smooth recovery, original physical equation, original finite energy | 1 Open |
| `pair-square` | `pair-square--curved-identity`, `pair-square--same-family-potential-cancellation` | 1 Open |
| `pair-square--local-height-zero` | `pair-square--local-height-curvature` and all existing local-potential/compatible-coefficient inputs of the retired action | 1 Open |

No new mathematical construction or independent lemma is required by these
three implications. In particular, geometric curved boundary identities,
coherent correction existence, and actual ordinary closed-strip regularity
remain required Open actions. Existing conditional equation, energy, and
vertex-cancellation results keep their conditional statuses and premises.
The net reduction attributable to these rows is **3 Open actions, 0 new
actions**. Together with the three accepted disc readouts in the earlier
review, this lane contributes six additional retirements; other lanes and
the final integration count are deliberately not included in that subtotal.

## 1. Native disc correction assembly

The original action asks for a coherent family of native strips correcting
the same marked disc preglues. Its evidence already says that the coherent
correction, smooth-recovery, original-equation, and finite-energy inputs
assemble the literal tube maps of one retained `W` and `C`.

`JainFirst/Floer/StripCore.lean` defines `Floer.Strip` by exactly eight fields:

| Field | Source for the same selected correction |
| --- | --- |
| `map` | `ConformalRetainedDiscSection.map d : C(ChordInterval × ChordInterval, M)` |
| `atOutput` | First component of `ConformalRetainedDiscSection.map_ends d t` |
| `atInput` | Second component of that same full-end theorem |
| `atLower` | `map_original_boundary`, original support identity, continuity and closedness |
| `atUpper` | The same theorem at the other original side, with the same extension |
| `smooth` | Unchanged `face-pregluing--disc-coherent-smooth-recovery` |
| `equation` | Existing conditional `face-pregluing--disc-coherent-physical-equation` |
| `finiteEnergy` | Existing conditional `face-pregluing--disc-coherent-finite-energy` |

The source `JainFirst/Unconditional/DiscNonlinear/RetainedNativeDiscMeasuredData.lean`
defines the literal map by

```lean
def map (b : Xε) : C(Sq, M) :=
  Q.native.chart.map (Q.sourceEquiv.symm b)
```

Its theorem `map_ends` states the entire original chord path at both infinite
ends, for every `b` and every `t : ChordInterval`. Its theorem
`map_original_boundary` retains each original physical brane for every
regional `b` and real longitudinal parameter. The first two conjuncts of
`Q.native.realized` identify those brane supports with the original `L₀,L₁`;
this uses no replacement of the boundary data.

### The compactified side extension has no new geometric premise

For a fixed side and state, let `K` be the set of compactified longitudinal
parameters where the map lies in its original boundary label. Then `K` is
closed: the original label is closed and the compactified map is continuous.
The existing real-side theorem puts `range stripParameter` inside `K`.
The already checked
`JainFirst.Native.Slice.Block.denseRange_stripParameter`, followed by
`closure_minimal`, proves `K = univ`. The argument is exactly the one already
compiled in the local-S theorem
`actual_trine_measured_zero_regular` in
`CompletedTrineFaceWMeasuredZeroRegularity.lean` (the local proof `hLabel`).

The required original labels are closed without an extra analytic action:

- For ordinary data, `Floer.V4.isClosed_vertexConstraint` in
  `JainFirst/Floer/V4/Cards/Generators.lean` and
  `JainFirst.Unconditional.NativeStripConvergence.isClosed_edgeStage` in
  `JainFirst/Unconditional/NativeStripConvergence/Carriers.lean` apply to
  every stage, including the empty stage. The latter is also explicitly
  guarded in `NativeStripConvergence/AuditFace.lean`.
- For the local trine datum, `trineArcBrane_isCompact` gives closedness of
  both original branes. The completed local-S theorem already performs this
  exact extension to both corners.

Alternatively the existing full-end values supply the corner conditions
directly. The density argument avoids choosing an inverse strip parameter
and works for the literal original compactified topology.

### The remaining inputs have exact matching types

`DiscPhysicalEquation/Consumer.lean` provides
`original_ordinary_correction_maps_equation` and
`original_trine_correction_maps_equation` for the supplied states at every
`0 < epsilon <= epsilon_C`, every original face, and all ordinary stages
including the empty stage. No native strip or energy is assumed. The residual
is definitionally the same expression as `Strip.equation`.

`DiscFiniteEnergy/Consumer.lean` provides `ordinaryFamily_finiteEnergy` and
`trineFamily_finiteEnergy`. The ordinary theorem consumes those same states,
region facts, closed-strip smoothness, and original equation. Its output is
integrability of the original `stripDensity`. The trine theorem consumes the
same regional measured zeros. Neither result substitutes a new map, selects a
new family, nor changes the scale range.

Consequently one applies the existing constructor `Floer.Strip.mk` at each
state. The resulting strip's map is definitionally `Q.map d`. This is a
pointwise record definition over the already selected family, with no new
choice of zero, scale, node, weight, frame, disc, or native representative.
The family coherence stays exactly that supplied by `C`. Any previously
proved continuity readout remains continuity of these identical maps.

For local-S there is even an exact pre-existing assembled theorem:
`RetainedJointOriginalDiscW.actual_trine_measured_zero_exists_strip` in
`CompletedTrineFaceWMeasuredZeroStrip.lean`, which gives
`∃ u : Strip (F.data aL) x x, u.map = Q.map d`. The ordinary case is only the
same `Strip.mk` constructor using its retained exact inputs; the missing
ordinary regularity is still the separate Open smooth-recovery action.

### Graph substitution

Replace every use of `face-pregluing--disc-corrections` by:

1. `nonlinear-estimates--disc-face-sections`;
2. `face-pregluing--disc-coherent-corrections`;
3. `face-pregluing--disc-coherent-smooth-recovery`;
4. `face-pregluing--disc-coherent-physical-equation`;
5. `face-pregluing--disc-coherent-finite-energy`.

At the baseline its direct consumers are
`collar-coverage--disc-recovery-smoothing`,
`collar-coverage--disc-native-continuity`, and
`collar-coverage--disc-injectivity`. The first two are themselves being
retired; recursively propagate the replacement to their surviving consumers.
Do not delete the uniform inverse or coherent correction existence actions.
They remain in the dependency closure of `C`.

## 2. Ordinary square zero is direct substitution in the retained curved identity

The original `pair-square--curved-identity` action requires the original
finite matrix of the same selected datum and the same coefficient units to
satisfy

```
D_s^2 = (m_0(L_vertex) + m_0(L_stage(s))) id.
```

The exact full-potential sum is already zero by
`JainFirst.Pairwise.OrdinaryNativePotentials.boundaryPotentials_generic_cancel`
in `JainFirst/Pairwise/GraphOrdinaryDiscPotential.lean`. It quantifies over
every original `OrdinaryStageFamily P`, all stages including the protected
base, every lower and upper boundary point, and the unchanged
`GenericCirculation.circulation G hb`. It uses the actual structures frozen
at times zero and one, original `unitBranes`, and original
`mixedStageDiscMaslov`. Its conclusion is equality of the sum of those two
existing `discPotential` values to zero.

Substitution and `zero_smul` (or `zero_mul` for scalar matrix notation) give
the exact same native matrix square zero. If the curved formula is recorded
entrywise at endpoint-dependent boundary points, the theorem quantifies over
all such points, and the same rewrite is applied entrywise. No matrix
equivalence, cap choice, class transport, count comparison, or new geometric
theorem is needed.

The curved identity remains Open and supplies the geometric work. The
potential theorem alone is not being asserted to imply square zero. The
finite endpoint's `hSquare` is still required and is obtained from these
exact two inputs at the application site.

Replace `pair-square` by its existing two prerequisites
`pair-square--curved-identity` and
`pair-square--same-family-potential-cancellation` in the two original direct
consumers `cylindrical-comparison` and `target`. There is no `conditionalOn`
pointer to this action at the baseline.

The current source SHA-256 is
`142028fe1d66fcef33aed0859ddc107068669de5cb4102ad7d992a4dec0eb3b1`, matching
`blueprint/evidence/graph-ordinary-disc-potential.json`. That acceptance
records two fresh strict roots, one implementation origin, 34 declarations
(10 private), 15 exported heads, and only the standard three recursive axioms.

## 3. Local square zero and the unchanged conditional vertex premise

`pair-square--local-height-curvature` requires the analogous curved identity
for the same selected symmetric height datum `S`, complete four-chord matrix,
native boundary potentials, and original coefficients.

The exact sum-zero theorem is
`JainFirst.Pairwise.NativeHeightTrine.selectedBoundaryPotentials_inverse_cancel`
in `JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean`. It retains
the same `F.data a`, full native boundary branes over their common original
background, original genuine determinant indices
`trineNativeBoundaryMaslov`, and the coefficient units
`lambda_i = (f_i)⁻¹`. Its only coefficient condition is the already available
characteristic-two field and `sum_i (f_i : K) = 0`. At a graph vertex this is
the existing actual generic circulation vertex sum, not a new coefficient
selection. The theorem explicitly discharges the inverse convention using
`Units.val_inv_eq_inv_val` and `inv_inv`.

Once again substitution of that proved potential equality in the retained
actual curved identity is exactly square zero for the same complete matrix.
Under the proved potential equality, the two statements are equivalent:
`D² = (m₀_lower + m₀_upper) id` if and only if `D² = 0`. This is equality
rewriting, not a new analytic premise or a change of matrix.

The sole direct consumer at baseline is the conditional action `vertex-zero`.
Replace its dependency on `pair-square--local-height-zero` by all existing
prerequisites of that retired action:

1. `pair-square--local-height-curvature`;
2. `varying-vertex-data--round-time-boundary`;
3. `trine-potential`;
4. `torus-potential`;
5. `weights--characteristic-two`;
6. `weights--cubic-sum`;
7. `native-hemisphere-weight-calibration`;
8. `round-disc-counts--native-height-torus-transport`.

For its `conditionalOn` record, retain the original hypothesis text exactly:

> Square zero for the very same selected height datum, complete native matrix and coefficients.

Retarget only its node pointer to `pair-square--local-height-curvature`, with
the above proved potential prerequisites also in `needs`. This pointer then
tracks the remaining Open producer of the original square-zero hypothesis,
whose implication is the exact rewrite proved above. Keep the node's status
conditional. The native vertex theorem still takes precisely its original
`hSquare`; no premise is removed or silently promoted.

The current boundary-potential source SHA-256 is
`46e284208e2c03e83986d49176cf1e5592f4061a86f17f25d3c8a5b40054867b`, matching
`blueprint/evidence/native-height-trine.json`. That acceptance records five
fresh strict roots, four implementation origins, 86 declarations (10 private),
59 exported heads, and only the standard three recursive axioms.

## Explicit limits

These are eliminations of redundant applications and record assembly. They
do not prove any still-Open curved identity, coherent zero construction,
regularity theorem, native collar, coefficient covariance adapter, or
finite-endpoint construction. No new Lean theorem is claimed compiled.
The two later retirements `vertex-model` and `joint--base-zero` are reviewed
and independently accepted in `vertex-and-base-specialization-review.md`.
They are outside this supplement's three-action subtotal; their exact
specializations preserve the conditional square-zero premise documented here.
