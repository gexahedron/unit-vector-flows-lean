# Independent original-contract review of the energy-convergence candidate

## Scope and source identity

This review concerns action
`continuation-maps--breaking-energy-convergence`, claimed in issue
[#194](https://github.com/gexahedron/unit-vector-flows-lean/issues/194), and the
candidate in PR
[#195](https://github.com/gexahedron/unit-vector-flows-lean/pull/195).
The original action record is preserved in
[original-action.json](original-action.json).

The publication coordinator reports the frozen proof commit as
[`e58a7372ba8207f6a18b2e17bbdec17e9fa917b8`](https://github.com/gexahedron/unit-vector-flows-lean/commit/e58a7372ba8207f6a18b2e17bbdec17e9fa917b8),
tree `5c714cdf626aec68afe45133048059dc20ad0f72`. The isolated local checkout's
Git HEAD remains the baseline
`a288d3696904c763b280d842895a7d1d955650ad`; publication used the repository
connector. This review therefore identifies the inspected working source
bytes by their SHA-256 values as well as by the reported publication commit.
An independent comparison of all 27 source/control entries in the evidence
helper's `PINNED` map found no mismatch with those local bytes.

The contribution manifest contains 19 implementation roots and one exhaustive
audit root: 20 roots requiring fresh compiler acceptance. **All 20 remain
compiler-unaccepted at this review checkpoint.** The statements below describe
the written source and mathematical argument; they are not claims about
successfully elaborated Lean types or kernel-checked proofs.

The reviewer authored the curvature, preglue, preglue-bound, and retained-family
helper sources. The final family contract and `Family.lean`/`Paper.lean`
consumers, and the quadratic correction comparison, were written by other
agents. This is an independent review of their integration and original
contract. The correction-side author separately reviewed the preglue argument.
That division is recorded in
[independent-review-checkpoint.md](independent-review-checkpoint.md).

## Exact final theorem interface

The final public source theorem is
`JainFirst.Unconditional.ContinuationEnergyConvergence.paperEnergyConvergence`
in
[Paper.lean](../../../JainFirst/Unconditional/ContinuationEnergyConvergence/Paper.lean).
Its written signature, with the original ambient section parameters retained,
is:

```lean
theorem paperEnergyConvergence (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperEnergyConvergence hQ W ordinaryAxes F aL δ problem T
```

The ambient section parameters are the same graph, incident-edge equivalences,
selected edge, radius and original radius bounds, endpoint axes/window,
`EndFamily`, `EndMembers hQ`, and cylindrical test window `W` used by the
existing `PaperContinuation` and `RetainedPaperFrames` definitions. This
signature does not add a corrected-energy limit, a preglue-energy limit,
an area identity, a compact-image witness, or a new regularity assumption.

`PaperEnergyConvergence` matches each of the nine original constructors. The
eight compact constructors require `∀ b, CompactEnergyConvergence (T b)`;
the moving constructor requires `∀ c, MovingEnergyConvergence (T c)`.
Each of these two contracts quantifies every negative and positive matched
pair in that supplied retained family.

The final theorem accepts **every supplied retained family `T`**. The separate
`retainedPaperEnergyConvergence` theorem specializes it to
`retainedPaperFrames ... hWeight.1.1.1.le problem`. Consequently, use of that
named original choice does not prevent applying the stronger theorem to a
later continuation-continuous refinement of the same original family types.

## Family-level theorem types and preservation of the original choices

The two integration theorems in
[Family.lean](../../../JainFirst/Unconditional/ContinuationEnergyConvergence/Family.lean)
are `negativeFamilyEnergyConvergence` and
`positiveFamilyEnergyConvergence`. For the negative theorem the supplied
objects are:

```lean
T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u
hδ : 0 < δ
hi : Isometry incl
hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ
hLevels : ContinuationChordEnds.LimitLevelsComplete
  K lower upper Pm Pp L₀m L₁m L₀p L₁p
hm : NegativeExactCollar K lower upper Pm L₀m L₁m
hp : PositiveExactCollar K lower upper Pp L₀p L₁p
```

Its conclusion is `NegativeFamilyEnergyConvergence T`. The positive theorem
has exactly the corresponding positive `T` and concludes
`PositiveFamilyEnergyConvergence T`; its other displayed hypotheses are the
same. The generic analytic types also require the original model and ambient
spaces to be finite dimensional, the manifold model to be boundaryless, the
target metric to be proper, and the feature/jet types to carry their original
finite-dimensional/proper norm structures. The compact and moving wrappers
discharge these geometric instances for the actual paper targets. Their
intermediate coordinate-space finite-dimensional assumptions are discharged
by the paper's actual stage/trine/cylindrical coordinate models; no such
assumption is added to `paperEnergyConvergence`.

The contract definitions in
[FamilyContract.lean](../../../JainFirst/Unconditional/ContinuationEnergyConvergence/FamilyContract.lean)
retain the following quantifier order:

1. Every real threshold `N` with the supplied proof `T.start ≤ N`.
2. Every positive correction-decay rate and every correction constant.
3. Every original state function
   `state : ∀ R (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4`.
4. The original full coordinate-region, zero-section, and exponential
   correction-norm clauses for those exact states and frames.
5. Every physical `RecoveredMap`, equation witness, and finite-energy witness
   for those exact literal tube maps.
6. Convergence of the energy of the corresponding `nativeRecovery` to
   `w.energy + u.toContinuation.energy`.

The conclusion is a limit on the complete real tail `Ici N`, with filter
`comap (fun R : Ici N ↦ (R : ℝ)) atTop`. It is not merely convergence on one
chosen sequence. `NeckLimit.lean` reduces this limit to convergence along
every cofinal sequence and then returns the full-tail conclusion, without
requiring continuity of the choice of states or frames in the neck length.

The original positive weight `δ` is passed to the source space, frames, rate
suppliers, and original correction norm without alteration. The proof does
not replace the weight by a smaller one. The pointwise state remains
`state (length n) (hNeck n)` during the sequential argument; the frames remain
`T.frames (length n) (hN.trans (hNeck n))`. No correction, phase, or endpoint
path is selected again. The energy comparison does not need to use the
one-phase-slice witness: it proves the same conclusion for all original
states satisfying the displayed stronger collection of analytic data, and
therefore applies to the originally selected one-phase states in particular.

The negative recovery has the original endpoints `input` and `y.val`; the
positive recovery has `y.val` and `output`. These agree with the original
preglue endpoint clauses. `u.toContinuation.energy` uses the ordinary
component's original datum and map; the conversion preserves its original
energy density.

## Constructor-by-constructor comparison

The following branches were checked against
`ContinuationBreakingFrames.RetainedPaperFrames` and the existing
`ContinuationFiniteEnergy.Paper` consumer. Every compact branch passes the
same original family member `b`, and the moving branch passes the same `c`.

| Original constructor | Retained geometry and endpoint data | Facts used by the candidate |
| --- | --- | --- |
| `ordinary Pm Pp s Kf` | Compact stage target; `Pm.data s`, `Pp.data s`; original stage charts and branes | `paperRateSuppliers`, `paperLimitLevelsComplete` for this constructor, and the exact negative/positive clauses of `Kf.family` |
| `compactPhysical i Kf` | Compact target; `Physical i` at both ends; original cylindrical compact charts | The same three original suppliers, with this constructor and the same `b` |
| `compactFinal i Kf` | Compact target; `originalFinalData ... i` at both ends; original `chordFinalLower` and final charts | The same original suppliers; fixed-collar adapters preserve the final lower label |
| `ordinaryToIncoming P s Kf` | `P.data s` to `Physical (s, false)`; original stage-support identification and incoming compact chart | Exact original negative and positive endpoint data, with no reordered incoming end |
| `incomingToOrdinary P s Kf` | `Physical (s, false)` to `P.data s`; the original reverse comparison | Exact original collars and complete chord levels for this reverse constructor |
| `selectedCompact pm pp i Kf` | `Q.data pm i` to `Q.data pp i`; both originally selected compact endpoint charts | The selected members `pm`, `pp` and their original endpoint suppliers remain fixed |
| `ordinaryToSelectedIncoming P s p Kf` | `P.data s` to `Q.data p (s, false)` | The original selected member `p`, original support identification, and original exact collars |
| `selectedIncomingToOrdinary P s p Kf` | `Q.data p (s, false)` to `P.data s` | The same selected member and the original reverse endpoint ordering |
| `selectedMoving s he p b forward Kf` | Original moving ambient target and direction `forward`; the same retained endpoint datum and original lower track | `paperLimitLevelsComplete` for the same `c`; `movingNegativeExactCollar` and `movingPositiveExactCollar` from the exact family clauses and the original lower-track collar facts |

The `selectedMoving` constructor retains the direction variable rather than
fixing it to one Boolean, so both original moving directions are included.
The negative/positive conjunction in each retained-family contract covers
both signs of breaking in every row.

## What is assumed and what is derived

The written proof uses the original weight, retained frame family, endpoint
rate/level facts, and exact collars. The family contract accepts the physical
recovery, equation, and finite-energy properties of the same corrected map,
as provided by the original preceding recovery actions. These are
integrability/smoothness/equation properties, not the desired energy limit.
The original coherent state supplies its existing exponential norm bound.

The principal analytic conclusions are derived internally:

| Derived fact | Source and reason |
| --- | --- |
| Unweighted longitudinal error tends to zero in squared integral | `WeightedL2`, `Readout`, and `VelocityL2`: positive original exponential weight, Hölder, and the fixed smooth physical readout |
| One compact physical carrier works before choosing neck lengths or states | `CompactImage`: the original compact feature set, fixed tube radius, actual readout, isometric inclusion, and proper original target |
| Original quadratic coefficients have one bound and one position modulus | `CoefficientCompact`: only the coefficient clock is compressed; exact end collars make this an equality |
| The literal preglue tame integral tends to the sum of component energies | `Preglue` and `PreglueEnergy`: original coordinate first-jet decay, actual chart/flow germs, exact exteriors, and the measured width-two transition |
| The preglue's longitudinal derivative belongs to `L²` | Existing `ContinuationFiniteEnergy.PreglueComponents` from the original end-rate and complete chord-level suppliers |
| The off-shell tame density is integrable and uniformly controls the reference squared integral | `PreglueBound`: an actual embedding normalizer is constructed, compact coefficient bounds give integrability, and compact tangent domination gives the lower energy comparison |
| Corrected energy minus original preglue tame energy tends to zero | `DensityComparison`, `EnergyComparison`, and `FramedEnergyComparison`: bilinear expansion, Cauchy–Schwarz, uniform coefficient continuity, and the actual derivative error |
| The original native recovery has the asserted energy limit | `Family`: add the derived preglue limit and the derived difference limit, then restore the complete real-neck filter |

For negative breaking, the transition is centred at `-R/2` and the ordinary
component is translated by `+R`. For positive breaking, the transition is
centred at `R/2` and that component is translated by `-R`. The two exact
exteriors exhaust the original component strips after those literal source
translations. The transition has measure two and quadratic density bounded
by a fixed constant times `exp (-rate * (R/2))^2`; its integral tends to zero.
The buffered chart germ covers the two seam points, so differentiating the
splice does not silently omit them.

The comparison uses
`tameDensity K q = ω(q_s, J_K q_s)` for the off-shell preglue. It equates this
with the actual `continuationDensity` only after using the original equation
for the corrected map or the original component solutions. In particular,
the preglue is never assumed to satisfy the continuation equation.

The auxiliary `Curvature.lean` theorem is separate from the final direct
analytic route. It derives convergence of the actual native curvature
integral from locally uniform central-map convergence and cylindrical finite
support. It is not used as an assumed energy convergence premise.

## Class-area limitation and manuscript convention

The cited absolute native class-area formula in
`HamiltonianImageContinuationClassArea.lean` requires fixed Lagrangian labels
and constant asymptotic chord paths. These hypotheses do not cover the full
original nine-constructor contract. In the moving comparison, replacing a
whole-strip moving-boundary calculation by a coefficient-class equality
would require an additional justified planar boundary contribution. The
candidate does not make that replacement. This limitation of the available
formal class-area route does not establish a counterexample to the manuscript
energy-limit statement.

The manuscript explicitly uses `ι_X ω = -dH`, whereas the native TauCeti
Hamiltonian convention is `ι_X ω = dH`. Thus raw end-term and curvature signs
must be read with `H_native = -H_paper`. Existing conversion theorems, including
`ContinuationStrip.energy_eq_of_area_limit_negativeHamiltonianConvention`
in `FixedHamiltonianContinuation.lean`, record this translation. The direct
tame-energy proof is unchanged by that convention translation. The auxiliary
curvature theorem uses the native convention. No manuscript statement was
found to require correction in this review.

## Reviewed source hashes and conclusion

The principal contract/integration source bytes reviewed here are:

| File | SHA-256 |
| --- | --- |
| `FamilyContract.lean` | `29bdccd6086a3b321bf04eccdad4869e72d01a46543251c2a6022751a2f04a5b` |
| `NeckLimit.lean` | `614bf26d6c203a4437812d79f7dc7653cc878185b18ff001ea0be9b7982f90ef` |
| `Family.lean` | `266735ba28d90deeb45853659396e66cbb003e31e217c43bf5cfdf800c8f17e0` |
| `RetainedFamilies.lean` | `8930ce81361abbd247f7bd4467cb7df3a8304f55d1d66be93dfc77e494ace441` |
| `Paper.lean` | `05bc58ad450b603390c4b614b7d421bceb5dff6ce2d5d4e17a66be2a82708d2b` |
| `PreglueEnergy.lean` | `329d1baee106e55c097b9772a8de4affc88082696fe0073e790d509546dd07cf` |
| `PreglueBound.lean` | `e4f44ba1bbcaee0715c2e4fef54efbafb9dfdae393a97292fff548be2c750c0c` |
| `FramedEnergyComparison.lean` | `adfb54f223a5ee70bce4de1776409c299e137c00e3902278f2571b2840b20204` |
| `Audit.lean` | `c97d1c43bc2a8d69f9f8161f23932f3d9366567a19d16e670e1d5eb2912b397c` |

**Conclusion:** the inspected candidate source mathematically passes this
original-contract review. Its final interface covers the original real-neck
energy limit for the same states, frames, weight, phase, endpoints, and all
nine constructors, without assuming the desired limit or adding a paper-level
compactness/class-area premise. This conclusion does not assert Lean
acceptance: all 19 implementation roots and the audit root remain
compiler-unaccepted, and successful fresh compiler output plus its exhaustive
actual-origin/type/recursive-axiom transcript still have to be reviewed.
