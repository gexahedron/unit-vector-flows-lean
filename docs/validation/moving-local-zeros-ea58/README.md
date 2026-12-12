# Native zero charts for the moving homotopy

[Source 014bcd4c6](https://github.com/gexahedron/unit-vector-flows-lean/commit/014bcd4c60f49f86fea3846f2d9c90510a7b9f4d) in [PR #359](https://github.com/gexahedron/unit-vector-flows-lean/pull/359) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/ae5c9b3795503c461bbf1b486b9f0351b51d4477/blueprint/index.html#continuation-analysis--parameter-local-zeros) `continuation-analysis--parameter-local-zeros`.

## Which section and which topology

Fix a graph, incident labels, stage, distinguished edge and direction. Keep the buffered window, the compact and cylindrical members, both ordered continuation families and their parameters, and the common positive weight δ. Take two full Hamiltonian chords of the same selected member. At a native solution u with parameters p₀ = (τ₀,c₀), use the [chosen joint section](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingJointSection.lean#L204). Here c₀ contains both Hilbert parameters. The choice at τ₀ = 0 is the prescribed one from the regular member.

[moving_joint_local_zeros](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingLocalZeros.lean) works for every such choice P. It uses P.reference, P.sectionMap, the derivative of this map and P.stateFredholm. The actual lower track is the planar motion at compactClock. The upper embedding stays fixed. The native topology is the subspace topology from the parameters times continuous maps of the full compactified square. The chart sends (x,q) to (q,m), where m is the physical map of x with the moving gauge at q.1. No translation quotient occurs.

## From native strips to weighted zeros

The [joint continuity proof](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingContinuity.lean) uses a common pair of tails near each finite neck. Thus the clock is continuous even at the compactified ends. Pulling back a nearby strip by its own clock gives the two original fixed supports. The gauge is the identity on those tails. Hence the difference of the two straightened ambient maps has the decay of the original full end jets. The existing rate bounds apply to every candidate with these chords, at its own parameter.

[Coverage](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingJointCoverage.lean#L80) chooses a jointly open neighbourhood before the candidate. The compact tube and raw weighted tube of P.reference recover a core coordinate with arbitrarily small bounded value and the exact physical map. The original equation then implies vanishing of the supplied section.

## From weighted zeros to native strips

The weak equation of P.sectionMap gives interior smoothness in the actual coefficients. At the two strip edges use [the moving lower graph and the fixed upper embedding](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingJointTrack.lean). The lower graph has the original Lagrangian slices, for either order and all necks. Smoothness up to both edges gives smooth coordinates after inverse transport to the fixed tube. The resulting state belongs to the original core, where the residual is the literal equation.

[Finite energy](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingJointNative.lean) follows by bounding the longitudinal derivative in the reference chart using u. A change of neck supported in a bounded longitudinal interval preserves its square integrability. The actual structure agrees with its bounded-length restriction, giving the density estimate at the candidate parameter. Both full chords, both boundary conditions and the physical map are preserved.

## Why the inverse is continuous

A separate presentation of the coefficients on this very tube gives the same residual on the dense smooth core for every nearby parameter. [Continuity extends this equality](../../../JainFirst/Pairwise/NativeRelativeContinuationSectionMovingJointFactor.lean) to the region. Equality near the centre identifies its state derivative with P.stateDerivative. The local value factorization, closed range and finite kernel now apply to that operator. The continuous inverse readout first undoes the varying clock, then takes the bounded value in the raw tube. This proves inverse continuity on the zeros without assuming a weighted norm estimate from uniform convergence alone.

[The original chart](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingLocalZeros.lean) has an open native domain containing the supplied solution. Apply [restrictTime](../../../JainFirst/Unconditional/RelativeHomotopyChartCover/NativeTransitions.lean#L61) with [0,∞) to retain the boundary. Apply [overlap](../../../JainFirst/Unconditional/RelativeHomotopyChartCover/NativeTransitions.lean#L72) with any common subset of the native carrier, in particular the permitted parameter ball over nonnegative necks. The transition fixes the complete native point even when the two charts use different state spaces. This gives local charts and their transitions, without a continuous global selection of sections.

## Application at zero neck

The [independent identity review](../relative-identity-aa86/v14-mathematical-review/mathematical-review.md) left the native realization of the adopted section outstanding. At τ₀ = 0, [exists_movingJointSection](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingJointSection.lean#L204) takes the original retainedMovingSection_at_regularMember. Its identity theorem gives surjectivity of the state derivative of that section at (0,p₀). Apply moving_original_zero_chart to this P itself. It requires the already selected two rate certificates and positivity of δ. Restrict its time coordinate to [0,∞). Thus the regularity assertion concerns the derivative at the actual boundary solution, with the original full chord paths and the same weight. There is no restriction on c₀ at this step.

## Application at positive neck

The [independent universal derivative review](../relative-universal-f0de/independent-contract-review.md) and its [two outstanding premises](../relative-universal-f0de/README.md#remaining-attachments-and-blueprint-application) concern the literal coefficient section. [The geometric Fredholm argument](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingAttachment.lean#L312-L354) fixes c₀, proves Fredholmness in the state and real neck, and applies section_onto_of_geometricFredholm to the very same coefficient packet. The positive branch of exists_movingJointSection retains this section and the conclusion for its full derivative. For τ₀ > 0, apply moving_original_zero_chart to that P. Its map in the original coordinates uses the same moving gauge, domain, completion and target. This verifies the remaining native chart premise for each such solution.

These applications have separate statements and evidence entries. Their prior proofs and original audits are unchanged.

## Verification

Native run `1797076864382664000` checked 14 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingLocalZerosAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 460 declarations, including 404 private ones, and checks 29 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48971750645, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48971750645/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base ae5c9b3795503c461bbf1b486b9f0351b51d4477 \
  --contribution ci/lean/contributions/moving-local-zeros-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
