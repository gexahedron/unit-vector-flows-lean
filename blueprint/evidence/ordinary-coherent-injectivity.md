# Ordinary coherent neck injectivity

## Owned action and current status

Session `da69` owns only `gluing-uniqueness`, the ordinary-stage neck-injectivity
action. The claim is published in `blueprint/coordination.md` at commit
`8caa488aae1e724a9285d077f83d4e8c52517569`. No other contributor's action or
implementation is claimed.

The source package now includes an application to the published ordinary
coherent-family producer at commit
`bdbf664a9277424ff3720dadd6349fb0d7652449`. Independent mathematical and
manuscript review of the phase equations, pair theorem, complete-carrier
theorem and literal producer attachment passed on 6 December 2026.
Strict compiler acceptance of the complete chain is pending.
**The blueprint action remains Open until that check succeeds.**

## Mathematical argument

Fix the original ordinary datum, original positive StageWeight, a matching pair
of nonstationary components, its retained frame family W, a correction family
over W, and the original physical two-phase slice. The same argument applies to
every stage, including the empty stage.

1. The existing all-stage exterior estimate bounds the difference between each
   literal corrected map and its original component on each entire exterior
   region. The actual correction norm tends to zero by the correction clause.
2. The generic finite-window separation theorem for a nonstationary strip
   localizes any translation identifying two sufficiently long glued maps. If
   their lengths are L and K and the translation is a, the relative component
   positions satisfy small bounds for L-K-a and L-K+a.
3. Each supplied original physical phase has a smooth, compactly supported
   observation kernel with its normalization unchanged. Differentiating a
   translation moves the derivative onto that kernel. Its normalized slope
   gives a unique small phase-zero shift in an open physical-map neighbourhood.
4. The exact pullback identities convert membership of the actual correction in
   the original two kernels into exact physical phase zeros at L and -L.
   Applying small-shift uniqueness to the two translated equal maps gives
   L-K-a = 0 and -(L-K+a) = 0, hence L = K and a = 0.
5. Quotient equality supplies an actual translation of the same maps. The
   complete finite carrier gives one common later neck. Existing all-stage
   recovery proves nonstationarity of those exact recoveries on a later ray.

Only the lower neck bound changes. No correction, inverse, frame, phase, tube
radius, weight, datum, chord, recovery or subsequence is reselected. Continuity
of the correction choices is not needed for this injectivity implication.

The optional calibrated quotient readout is the set-theoretic left inverse of
the proved injective ray. No global continuity or collar homeomorphism is
claimed for that readout.

## Producer attachment

The published `StageCoherentCorrectionFamily S C` supplies its literal
projection `K.toGeneral : StageCorrectionFamily P hw`, with the original
source threshold S and physical phase family C fixed as parameters.
`start_le_toGeneral_threshold` places the family on that original ray, and
`range_inverse_le_slice` places every actual inverse range in C's original
slice at the same neck. The projection preserves thresholds, inverses and
corrections by `rfl`.

`IsCorrection` already puts the correction in that inverse range. The new
`hasPhysicalSlices_of_inverse_range` lemmas derive the exact slice membership.
The packet consumer obtains finiteness of the complete carrier from
`finite_allStageBrokenConfigurations` at the same original packet, P, weight,
and regularity witness. No injectivity or calibrated readout is an input.

The new `NativeOrdinaryCoherentInjectivityApplication` consumes those exact
published fields. Its `hasPhysicalSlices` theorem derives the original slice
membership. Its `exists_recoveredQuotient_neck_injective` theorem requires
only the same original packet and ordinary regularity beyond the supplied K,
and returns one common later ray, nonstationarity of those exact recoveries,
and injectivity of the original native quotient for every member of the
complete carrier. No source threshold, phase family or correction family is
selected again. The old pointwise `allStageCorrectionFamily` is not identified
with K. The companion `exists_recoveredQuotient_neck_injective_above` permits any
prescribed lower neck, including a threshold selected by another application
of the same family. It restricts the identical native maps to the maximum of
the two lower bounds, making the node's threshold requirement explicit.
Strict checking of this application remains mandatory before closing
`gluing-uniqueness`.

## Implementation and audit scope

The package has ten implementation origins, including the unchanged generic
`JainFirst.Floer.StripFiniteWindowSeparation` prerequisite from PR #34. That
generic theorem retains its original ownership. The nine new origins are:

- `NativeOrdinaryCoherentPhaseEquations`
- `NativeOrdinaryPhasePositionPoint`
- `NativeOrdinaryPhasePositionKernel`
- `NativeOrdinaryPhasePosition`
- `NativeOrdinaryPhasePositionConvergence`
- `NativeOrdinaryTranslationAlignment`
- `NativeOrdinaryCoherentInjectivity`
- `NativeOrdinaryCoherentInjectivityFamily`
- `NativeOrdinaryCoherentInjectivityApplication`

All nine are under `JainFirst/Pairwise/`. The exhaustive audit
`NativeOrdinaryCoherentInjectivityAudit` imports every implementation publicly
and with `import all`, enumerates every actual originating declaration,
including private and generated declarations, and checks recursive axioms.
Its 35 explicitly required public heads comprise 32 theorems and three
definitions. The permitted axioms are `propext`, `Classical.choice`, and
`Quot.sound` only. Source inspection is not compiler acceptance.

## Paper correspondence

The relevant passage in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` begins
“Fix a nonstationary strip u whose translation class is isolated”, in the
discussion of `lem:isolated-forward-slice`. It constructs a normalized physical
phase using the original tubular inverse, transfers shift differentiation to
the smooth compactly supported kernel, and proves a unique small phase-zero
shift. The two-component argument here uses that construction twice, with the
original two gluing slices and the full-exterior alignment estimates.

The independent review found no mathematical manuscript correction necessary.
The old approximate blueprint line reference should be replaced by this
paragraph reference in any eventual evidence update. Frozen graph geometry,
node statements, status and dependency edges are unchanged at this stage.
