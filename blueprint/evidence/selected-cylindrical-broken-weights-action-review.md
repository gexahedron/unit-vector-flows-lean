# Prescribed broken weights: action review and boundary handoff

## Source and verification boundary

Initial source/action review: `cd16bedc82c6adc1566bede64e8e80ce9182d708`.
Final accepted proof source: `9f7d01f222d062c9c1b00f3b84a7e595852b970e`.
The intervening namespace, dependent-elimination, finite-sum, private-unfolding
and notation-precedence repairs preserve the intended mathematical statements
and add no hypotheses. The final source and repairs received separate reviews.

Verification status: **complete strict acceptance**. All nine owned sources
passed fresh warning-as-error compilation in
[run 47800117891](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47800117891).
The exhaustive audits cover all six implementation origins and 43 required
public heads, with only the three standard recursive axioms. The
[acceptance packet](selected-cylindrical-broken-weights.json) records the
independent source/configuration/import/output review and the root's separate
executed-workflow and original-action/manuscript review. Final integration
is also subject to unchanged imported-source and peer-preservation postflight.

Review author: subagent `/root/open_action_audit`. I implemented the new
`NativeCylindricalSelectedBrokenWeightsCuts.lean` and
`NativeCylindricalSelectedBrokenWeightsCore.lean`. Their discussion here is an
author handoff and a separate action-contract audit, **not an independent
proof review of my own implementation**. I independently read the root-authored
retained-member and selected-member consumers, the other subagent's disc-scale
and physical-jet modules, and the manuscript passages identified below.
Independent review of my two implementation modules is recorded separately.

## Exact action verdict

The unchanged action `cross-block-equation--broken-end-weights` in
`blueprint/milestones.json` states:

> The actual labelled weight on every cross-block broken end equals the product
> of its two component weights.

**The unchanged coefficient action is now Formalized.** The
new result covers every prescribed geometric cross-block breaking of the
original selected data. It requires no limiting class identity or boundary
coefficient identity as a premise. It is not limited to a separately supplied
list of selected profiles.

The public conclusion
`NativeCylindricalSelectedBrokenWeights.eventually_polygonClass_eq_add_of_stripBrokenConverges`
in `JainFirst/Pairwise/NativeCylindricalSelectedBrokenWeightsCore.lean` is

\[
  [w_n]=[u]+[v]\qquad\text{for all sufficiently large }n.
\]

The sequence and both components are the original prescribed strips, with the
same full external and intermediate chords. The input
`JainFirst.Unconditional.Gluing.StripBrokenConverges`, defined in
`JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean`, asks for separating
translations, compact-open convergence on the closed strip, and convergence
of the physical energies. It contains no class-addition assertion.

The complete final selector in
`JainFirst/Pairwise/NativeCylindricalSelectedBrokenWeights.lean`,
`select_originalPacket_regularCylindricalMembers_brokenWeights`, supplies
`SelectedStageBrokenClasses` and `SelectedStageBrokenWeights` for every stage
of the same selection. These predicates quantify over every incoming stage
with `edge ∉ s`, all full external/intermediate chords with
`CrossIncomingEnds`, every original full-index-two sequence, every prescribed
nonstationary pair satisfying the geometric convergence predicate, and every
original coefficient function `f : E → Kˣ`.

`retained_crossIncoming_original_weights_of_stripBrokenConverges`, in
`JainFirst/Pairwise/NativeCylindricalSelectedBrokenWeightsRetained.lean`, proves
the product for the actual native quotient points. It uses the original
`Characters.movingExponent` and `Characters.movingWeight`, including the
inverse-circulation convention. The component evaluations are restrictions of
the common original labelled evaluation. Literal equality to independently
normalized end evaluations is not claimed or needed by this action.

The adjacent action `cross-block-equation--index-two-boundary` remains
responsible for constructing and identifying all boundary points and their
collars. Establishing that a boundary point has the stated geometric broken
limit is a boundary-classification obligation. No additional coefficient law
is assumed when our universal theorem is applied to such a limit. The total
off-diagonal count identity remains its separate action.

## Original assumptions and same-witness checks

The final selector retains the fixed graph/end-family context `EndMembers hQ`,
the actual test window `T`, and the original `0 < R < 1 / 8` context. Its
explicit inputs are `EndCollar hU`, `CollarEscapes hEsc`, `GenericHeightAxes ha`,
`0 < ε < π`, a nonempty open allowed end-parameter set, and nonempty open
allowed stage-parameter sets.

It calls the original selector once. The same `β`, decay rate, positive `δ`,
local packet/family/parameter, original common weights, stationary/cross/diagonal
regularity, end parameter `pStar`, section-selection windows `S`, and stage
parameters `bStar` are retained. The weights do not influence a second choice
of geometric witnesses.

At a particular breaking, the remaining inputs describe the breaking itself:
`CrossIncomingEnds`, full source index two, nonstationarity of both prescribed
components, and `StripBrokenConverges`. In the retained consumer,
`retained_crossIncoming_polygonClass_of_stripBrokenConverges` derives the
compact confinement window, closed Lagrangian labels, zero Hamiltonian,
finite complete chords, literal tangent transversality, same-selection
`RelativeChainEnergyIndex`, and `ProfileBubbleMass` from that actual member.
The selected consumer supplies `AllStripsRegular` from `hRegular.2 hs` for
exactly `S.inSelect s hs b`, without changing `S`, `b`, or `δ`.

The energy-index input is not circular. Its definition in
`JainFirst/Unconditional/CrossBlock/Interface.lean` compares the energy and
full index of a source strip to an arbitrary same-ended matched chain. It does
not assert equality of limiting relative classes.

## Exact handoff to `FullConverges`

This is a handoff, not a newly formalized `FullConverges` adapter. In
`JainFirst/NativeInterface/V2/Boundary.lean`, the last two clauses of
`ParametrizedConverges` are energy convergence and

```lean
∀ᶠ n in atTop,
  D.configurationClass X x z (source n) = b.class D J
```

Our theorem supplies this class clause for a two-main-component building
after the actual native unary representation is attached. The exact route is:

1. Use the actual pair datum `D.pairData a b`. Map the two Boolean strip labels
   into the global labels by `false ↦ a`, `true ↦ b`, using
   `PolygonClass.map` along the identity of the target. Its additivity sends
   the proved strip-class identity to the corresponding global labelled
   identity.
2. Read back this map using
   `JainFirst.Floer.Strip.polygonClass_eq_signedSquareClass` in
   `JainFirst/Floer/StripQuotientClass.lean`,
   `JainFirst.Floer.signedSquareClass_map` in
   `JainFirst/Floer/SignedSquareClassCore.lean`, and
   `JainFirst.NativeInterface.V2.signedSquareClass_eq_stripClassWithLabels`
   in `JainFirst/NativeInterface/V2/NormalizedActualUnaryStripClass.lean`.
3. Identify the original source configuration class by
   `JainFirst.NativeInterface.V2.unaryConfigurationStrip_readback` in
   `JainFirst/NativeInterface/V2/UnaryConfigurationStripTopology.lean`. This
   uses the actual unary marked-data equality, not an arbitrary conversion.
   The class of each actual main component is identified by
   `JainFirst.NativeInterface.V2.normalizedActualUnaryClass_eq_stripClassWithLabels`
   in `JainFirst/NativeInterface/V2/NormalizedActualUnaryStripClass.lean`.
4. `ParametrizedBuilding.class` is the sum of its component classes. For the
   actual two-component building this is the two terms just obtained.
   The energy readbacks and the energy clause of `StripBrokenConverges`
   similarly supply the penultimate convergence clause.

Use `normalizedPolygonClassWithLabels` throughout this attachment. The raw
filled polygon class is not interchangeable with the normalized signed strip
class. The existing actual unary readback lemmas make this distinction exact.

The following requirements remain in the boundary/collar lane:

| Requirement | What remains to be attached or proved |
| --- | --- |
| Actual building | A validated two-main-component `ParametrizedBuilding`, with the original unary data, rooted breaking link, complete chord/end matching, stability and finite automorphisms. |
| Reparametrizations | Actual `SphereAutomorphism` rescalings corresponding to the strip translations through the original unary charts. |
| Smooth convergence | `AllChartMapConverges` in every spherical source chart and every derivative order, plus the separate affine smooth-convergence clause. The class theorem consumes compact-open physical convergence; it does not assert these stronger clauses. |
| Sources and labels | Eventual image/source admissibility, original side-label matching, external-end exhaustiveness and puncture tracking. |
| Breaking geometry | Collapse of the transition maps across the breaking and the actual end points. Ordinary-node collapse is vacuous for a pure two-level breaking. |
| Equations | `EquationConverges` for the original one-forms and almost complex structures. |
| Quotient and topology | The representative wrapper defining `FullConverges`, full-carrier accounting descent/realization, topology and boundary exhaustion. |
| Collars | Native collar existence, coverage, recovery and uniqueness, with the uniform frozen-norm frame comparisons of `NativeEndGluingAcceptance` in `JainFirst/NativeInterface/V2/Gluing.lean`. |

In particular, this packet does not establish `FullConverges`,
`SmoothingClassAcceptance`, or `NativeEndGluingAcceptance` merely by naming
those predicates. It proves the previously missing original strip-class
conservation needed in their actual boundary attachment.

## Manuscript correspondence and secondary disc review

The paper source is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.

In §3, the paragraph “Compatible weights for strips” fixes one labelled
evaluation throughout a comparison, defines the signed compactified-strip
class, and states class addition under sewing/cutting. In §3.1,
`subsec:cobordism`, the proof of `prop:cone` and `eq:two-block` chooses the end
evaluations by restriction of that same evaluation. Its cross-block argument
uses `eq:fixed-index-energy` and `eq:relative-index-area` to exclude bubbling,
then uses the weighted broken boundary for `d_U a + a d_W = 0`. The new theorem
supplies the limiting class/weight step of that argument without claiming the
remaining compactification or collar statements. No manuscript correction is
required by this result.

I also reviewed the other author's
`JainFirst/Unconditional/DiscNonlinear/Scale.lean` and
`JainFirst/Unconditional/DiscNonlinear/PhysicalJets.lean` independently. The
positive smooth source factor, core denominator estimate, conformal
fourth-power integrand identity, and composition with the original disc and
Hamiltonian flow have the stated scope. The exact unscaled value `2/ε` is the
longitudinal directional derivative. The physical estimates concern the open
strip and fixed discs, or a finite family of fixed discs. They do not prove a
uniform estimate over a continuous family of discs, a Sobolev equivalence, a
nonlinear remainder estimate, an inverse, or a correction. The
`nonlinear-estimates` action remains Open.

The manuscript's regularity discussion uses a neighbourhood of a fixed strip
`u` and a constant `C_{u,δ}`. It does not assert a uniform unscaled first-jet
bound for a family of shrinking disc preglues. The explicit scale construction
therefore addresses a formalization obligation rather than contradicting that
fixed-chart statement.
