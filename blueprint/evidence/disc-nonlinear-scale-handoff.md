# Minimal-disc nonlinear estimates: scale and physical-jet handoff

## Status and scope

**Supporting geometry only. The full action `nonlinear-estimates` remains Open.**
The new results prove bounds for the literal marked-disc insertion and its original
Hamiltonian transport. They do not construct the nonlinear face chart, prove a
uniform Sobolev inequality in a new norm, or provide the uniform right inverse or
nonlinear correction.

`Scale.lean` and `ScaleAudit.lean` passed fresh strict Lean 4.36.0 checks, with
warnings as errors and stable exact inputs. The exhaustive audit found 36 actual
origin declarations, including 9 private/generated declarations and 24 required
public heads; recursive axioms are limited to `propext`, `Classical.choice`, and
`Quot.sound`. Accepted Scale source SHA-256:
`627bf27ecc232023130c54df5c68ae6d1016a866bcdd7caffbd5f9c764ed6903`.

`PhysicalJets.lean` and `PhysicalJetsAudit.lean` also passed fresh strict checks,
with zero warnings, stable inputs and all six compiler artifacts. The exhaustive
audit found 8 actual origin declarations, including 1 private/generated
declaration and 6 required public heads (5 theorems and 1 definition), using only
the same three standard recursive axioms. The audit's imported source and all
six implementation artifact hashes match the successful implementation receipt.
Accepted PhysicalJets source SHA-256:
`dbf52cb0868a75be6941f2ccd7242a5201b00102060360ce497601a2a8823aaa`.
These four owned modules also passed fresh strict compilation in the complete
nine-module [successful hosted run 47800117891](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47800117891),
at exact proof source `9f7d01f222d062c9c1b00f3b84a7e595852b970e`.
The [joint acceptance packet](selected-cylindrical-broken-weights.json) records
the independent native evidence and workflow/source reviews. Imported project
and official external artifacts retain the documented verification boundary;
this is not a fresh rebuild of all external foundations.

This lane added only `JainFirst/Unconditional/DiscNonlinear/{Scale,ScaleAudit,
PhysicalJets,PhysicalJetsAudit}.lean`. Existing `DiscResidual`,
`NativeDiscFacePreglue*`, stage-frame, inverse, index, and correction paths were
left to their owners. Claim any follow-up action before changing shared paths.

## Exact maps and scale

Use the existing `JainFirst.NativeDiscFacePreglue.AttachedDisc x upper`, retaining
the original datum `A`, full chord `x`, boundary side, smooth disc, and marked
attaching point. The native definitions are in
[NativeDiscFacePreglueMap.lean](../../JainFirst/Native/NativeDiscFacePreglueMap.lean):

\[
 v_\varepsilon(z)=d.\mathrm{disc}
   \bigl(d.\mathrm{mark}\cdot\mathrm{discCoordinate}(\mathrm{upper},n,\varepsilon,z)\bigr),
 \qquad
 U_\varepsilon(z)=\mathrm{chordFlow}_A(t_0,z_2)(v_\varepsilon(z)),
\]

where `t₀ = sideTime upper`. These are `markedDiscMap` and `physicalMap`.
`compactifiedMap` in
[NativeDiscFacePreglueCompactification.lean](../../JainFirst/Native/NativeDiscFacePreglueCompactification.lean)
is the original compactified native map; `compactifiedMap_stripMap` identifies
its readback with `physicalMap` on the closed strip.

Put `ζ = sideCoordinate upper node z`, and retain the original
`insertionCutoff ζ`, equal to one on the radius-1/8 core and zero outside radius
1/4. [Scale.lean](../../JainFirst/Unconditional/DiscNonlinear/Scale.lean) defines

\[
 r_\varepsilon(\zeta)=\sqrt{\varepsilon^2+|\zeta|^2},\qquad
 a_\varepsilon(\zeta)=1-\frac{\chi(\zeta)}{1+r_\varepsilon(\zeta)},\qquad
 \mathrm{conformalDensity}=a_\varepsilon^{-2}.
\]

For `ε > 0`, `a` is smooth, positive, and at most one. On the core it is
`r/(1+r)`; at the node it is `ε/(1+ε)`; outside the original insertion region it
is exactly one. The proposed source frame is `a∂s, a∂t`, with conformal metric
`a⁻²(ds²+dt²)`. Only the explicit scalar factor and density, and the estimates
listed below, have been formalized; a completed Sobolev space for this metric
has not been constructed.

## Public APIs available for the next construction

All new implementation declarations are in namespace
`JainFirst.Unconditional.DiscNonlinear`.

| Source | Public head | Exact use |
| --- | --- | --- |
| `Scale.lean` | `exists_scaleFactor_mul_fderiv_le` | One constant before side, node and `0 < ε ≤ 1` bounds `a * ‖fderiv discCoordinate‖` on the whole closed strip. |
| `Scale.lean` | `scaleFactor_mul_fderiv_core_le` | Explicit core operator-norm bound `4`, using the product norm on `ℝ × ℝ`; both attaching sides are covered. |
| `Scale.lean` | `conformal_fourthPower_eq`, `conformal_fourthPower_le` | `(a r)⁴ a⁻² = a² r⁴ ≤ r⁴`. This is a pointwise target-density comparison, not a Sobolev norm equivalence. |
| `Scale.lean` | `norm_fderiv_discCoordinate_at_node`, `exists_node_derivative_gt`, `not_uniform_fderiv_discCoordinate` | Exact longitudinal node derivative `2/ε`, and the impossibility of a uniform raw operator-derivative bound. |
| `PhysicalJets.lean` | `physicalHorizontalDerivative_eq_flowTransport` | Exact chain-rule identity for `dU(h) − h₂ X_H`, using the same disc differential and same Hamiltonian flow. |
| `PhysicalJets.lean` | `exists_scaled_physicalHorizontalDerivative_bound` | One constant before node and scale bounds the complete corrected physical derivative in `DiscResidual.tameNorm`. |
| `PhysicalJets.lean` | `exists_scaled_physical_firstJet_bound`, `exists_scaled_compactified_firstJet_bound` | Common bounds for actual `∂sU` and `∂tU−X_H`, including readback of the literal compactified map. |
| `PhysicalJets.lean` | `exists_common_scaled_physicalHorizontalDerivative_bound` | One constant for a finite collection of original discs/data/chords/sides, before member, node and scale. |

The physical-jet estimates apply on `Floer.openStrip`, the original equation
domain. Their source is the compact tangent-image estimate
`DiscResidual.exists_disc_flowTransport_bound` in
[DiscResidual/Flow.lean](../../JainFirst/Unconditional/DiscResidual/Flow.lean),
composed with the insertion bound: if transport has squared bound `K` and the
coordinate bound is `B`, the physical bound is `√K B`. Smoothness suffices;
holomorphicity is not assumed. Uniformity over a continuously varying disc
moduli family is a separate task, beyond the proved finite-family statement.

## Reusable nonlinear engines

The most direct generic entry is
`JainFirst.Floer.V4.exists_spatialSplice_fibre_lipschitz_of_compact` in
[SpatialSpliceCompactQuadratic.lean](../../JainFirst/Floer/V4/PairExistence/SpatialSpliceCompactQuadratic.lean).
Given actual smooth principal/zeroth coefficient maps and a common compact
feature range inside their domain, it supplies uniform fibre Lipschitz bounds
for the principal map and the zeroth map's Hadamard factor.

`JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.spatialOffsetSection_quadratic_of_subBall`
in [Estimate/SubBall.lean](../../JainFirst/Unconditional/StageGluing/Nonlinear/Estimate/SubBall.lean)
turns such bounds and an actual bounded value reader into a remainder estimate
against the actual derivative at zero. The ordinary-stage specialization
`Nonlinear.remainderEstimateAt_of_fibreLipschitz` is in
[Estimate/Main.lean](../../JainFirst/Unconditional/StageGluing/Nonlinear/Estimate/Main.lean).
Its constants are explicit: fibre constant `K₀` and value-reader bound `C` give
remainder constant `2 K₀ C`, with source radius chosen below `r/C`.
The sub-ball API still uses `StripW1p` and `StripLp`: a new conformal completion
requires a proved identification in the relevant norms or a corresponding
generalization of this norm-estimate argument.

`SpatialStripTube.exists_uniform_spatialStripTube_value_norm` in
[SpatialStripUniformValue.lean](../../JainFirst/Floer/V4/PairExistence/SpatialStripUniformValue.lean)
already treats the existing weighted strip completion and varying trace planes.
It is not a theorem about the new conformal norm. Likewise the ordinary-stage
`framedRemainderEstimate` and `Frames.RetainedFrames.exists_remainderEstimate`
require their actual stage frame packages; they cannot directly be instantiated
with an unbounded raw disc background.

## Concrete remaining mathematical steps

1. **Identify the actual completed face chart and norm.** Define the source
   completion, traces, target measure, exponential end weight, and original
   residual in the same chosen scale. Prove the readback and derivative
   identities. If a conformal norm is compared with a frozen native norm,
   provide the uniform comparisons required by
   [NativeInterface/V2/Gluing.lean](../../JainFirst/NativeInterface/V2/Gluing.lean).
   Positivity of `a` for each fixed `ε` does not give a uniform comparison as
   `ε → 0`.
2. **Prove the uniform value estimate in that exact norm.** Obtain a constant
   before node and scale for the completed value reader, with the original
   boundary traces and the end weight. The conformal core has a cylindrical
   geometry suggestive of a local-cover argument; neither bounded geometry nor
   the required Sobolev theorem has been proved here.
3. **Construct actual frames and control their connection terms.** Retain the
   original branes and attached mark, a uniform positive fibre radius, and
   bounds for all rescaled background/frame features entering the residual.
   Account for derivatives of `a`, frame derivatives, connection coefficients,
   and the noncommuting rescaled source frame. The first-jet bounds alone do
   not bound these terms or construct a boundary-compatible tube.
4. **Identify the full nonlinear coefficients and apply the generic engine.**
   Prove that the original Hamiltonian-corrected residual, expressed in the
   retained tube and completed norms, has the asserted principal/zeroth maps;
   put their complete background feature range in one compact set, then apply
   the fibre Lipschitz and sub-ball estimates. Keep all radii and constants
   before the gluing scale and retain the actual linearization. Uniform inverse,
   correction, uniqueness and collar realization remain separate obligations.

## Why the raw route fails, and the paper remains consistent

At the original attaching node the longitudinal directional derivative of
`discCoordinate` has norm exactly `2/ε`. A route requiring a uniform raw first-jet
bound for this insertion coordinate is therefore ruled out. The theorem does
not assert unboundedness of every physical disc map after composition, or rule
out a nonlinear estimate exploiting a rescaled geometry or special cancellation.

The `W^{1,4}_δ` paragraph in
[the simplified paper](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex),
beginning “For a strip `u`, write `D_u`,” concerns a neighbourhood of one fixed
strip and its parameterized regularity argument. It does not assert a uniform
raw first-jet bound for a collapsing disc insertion. No manuscript correction
is forced by the obstruction proved here. Any future claim that this completes
the full minimal-disc nonlinear action must first discharge the four analytic
steps above.
