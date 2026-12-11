# One parameter-family jet theorem for both homotopy recoveries

Source baseline: `94a881902930039e96e6d5ed204459e23ccf530f`.

## Decision and validation boundary

The two original actions
`continuation-homotopies--composition-physical-jets` and
`continuation-homotopies--end-breaking-physical-jets` have the same remaining
analytic step: promote locally uniform convergence of the original physical
maps to convergence of every chart derivative while the retained member of
the continuation family varies. A single parameter-family theorem suffices.
The two applications do not require new elliptic, gradient, displacement or
neck estimates after that theorem. Their remaining attachments are explicit
equations, product calculus, the existing uniform tube value estimate and
compact-local continuity of the original gauge.

This supports a mathematical reduction from two Open actions to one genuinely
shared Open theorem. It does **not** establish a completed Lean theorem. The
three new source drafts below have not been compiled or axiom-audited. No
status promotion to Proved, no two-action completion claim and no accepted
Lean receipt is justified by this report. If the active graph uses the
reduction before compilation, its replacement node must remain Open, and its
evidence must include the C0 attachments described below. The separate
original frame, residual, inverse, remainder, correction and continuity
producers remain unfinished wherever they were unfinished before.

This is not a conjunction of the two old geometric statements. The common
theorem is formulated for any convergent real parameter sequence, any smooth
horizontal family of graph structures with the stated original vertical
positivity, and any smooth physical readout. Neither composition pairs nor
end-breaking configurations appear in its statement.

## The one shared theorem

Let `J_a` be the original smooth family of almost complex structures on
`R2_source × M`. Its source projection is the standard rotation, and its
vertical block is tame for the original form on `M`. The original lower and
upper labels are closed Lagrangian embeddings. Suppose `a_n → a_0`, the
original smooth graphs `w_n` converge locally uniformly on the closed strip
to a continuous `w_0`, and their exact `J_(a_n)` equations and labels hold
eventually on each compact source window.

For every smooth readout `P`, all derivatives of the original output-chart
coordinates of

```
P (w_n.source, ((a_n, 0), w_n.physical))
```

converge uniformly on every compact closed-strip window in the limit chart
domain. All derivative orders and the full supplied sequence occur in the
conclusion. No derivative bound, energy bound, convergence rate, common
compact target, new native strip or chosen subsequence is assumed.

The checked core being reused is
`ContinuationJets.graph_readout_jets_of_locallyUniformly` in `C0Smooth.lean`.
It already supplies the analytic gradient and higher-derivative work, handles
both boundary lines, derives compact target sets from local C0 convergence,
and only needs the equation eventually on each compact window.

The checked `frozenFamilyStructure` in
`ContinuationHomotopySmallEnergy/CompactFamilyStructure.lean` freezes a real
parameter in an auxiliary complex plane. Its existing coordinate order is
`parameter × (source × M)`. The common finite-product adapter exchanges the
two planes, yielding `source × (parameter × M)`, so the checked C0 theorem
applies directly.

The new drafts are:

| Source | Role | Validation status |
| --- | --- | --- |
| `blueprint/evidence/proof-reduction-585b/drafts/ParameterFamily.lean.txt` | Smooth plane exchange, its derivative, the pulled-back fixed structure, horizontal identity, vertical positivity, lifted local equation and shared all-jets theorem | Uncompiled draft |
| `blueprint/evidence/proof-reduction-585b/drafts/NativeParameterFamily.lean.txt` | Original `SmoothFamily`, actual parameter clock and inverse gauge, exact physical readback; constant-family corollary for local autonomous windows | Uncompiled draft |
| `blueprint/evidence/proof-reduction-585b/drafts/VaryingDataDisplacement.lean.txt` | Original displacement proof with continuation data and all trace/centre indices quantified after the single modulus | Uncompiled draft |

These are preserved outside the active Lean source tree and have no build
manifest. Their intended module prefix is
`JainFirst.Unconditional.ContinuationJets`; the text files are not imports
or acceptance evidence.

The draft declarations contain no `sorry`, new axiom or premise equivalent
to the jet conclusion. There are fourteen public heads, including three
definitions. This is a source inventory, not an axiom-audit receipt.

### Geometry of the common adapter

For `S(z,(p,x)) = (p,(z,x))`, define

```
Jhat = pullback S (frozenFamilyStructure J).
```

The source component is the original standard rotation. The vertical form on
the enlarged physical target is

```
graphPlaneForm 1 + omega_M.
```

For a vertical tangent `(b,v)`, its value on `(b,v)` and its `Jhat` image is
`b_1^2 + b_2^2 + omega_M(v, J_a(0,v).physical)`. This is strictly positive
when `(b,v)` is nonzero. The source-plane coefficient required to tame the
full graph is still supplied internally by the checked C0 theorem; no
unproved global taming constant has been introduced.

Both auxiliary boundary labels are the real axis with imaginary coordinate
zero. The original source boundary lines remain `t=0` and `t=1`. The product
labels are closed and Lagrangian by the checked `graphProductLabel_*`
theorems. The original native isometric smooth immersion is extended by two
identity factors using `source_graph_embedding_isImmersion`; this uses the
existing product norm and does not assume a new norm equivalence.

The native lift uses the original clock `kappa(a,z)`:

```
what_n(z) = (z, ((a_n, 0), planarGaugeMotion W (-kappa(a_n,z)) (u_n z))).
P(z,(p,x)) = planarGaugeMotion W (kappa(p.1,z)) x.
```

The identity `P ∘ what_n = u_n` holds at every original point, before taking
a limit or derivative. `GaugeFamily.parameterFibreMap_smooth` proves the
joint smoothness of this readout, and `RawGraph` proves the original local
member equation and both exact labels after straightening. The order-three
`parameterStraightenedGraph_smooth` wrapper is not misused at infinity: the
draft repeats its diffeomorphism-composition proof with the original
infinity-smooth map.

## C0 attachment: composition, without an extra estimate

For each retained composition pair, keep the same preglue `U_T`, tube,
physical readout, original weight, correction state `x_T` and zero recovery
`g_T`. The existing coherent-correction bound gives `norm x_T → 0` by
`tendsto_norm_of_exponential_bound`. The original frame bounds precede `T`.

### Required initial tube choice, independent of concurrent work

The baseline composition frame statement specifies uniform axes, radius,
jet bounds and certified spliced transports; it does not literally name one
common readout. It would be incorrect to infer common-readout equality for
an arbitrary previously chosen family of tubes. The reduction instead
makes the following choice when constructing that still-Open existential,
before the coherent correction family is selected.

Use the checked `ContinuationBreakingFrames.exists_uniformCompactNativeTube`
in `UniformTube.lean` for the fixed straightened branes, compact actual-frame
features of the retained certified transports, and compact boundary-position
carriers of the original finite component family. It returns one smooth
readout and one radius before the centre is chosen. Use this same readout
for each straightened preglue, and restore the original moving boundary by
its actual planar gauge. Append the gauge clock as a finite feature: on the
original closed strip, `compactClock_mem_Icc` and `0 ≤ t ≤ 1` put its value
in the fixed interval `[0,1]` (the inverse lies in `[-1,0]`). The product of
that interval with the original compact feature carrier is compact.
`NativeRelativeContinuationMoving.Readout.contDiff_shearReadout` proves
smoothness of the restored readout. Its value at zero is exactly the original
physical preglue, not a shifted or regauged centre.

The uniform frame producer still has to construct the original compact
actual-frame features, valid spliced transports and all its original frame,
residual and derivative bounds. Choosing the already proved uniform tube
from those features does not discharge or weaken any of those obligations.
No C0 conclusion, gradient bound or new estimate is inserted into that
producer. This specifies one natural witness of an unconstructed existential;
it must not be used to replace a different family after its coherent zero
has been fixed. This choice uses only the baseline checked `UniformTube`
and `MovingReadout` sources and does not depend on an unmerged concurrent
common-coefficient contribution. If that common-coefficient producer lands,
its identical retained readout is the direct donor for this argument.

`SpatialStripTube.exists_uniform_spatialStripTube_value_norm` gives the
original weighted completed-state-to-value bound uniformly over the tube
and its trace planes. Neither theorem has a continuation-datum parameter.
If the readout modulus is `eta` and the value norm bound is `c > 0`, then
`norm x_T < eta/c` gives

```
dist (g_T z) (U_T z) < epsilon
```

on the entire original closed strip. No translation of the weighted norm is
used. The initial uniform-tube choice above provides the finite readout on
the original actual frame features. This argument does not add local C0
convergence to the frame producer's hypotheses.

The existing convenience wrapper
`exists_uniform_physical_displacement` puts `K` before the existential
modulus. A literal application to varying `H_T` must address that binder.
The new `exists_uniform_physical_displacement_all_data` draft copies its
proof, selecting the same `eta/c` before all datum, boundary, centre and tube
indices. The proof uses the same two checked estimates and exactly the same
weighted reader. This is exposed formal adapter work, not an assumed
uniformity conclusion.

The original preglue agrees exactly with `u1` or `u2` on the corresponding
outer windows. For a fixed compact `Q`, the original shifted windows
`z-(T,0)` and `z+(T,0)` eventually lie in those exterior pieces. The global
displacement estimate therefore gives local uniform physical convergence
of the same shifted recoveries to the same fixed-position components.
`locallyUniformOn_closedStrip_of_compact` supplies the exact local-uniform
interface; no new preglue or representative is selected.

### Exact finite-neck equation and clock

Use the common theorem with:

| Window | Original parameter | Original smooth family | Original clock |
| --- | --- | --- | --- |
| Left | `relativeScale T → 0` | `affineSmoothFamily Kfirst bfirst c*.1` | `affineClockExtended forward` |
| Right | `relativeScale T → 0` | `affineSmoothFamily Ksecond bsecond c*.2` | `affineClockExtended (!forward)` |

`affineSmoothFamily_data` identifies every member exactly with the selected
one-way family at `b + relativeScale(T) * c*`. The finite-neck data are not
replaced by their limit.

`translatedData_left_source_reading` identifies the original `H_T` datum at
`z+(-T,0)` with that left member when `1 ≤ T` and `z.1 ≤ 2*T`.
`translatedData_right_source_reading` does the same at `z+(T,0)` when
`1-2*T ≤ z.1`. Every compact original window eventually satisfies those
inequalities. The exact translation has derivative the identity, so the
existing translated-equation readback supplies the raw local equation.

`lowerTrack_left` and `lowerTrack_right`, followed by
`affineTrack_gauge_image`, give the original lower labels. The
`affineClockExtended_upper` theorem gives the unchanged upper label. The
maps need not be global one-way strips; the shared theorem's eventual local
quantifier is exactly what is used. Its physical readout is the literal
original shifted recovery for every `T`.

## C0 attachment: end breaking, including sigma

Keep the original coherent zero `(x_R,sigma_R)` and corrected parameter
`tau_R=tau0+sigma_R`. The original product-norm exponential estimate gives
`norm x_R → 0` and `sigma_R → 0`; hence `tau_R → tau0`. The original source
norm and phase slice are unchanged.

The already specified witness of the Open frame producer is

```
T_R,sigma = relativeMovingTube W forward S_R tau0 (tau0+sigma).
```

Its actual map is

```
sectionGaugePhysicalMap W forward tau0 (tau0+sigma) (S_R.map x).
```

At `sigma=0`, this is the original sigma-zero tube `S_R`, by
`relativeMovingTube_map_reference`. The checked
`negative_component_values` or `positive_component_values` applies to that
retained sigma-zero family and the actual states `x_R`. It proves convergence
to the original untranslated `w` and to the original fixed representative
`v` on the original negative or positive translated end window.

For the actual sigma-dependent map, central C0 convergence follows from
`continuous_graph_transform_locallyUniformly`: pair the convergent sigma
coordinate with the already convergent map, then apply the original jointly
continuous gauge. A compact target carrier on every compact source window
is derived by the existing theorem. The gauge at the limit is identity.
No global Lipschitz bound in sigma is needed.

On the autonomous end window, `relativeMovingTube_local_tails` gives exact
identity for every completed state when `abs(s)>abs(tau0)+2` and
`tau_R ∈ (tau0-1,tau0+1)`. The latter follows eventually from parameter
convergence, and the original `z±R` lies in that region eventually on each
compact `Q`. Thus the actual sigma-dependent translated map is exactly the
already treated sigma-zero map there. The phase-test support remains in
this same identity region as required by the original frame contract.

### Central and autonomous jet upgrades

For the central window use
`translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c*`, parameter
`tau_R`, and clock `translatedClockExtended forward 0`.
`translatedMovingSmoothFamily_data` gives the whole original `H_(tau_R)`
datum, including its original structure. `translatedTrack_gauge_image`
and `translatedClockExtended_upper` give the exact traces. The map is the
actual unshifted sigma-dependent recovery, and its limit is the original
`w`.

For either end, `tau_R` remains in a fixed bounded interval. The checked
autonomous-tail data readings and `translatedTrack_negative_tail` or
`translatedTrack_positive_tail` give the same selected autonomous equation
and endpoint labels on every sufficiently far translated compact window.
The constant-family, zero-clock corollary
`native_local_fixed_equation_jets_of_locallyUniformly` explicitly takes this
eventual local equation. It does not assert global autonomous-strip
membership for the original `H_(tau_R)` solution. All original chart
derivatives and the supplied representative of `v` are retained.

## Preservation and remaining work

The application works for every retained proper stage, including the empty
stage, both moving directions and both end-breaking orientations, because
the generic theorem has no stage or orientation restriction. All selected
members, endpoints, complete chords, original weight and decay rate,
relative parameter `c*`, correction states and physical phases remain those
of the original producers. Finite energy is not an input of the local jet
bootstrap; its separate role in producing native recoveries is unchanged.

The sequence proof applies to every cofinal sequence. Passing to the
original `R → infinity` or `T → infinity` formulation uses the same
first-countable sequential criterion already used by the ordinary
coherent-family applications; it selects no subsequence.

No new mathematical estimate or independent construction was found in the
two C0/application attachments. They do require explicit Lean application
code against the eventual original frame/correction interfaces. The drafts
do not purport to supply those still-Open upstream objects. The honest
remaining shared obligation is to compile and audit the general
parameter-family theorem and its exposed elementary attachments, with the
original-carrier substitutions above checked when the upstream interfaces
are instantiated.

Validation roots, if a compatible project baseline is available, are
`JainFirst.Unconditional.ContinuationJets.NativeParameterFamily` and
`JainFirst.Unconditional.ContinuationJets.VaryingDataDisplacement`;
`ParameterFamily` is a direct dependency and should also be listed as an
owned implementation origin in an exhaustive audit. No dependency change
or external package is needed. No cold project rebuild was launched.
