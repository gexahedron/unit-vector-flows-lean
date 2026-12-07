# Actual continuation endpoint caps, finite-window chains and corrections

## Original action and scope

Primary action: `cylindrical-continuation-energy--endpoint-caps`.
Its original statement is unchanged:

> Construct the required endpoint caps for the same actual full-product
> continuation strip.

The first seven additive implementation modules attach the previously accepted
cap construction to both actual one-way comparisons and the literal relative
continuation producer. They retain the original packet weight, datum, selected
comparison families and their parameters, complete chord maps, lower track,
upper support, endpoint charts and exhausting cuts.

The exact relative datum is

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
```

where `c : HilbertParameters × HilbertParameters` has two independent
components. Every finite `T ≥ 0`, including zero, and both directions are
covered. No upper neck bound, extra confinement, end-rate, cap-area or
regularity hypothesis is introduced.

The accepted original action is **Conditional** on its
preserved `cylindrical-continuation-energy--fixed-boundary-collar` input.
That condition concerns the upstream original selected-family application
and its provenance. The new endpoint theorem constructs its own collar
readbacks, caps, common window, seams and smooth chain; none of those
conclusions is a supplied hypothesis. The universal construction covers
every relative parameter, including whichever one the upstream analysis
eventually retains. The statement and both original dependency arrows
remain unchanged. Once that same-object upstream application is accepted,
no new cap theorem is required for promotion to Formalized.

## Public applications

Both final theorems are in
`JainFirst.Pairwise.NativeCylindricalSelectedComparison`:

* `selectedContinuation_actualCappedWindows_of_originalPacketWeight`;
* `selectedRelativeContinuation_actualCappedWindows_of_originalPacketWeight`.

One original chart pair precedes every requested area allowance, neck,
relative parameter and native solution. The returned cap maps attach to the
literal original `collaredSquare`. For every retained pair of cuts, the
theorems also return a `SmoothCappedWindow` whose negative cap, middle
window and positive cap are explicitly equal to those same physical maps.
The construction cannot be satisfied by an unrelated chain witness.

Both round-trip end clocks are the original starting clock: zero in the
forward direction and one in the reverse direction. The negative end is
the original output and the positive end is the original input.

## Literal collar and common finite window

The added-band collar and the pointwise gauge pullback are different maps.
The new proof identifies the caps with the actual added-band square using
the lower-boundary graph membership and retaining every compact coordinate.

Writing `θ = Real.smoothTransition`, the common transverse parameter is

\[
R(t)=\frac{\theta(2t)+\theta(2t-1)}2.
\]

The full finite window is the same collared square evaluated at

```lean
(stripParameter (a + (b - a) * r), chordParameter (endpointSewnParameter t))
```

Its smoothness follows from a single global formula built from the same
native closed-strip solution and physical clock. The proof does not infer
smoothness from the continuous unflattened seam. Its left and right sides
agree pointwise with the two cap attaching sides at that identical `R`.

An explicit continuous homotopy interpolates between the original square
and this transverse reparametrization. It fixes both horizontal edges
pointwise and reparametrizes the complete vertical paths. It does not
assert pointwise preservation of those vertical paths or infer a relative
class identity from boundary labels alone.

## The actual relative chain

`NativeContinuationEndpointChain.SmoothCappedWindow.ambientChain` is the
sum of three actual smooth singular two-chains with signs

\[
C_-+C_{[a,b]}-C_+.
\]

`polygonClass_eq_ofChains` identifies its native integral polygon class
with this same ambient chain and the literal labelled side chains.
`polygonClass_boundary` proves cancellation of both complete internal
seams, including their labelled corners. The remaining endpoint boundary
is the full positive cap-centre path minus the full negative cap-centre
path. These sewn endpoint paths are generally nonconstant in the planar
coordinate and are never replaced by points.

The precise exported result is a **smooth ambient two-chain with labelled
sides and the prescribed full endpoint boundary**. It is not a closed
relative-homology cycle. Intrinsic smooth-side lift and area-evaluation
adapters for a later cohomological consumer are not asserted by the generic
chain file.

## Exact area correction on the same physical chain

Four additional implementation modules close the finite-window comparison
identified during the initial source review. For the identical attached cap
maps, the source already proves

\[
|A_-(k)|+|A_+(k)|\longrightarrow 0.
\]

`integral_nativeArea_actualSewnWindow` identifies the area of the common
reparametrized window with the original physical strip rectangle plus its
actual lower collar. It splits the literal two halves and applies the
existing change-of-variables theorems to the same transverse flattening
and affine longitudinal parameter. The physical clock, every compact
coordinate and both cut locations are retained. The form's integrability
is derived from smoothness on the compact rectangles.

The smooth integration cochain is then applied to the literal signed
ambient chain. Both one-way and relative applications prove at every cut

\[
\int C_k-\bigl(A_{\mathrm{strip},k}+A_{\mathrm{collar},k}\bigr)
=A_-(k)-A_+(k).
\]

This is an actual chain integral equality, not a separately supplied area
or class premise. The final selected-family theorems are
`selectedContinuation_endpointCorrection_of_originalPacketWeight` and
`selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight`.
They preserve the same cap record and actual collar readbacks and prove
that the correction tends to zero. For any prescribed positive allowance,
its absolute value is eventually below that allowance on the same exhausting
cut sequences. The allowance precedes every neck, relative parameter and
solution; the later cut index may depend on the solution. No uniform decay
rate or common cut location is asserted.

The accepted unchanged original
`cylindrical-continuation-energy--endpoint-area-bound` action is
**Conditional** on its preserved endpoint-caps input. Its finite-window
and actual-chain correction construction has no source-level residual
identified by independent review. The separate `cylindrical-window`
input and both original arrows remain in place.

Stability of classes across cuts, identification with a whole-strip
collared class, invariant `PolygonClass.areaEvaluation`, the Maslov/index
comparison, the degree-area comparison, and the final continuation energy
bound keep their separate actions. No equality between the invariant
area evaluation and this ambient-chain integral is claimed here.

## Source review and manuscript correspondence

A fresh independent original-contract review accepted the endpoint-caps
construction mathematically on the initial exact source tree
`1cb7484ddee07fd7e829ee8754fa90fdb86ab818`, published at
`0c38147eca93c8a182ed4d482fb5fb854d3be052`. That initial review kept the area action Open for its exact
finite-window/chain comparison. The four-file area extension, published at
`3206b3f8197da84e581c58d167fa37143a792f84` (tree
`2d97011917f75e5f92780c811535ef5d9d631b04`), now supplies that comparison
and passes a separate bounded original-contract review. Both reports and
all eleven reviewed implementation hashes are retained in the adjacent
evidence directory. Every later elaboration, derivative or parser repair
received a bounded independent follow-up review. The final
[mathematical review](actual-continuation-endpoint-caps-19401/final-parser-repairs-review.md)
binds all thirteen implementation/audit source files to published commit
`ef9e339665dee67d3ce70daf437f0691c383873d`, tree
`9f4475fd1ce664d23a1d5672e54a22511a488858`. It finds no remaining
mathematical-source objection within the two original action contracts.

The construction agrees with the actual planar collar, full endpoint
paths and finite-cut argument in manuscript §3.1. No manuscript correction
is indicated. The manuscript's later relative Maslov/index argument is
a separate formal obligation.

## Verification

The contribution manifest is
`ci/lean/contributions/actual-continuation-endpoint-caps-20261207-19401.json`.
It names seven implementation roots and one exhaustive audit. The separate
`ci/lean/contributions/actual-continuation-endpoint-area-20261207-19401.json`
manifest owns four area implementation roots and its exhaustive audit.
Together the audits require 78 explicit public heads (56 theorems, 20
definitions and two structures) at their literal originating modules and
source-declared kinds. They enumerate every actual-origin declaration,
including private and generated ones. Their recursive axiom allowance is
exactly `propext`, `Classical.choice`, and `Quot.sound`.

All **thirteen owned roots pass fresh native strict Lean compilation** with
warnings treated as errors: eleven implementation roots and two audit roots.
Each root was checked in a separate private output directory. Its actual six
output parts, compiler command, exit result, log, historical plan and stable
six-part direct-import snapshots are retained. The final source, compiler,
configuration and import bindings are independently verified against the
published proof commit above. This is equivalent scoped per-root acceptance;
it is not represented as one monolithic compiler invocation.

The independent review checks the complete actual audit transcripts:

| Audit scope | Implementation origins | Required public heads | Actual-origin declarations |
| --- | ---: | ---: | ---: |
| Actual cap construction | 7 | 62 | 292 |
| Actual numerical area correction | 4 | 16 | 92 |
| Total | 11 | 78 | 384 |

The required heads comprise **56 theorems, 20 definitions and two structures**.
Every emitted declaration's originating module, kind, public requirement,
type fingerprint and recursive axiom set is independently checked. The
exhaustive enumeration includes private and generated declarations. No
recursive axiom outside `propext`, `Classical.choice` and `Quot.sound` occurs.
The complete typed public output is preserved, rather than only counts.

The earlier timed-out cap-audit attempt is excluded from successful evidence.
The accepted cap audit is its strict successful execution with the reviewed
single-pass enumeration of the same complete environment. The area audit
uses the corresponding independently reviewed enumeration. Their guards and
origin/public-head requirements are unchanged.

The reused dependency basis is separately identified. It contains 2,880
inherited or exactly replayed project modules; together with the thirteen
owned roots the project closure contains 2,893 modules. The original 2,867
checkpoint modules were historically compiled in 15 strict and 2,852 ordinary
checks. Twelve other accepted modules supply historical dependencies, and
`ContinuationPlanarCollar` was strictly replayed with all six output hashes
identical to its accepted artifacts. This contribution does **not** claim a
fresh strict rebuild of that entire inherited closure.

All actual source and six-part artifact bodies in the 8,290-module external
package closure were independently checked against authenticated metadata.
Project dependencies have likewise verified source, configuration, compiler,
input and output bindings. The final graph/cache continuity check confirms
that the previously byte-verified basis remains unchanged. The exact
standard Lean distribution is the trusted runtime. The original large
checkpoint archive was authenticated during recovery before its temporary
duplicate was removed; independent review subsequently authenticated the
inventories and actual adopted bodies, without claiming to have rehashed
that removed outer archive.

The [exact acceptance](actual-continuation-endpoint-caps-19401/verification.json)
separately binds the independent mathematical and executable/package reviews.
The [build certificate](actual-continuation-endpoint-caps-19401/build-certificate/README.md)
contains a standard compressed archive, split into bounded parts, with
per-file and per-part hashes. It preserves all **78 actual owned output
parts**, strict logs/receipts, final sources, complete dependency byte maps,
authenticated producer metadata and the independent checker records. The
portable verifier checks every stored file and can extract the archive to a
new directory. The final independent package review is kept outside the
archive it verifies, avoiding a self-referential evidence hash.

The two accepted status changes preserve every original node statement,
prerequisite arrow and frozen layout position. The original selected-data
conditions are explicit; neither action is counted as unconditional.

## Handoff to the next paper-facing consumers

The [consumer handoff](actual-continuation-endpoint-caps-19401/consumer-handoff.md)
identifies existing APIs that the next contribution can reuse. It makes no
new action claim and leaves those downstream obligations available to other
formalizers.

For invariant area evaluation, the existing `nativeClassUnrelabel` adapter
preserves the two boundary labels. `areaEvaluation_of_twoSmoothSides`, its
heterogeneous family variant `areaEvaluationFamily_of_twoSmoothSides`, and
`nativeClassAreaFamily` provide the established area interfaces. The missing
application should construct their intrinsic smooth boundary-side data from
these exact ambient maps and the existing embedding/smooth-lift theorem,
retaining the same chains and cuts.

For class comparison, the full sewn endpoint paths are generally
nonconstant. The existing
`signedSquareClass_eq_of_fixed_end_homotopy` is the appropriate full-path
interface; a theorem requiring constant endpoint points cannot be applied
without an additional argument. The current transverse homotopy changes the
vertical parametrization, so an actual fixed-end comparison or its explicit
end-correction chains still must be constructed. Existing signed reflection
and path-concatenation theorems can then handle the positive-cap sign and
sewn sums.

The later invariant class, Maslov/index and energy arguments must consume
those same geometric witnesses. This contribution removes the cap and
finite-window numerical-correction constructions from that future work;
it does not replace those remaining arguments by assumptions hidden in an
unconditional status.
