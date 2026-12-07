# Original regional trine zeros and the same coherent family

This package supplies full-square physical continuity of original regional
zeros and attaches both continuity and compact escape to the actual
`TrineCoherentCorrectionFamily`. The attachment uses that same family's
`regionalZero`, `toRegionalFamily` and `continuous_carried` fields. It does not
select new packets, corrections, offsets, source gauges, slices, or neck data.

The exact applications are
`gluing-smoothness--trine-coherent-native-continuity` and
`collar-coverage--trine-coherent-compact-escape`. Independent source review
matches both original statements for the same supplied C. Main now supplies
the original physical sliced inverse and coherent C. After strict compiler and
artifact acceptance, each application is recorded **Conditional** only on its
remaining direct native application input, or **Proved** if every recorded
input is Proved. Existing statements, assumptions and prerequisite arrows are
preserved. The upstream inverse construction is a separate accepted contribution;
this package proves the physical continuity and compact-escape consequences.

The validation boundary below records the seven-root compiler run and
provider-bound artifact acceptance. Source review alone does not change action
statuses. The first five-root generic compact-escape proof has a separate
immutable source, run and evidence.

## The mathematical gap addressed

The correction at neck length ℓ lives in a weighted source whose boundary
planes depend on ℓ. Continuity in a chosen fixed source is not itself
continuity of the corresponding physical strip. There are two geometric
readouts to justify: the correction's compactified coordinate representative,
and the original physical tube, which also changes with ℓ. Moreover, continuity
on bounded windows alone does not give the paper's topology on the full
compactified square.

Fix the original source-identification data S, a base neck a, and its original
equivalences E(a,ℓ). For a supplied original regional-zero family C, write

\[
 y_\ell = E(a,\ell)^{-1} C_\ell.\mathrm{correction}.
\]

The local theorem assumes continuity only of these fixed-source coordinates.
It derives continuity of the same physical maps by the following steps.

1. The existing original `valueReader` is continuous into the Banach space of
   bounded continuous functions. Its almost-everywhere equality with each
   actual moving tube reader extends to equality on the open strip, and then
   to the closed strip by continuity and density.
2. The finite-strip embedding is dense in the compactified square. The same
   reader norm therefore controls the uniform distance between the actual
   compactified coordinate maps, including the two infinite ends. This proves
   continuity of these coordinate maps without any continuity premise on the
   pointwise choice of packets or readers.
3. The original tube is jointly continuous in neck length, compactified source
   point and displacement on the full retained ball of radius `I.radius`.
   At the two infinite ends this follows from the original component
   compactifications and jointly continuous compactified translations.
   On a central open overlap it follows from the supplied packet's literal
   middle formula, the original finite smooth splice and Hamiltonian chart
   tube. The existing lower neck bound covers this overlap.
4. Composing the same coordinate representative with this literal original
   tube gives a jointly continuous physical map. The continuous-map
   exponential law gives continuity in the compact-open topology, which on
   this compact source is the uniform topology.

The theorem takes a family of actual original packets: the source-identification
record alone does not assert existence of a packet at every point of its ray.
For regional zeros these are precisely their `tube_data`, with the same radius,
chart, planes, alignments, datum and weight. Their choice is not assumed to be
continuous.

## Later rays and original native quotients

`continuous_regionalZero_physicalMap_on_ray` applies to any later ray
`Ici N` with `S.neck ≤ N`. It pulls back each original gauge neighborhood to
this same ray and uses the base reader from `(C a).tube_data` itself. It does
not extend the family to earlier necks or choose new zeros, tubes or gauges.

The native recovery map corollary uses the existing positive-weight recovery
and its literal map equality. More generally, an already supplied native
family `g` with `(g a).map = (C a).physicalMap` inherits continuity in the
original topology on strips. With the supplied nonstationarity witnesses
`hNS`, the original quotient points

```lean
fun a : Ici N ↦ stripPoint D input output ⟨g a, hNS a⟩
```

are continuous by the original quotient projection. This retains the supplied
representatives and proofs of nonstationarity. No slice chart or separation
axiom for the quotient is needed.

## Exact source API

The regional implementation heads are in
`JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData`.
The coherent bridge heads are in
`JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily`.
The audit checks these distinct namespaces against their actual source-module owners.

| Source | Main interface |
| --- | --- |
| `NativeTrineRegionalContinuityTube.lean` | `continuousOn_splicedCompactTube`: joint continuity of the original tube on the full radius for any supplied packet family and continuous neck parameter. |
| `NativeTrineRegionalContinuity.lean` | `continuous_regionalZero_compactValues`, `continuous_regionalZero_physicalMap`, `continuous_regionalZero_nativeStrip_map`: local fixed-source readout and physical continuity. |
| `NativeTrineRegionalContinuityFamily.lean` | `regionalSourceCoordinates` and `continuous_regionalZero_physicalMap_on_ray`: the same family on a later ray; the native recovery and original quotient corollaries retain the same literal maps. |
| `NativeTrineRegionalContinuityLocal.lean` | `continuous_regionalZero_physicalMap_on_ray_of_local_coordinates`: only a smaller actual coordinate neighborhood at each base is required. |
| `NativeTrineCoherentEscape.lean` | `exists_nonstationaryNeck_of_originalLocalPacket` and `exists_neck_quotient_outside_compacts_of_originalLocalPacket`: the same coherent zeros and original packet; the escape application retains the supplied nonstationarity threshold. |
| `NativeTrineCoherentContinuity.lean` | `continuous_regionalSourceCoordinates`, `continuous_physicalMap`, `continuous_recoveredStrip`, `continuous_quotient`: the actual producer supplies the coordinate continuity used by the regional consumers. |
| `NativeTrineRegionalContinuityAudit.lean` | Exhaustive actual-origin inventory of six implementations, including private and generated declarations, and exact owner/kind checks of twenty-four required public heads. |

The convenience consumer for continuity on each whole gauge neighborhood uses

```lean
hCoordinates : ∀ a : Ici N,
  Continuous (S.regionalSourceCoordinates hδ hN C a)
```

where `regionalSourceCoordinates` reads the supplied original correction with
the inverse of `S.sourceEquiv`. The main application is

```lean
S.continuous_regionalZero_physicalMap_on_ray hδ hN C hCoordinates
```

The weaker local consumer requires only, for every base `a`, an open
neighborhood `U` of `a` contained in that same original gauge neighborhood,
together with continuity of `regionalSourceCoordinates` restricted to `U`.
It applies the arbitrary-parameter physical theorem with parameter space `U`
and the original base packet `(C a).tube_data`, then assembles continuity on
the ray. This matches a producer whose implicit-function argument supplies
smaller actual neighborhoods. Mere continuity at the center is not silently
upgraded to continuity on a neighborhood.

The native quotient application for an already supplied literal recovery
and nonstationarity threshold is

```lean
S.continuous_regionalZero_quotient_on_ray
  hδ hN C hCoordinates g hg hNS
```

The whole argument is independent of the old inverse norm bound. It needs no
vanishing correction envelope for continuity; such an envelope is the separate
input to the compact-escape result. Thus both implications can apply to the
same zeros produced with the coherent slice inverse bound `M`.

## Literal attachment to the actual coherent C

The producer already supplies the exact readbacks needed by the generic
consumers. `C.regionalZero` retains the original packet, original completed
offset, `C.correction`, the region proof and the zero equation.
`C.toRegionalFamily hrate` retains the original branch geometry and `C.neck`,
with the envelope

\[
 (2\,C.\mathrm{bound}\,A.\mathrm{error\_constant})e^{-\mathrm{rate}\,\ell}.
\]

Its packet, offset, correction and neck readbacks are definitional equalities.
The previous finite family's zero or `native_recovery` is not substituted.
The same original positive weight and rate, full chord paths, original source
gauges and complete broken-pair carrier are retained.

### Continuity from C's actual field

`C.continuous_carried` gives continuity on the original gauge neighborhood
intersected with the ray of C. The bridge's continuous nested-subtype inclusion
restricts this to the gauge neighborhood on any later ray. The result is
exactly the existing `regionalSourceCoordinates` function of `C.regionalZero`.
There is no new coordinate-continuity hypothesis in the coherent consumer.

`C.continuous_physicalMap b hN` concludes continuity of the literal
`(originalPacket ...).tube.map (C.correction ...)` on the entire compactified
square. It applies at `N = C.neck` and on any supplied later ray.
`C.continuous_recoveredStrip` uses the actual regional recovery of those same
zeros and its definitional map equality. `C.continuous_quotient` then uses the
original translation projection and retains the supplied nonstationarity
witness. A new smooth-recovery premise is not inserted merely because the
adjacent application action has not yet been updated.

The generic Local theorem remains a useful weaker interface for producers
whose coordinate continuity is only available on smaller actual open
neighborhoods. The present C supplies the stronger whole-gauge-neighborhood
field needed by the existing Family consumer, after the continuous restriction.

### Compact escape of that same C

`C.exists_nonstationaryNeck_of_originalLocalPacket` obtains one common
nonstationarity threshold using finiteness of the complete broken carrier from
the same original selected packet. This is a companion theorem; this package
does not promote the adjacent coherent-nonstationarity action.

`C.exists_neck_quotient_outside_compacts_of_originalLocalPacket` applies the
first generic compact-escape result to `C.toRegionalFamily`. It retains any
supplied common threshold `N`, proof `hN`, and exact nonstationarity witnesses.
The output only takes a later common threshold `T >= N`; it uses those same
witnesses at the composed neck inequalities. It does not replace the input
threshold by the companion theorem's chosen one. The compact sets are an
arbitrary dependent family over pairs of full original Hamiltonian chords,
and the conclusion covers every member of the complete broken carrier.

The coherent inverse bound may exceed the old inverse bound. The generic
escape proof only needs the original-source correction envelope to vanish,
so the literal application uses C's own bound without an inverse comparison.

## Current upstream construction and application status

The current [source and upstream review](native-trine-regional-continuity/reviews/coherent-bridges-and-producer-upstream-discharged.md)
binds consumer proof `3ef4622c4de235583424cc1261a04d03568de9b0` and the
separately published upstream main
`a63a1656b65bd754011bd2a0a3ea85f9a35d57de`. The latter proves the original
physical sliced inverse and discharges the original coherent producer's
`UniformSliceInverseAtOriginalPackets A hδ Csl` premise.

`NativeTrinePhysicalPhaseSliceInverseCoherentAdapter.lean` constructs the
continuous linear equivalence on the literal original two-phase slice. The
range of the original right inverse and injectivity of the augmented derivative
supply its two inverse identities, with the original norm bound. Its
`atOriginalPackets` theorem uses exactly the original `A.corrections` tube
packets. The selected endpoint retains the original packet, weight and cap,
chooses the physical phase family once, and obtains C for that same family.
The universal consumers here apply to that exact C without selecting another
family. The upstream adapter has its own source and compiler evidence; this
consumer archive does not claim to rebuild that separate inverse construction.

The former C-only Conditional recommendation is therefore superseded. The
current review preserves every dependency arrow and permits the following
status rule only after full acceptance of these seven roots: C and all direct
inputs except the designated adjacent application must be Proved. If the
adjacent application remains unfinished, record its exact clause below; if
every direct input is Proved, record this target as Proved with no conditional
clause. Other input or contract changes require renewed review.

For native continuity, the remaining direct application is:

```json
{
  "node": "strip-gluing--trine-coherent-smooth-recovery",
  "hypothesis": "The smooth native recoveries of the same once-selected coherent family C, supplied by strip-gluing--trine-coherent-smooth-recovery, have their entire compactified-square maps equal to C's literal restored-offset physical maps. The original packets, corrections, offsets, full chord endpoints, weight and ray are retained; no recovery with a different physical map is substituted."
}
```

For compact escape, the remaining direct application is:

```json
{
  "node": "strip-gluing--trine-coherent-nonstationarity",
  "hypothesis": "The common nonstationarity threshold and pointwise nonstationarity witnesses for the native recoveries of the same once-selected coherent family C, as specified by strip-gluing--trine-coherent-nonstationarity. Compact escape starts beyond that supplied threshold and retains its exact witnesses, original datum, packets, zeros, weight, full chord pairs and native quotient."
}
```

These staged clauses retain the separately owned application records already
named by the contracts. The intrinsic full-square physical-map theorem given C
and the compact-escape implication with the supplied nonstationarity threshold
add no analytic premise. No adjacent recovery or nonstationarity action is
promoted by this package. The companion theorem separately derives an
available nonstationarity threshold from C, while the escape theorem retains
any supplied threshold and its exact witnesses.

## Paper correspondence

The manuscript uses the compact-open topology on the full compactified strip
square and the original translation quotient. These are the topologies of
the physical and quotient theorems. The new bridges identify the abstract
regional family literally with the actual coherent C, retaining the selected
datum, weight, offsets, source gauges and corrections. Independent source
review finds no discrepancy requiring a manuscript correction.

The source result establishes the paper-facing continuity and compact-escape
applications for that supplied C. It does not establish injectivity, local
fullness, properness, the full gluing collar, or the upstream slice inverse.

## Independent source reviews and producer handoff

The [tube review](native-trine-regional-continuity/reviews/continuity-tube.md),
[coordinate and family review](native-trine-regional-continuity/reviews/continuity-consumer-audit.md),
and [Local review](native-trine-regional-continuity/reviews/continuity-local-audit-delta.md)
cover the four regional implementations. The current
[source, producer and statement review](native-trine-regional-continuity/reviews/coherent-bridges-and-producer-upstream-discharged.md)
binds all seven exact source files at
`3ef4622c4de235583424cc1261a04d03568de9b0`, both literal C applications,
the six-origin audit, and the separately published upstream construction.
Its SHA-256 is
`f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a`.

The narrow repairs use the existing matrix norm scope, explicitly name the
original `Floer.closedStrip`, replace the deprecated subtraction alias by its
existing `sub_apply` target, qualify the original Hilbert parameter type, and
use `let` for the same local finiteness proof in a proposition. The
[domain review](native-trine-regional-continuity/reviews/continuity-consumer-closedstrip-delta.md),
[alias review](native-trine-regional-continuity/reviews/continuity-consumer-sub-apply-delta.md),
and [independent local-instance review](native-trine-regional-continuity/reviews/coherent-escape-let-binding-independent.md)
bind these exact changes. All public statements, mathematical hypotheses,
selected maps, the full original radius and strict compiler flags are unchanged.

The [concrete v6 preflight](native-trine-regional-continuity/reviews/continuity-v6-final-preflight.md),
SHA-256 `bc4a4df10fe24e85e31db8c64faa832050c33552cd401cde61bb108f1837b322`,
binds seven fresh strict roots, forty-two output parts and twenty-four public
heads. It authenticates the failed-v5 checkpoint as guarded per-module progress
only, and records the corrected workflow checkpoint assertion. Current provider
success and an independent review of the complete actual archive are required.
Source and tool reviews alone do not provide compiler or artifact acceptance.

The [earlier coherent-family handoff](native-trine-regional-continuity/reviews/coherent-regional-escape-continuity-handoff.md)
identified the exact projections and fixed-source predicates. The bridges use
C's actual fields. Earlier source and status reviews remain immutable history;
the current report records the now-proved upstream construction and the exact
remaining native application records.

## Failed and unactivated second epochs

Continuity v2 source `baf93d7f37457573f2edf2d3b93698d021b41c9d` failed
[run 47675538090](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47675538090)
in the Tube module: feature-norm instance setup was missing, and an unqualified
closed-strip name resolved to the wrong namespace. The exact
[provider record](native-trine-regional-continuity/history/failed-v2/provider.json)
and [complete job log](native-trine-regional-continuity/history/failed-v2/job.log)
are retained as **unaccepted failure history**.

The v3 candidate at `01e465eda0c94ca14b9d1b09c4b5859253b012e9` repaired the
Tube but was held before publication when the same three closed-strip
references were found in the consumer. **No v3 workflow ran.** Its exact
prepared scripts and reviews remain in
[the unactivated v3 history](native-trine-regional-continuity/history/v3-not-activated/README.md).
The complete seven-root scan found no other bare `closedStrip` occurrence.

Continuity v4 source `0695576bfe0dd96ab302df074eccced557fc11ce` passed the
Tube module, then failed strict checking in
[run 47678442445](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47678442445)
on the deprecated subtraction lemma name in the consumer. The exact
[provider record](native-trine-regional-continuity/history/failed-v4/provider.json)
and [complete job log](native-trine-regional-continuity/history/failed-v4/job.log)
are retained as **unaccepted failure history**. The current source incorporates
the independently reviewed one-name repair.

Continuity v5 source `d010a74756087defeed24f3642741535cae8a0d6` compiled
all four regional continuity modules, the coherent continuity bridge and the
required producer dependencies in
[run 47680314318](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47680314318).
It failed the coherent escape companion's strict proposition-local `letI`
style check; the audit was not reached. The exact
[provider record](native-trine-regional-continuity/history/failed-v5/provider.json)
and [complete job log](native-trine-regional-continuity/history/failed-v5/job.log)
remain **unaccepted failure history**. The current source makes only the
independently reviewed one-token `letI` to `let` correction.

No failed artifact is accepted. Their ZIP files were not downloaded for these
history packets. V6 uses the exactly saved v5 checkpoint only as per-module
progress, with every owned root purged and freshly checked and with unchanged
source, import, output-receipt, recursive-replay and memory-envelope guards.
Historical material does not certify the current package. The independently
accepted first compact-escape package and all of its evidence remain unchanged.

## Validation boundary

Immutable proof `3ef4622c4de235583424cc1261a04d03568de9b0` passed fresh strict validation of all seven owned roots in [run 47685872804](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47685872804). The provider-authenticated archive and all forty-two owned output parts passed the frozen verifier `7ea5b087a9bf75eb10d8cb1c28a017079886ce41662d195fca84f1e4dbe4b02c` and a separate independent final-artifact review.

The exhaustive six-origin audit checked 141 actual declarations, including 98 private declarations, and all twenty-four required exported heads: twenty theorems and four definitions. Its recursive axiom closure is confined to `propext`, `Classical.choice` and `Quot.sound`.

The accepted closure contains 2119 project receipts and 8274 pinned external cache modules. Inherited exact-source dependencies are not described as freshly replayed proof kernels. The current integration tree was compared with every imported project source and the three build configuration files in the accepted archive. The first compact-escape proof and its accepted supporting evidence remain unchanged.

At explicitly checked latest-main pin `3f3bee042dd773171e6d99017050640a7c739b89`, `collar-coverage--trine-coherent-compact-escape` is Conditional only on `strip-gluing--trine-coherent-nonstationarity`; `gluing-smoothness--trine-coherent-native-continuity` is Conditional only on `strip-gluing--trine-coherent-smooth-recovery`. Only these two previously Open records change. Their statements, assumptions, needs and selected witnesses are unchanged. The same coherent producer is already Proved; any remaining Conditional clause names only the exact separately owned adjacent application. All adjacent records remain unchanged. The actual decisions are recorded in the integration receipt.

[Compiler receipt](native-trine-regional-continuity.json), [exact artifact review](native-trine-regional-continuity/accepted-artifact-review.json), [statement review](native-trine-regional-continuity/reviews/coherent-bridges-and-producer-upstream-discharged.md), and [independent acceptance](native-trine-regional-continuity/reviews/final-artifact-acceptance.md) record this evidence. Validation-only PR #25 must be closed without merging.
