# Applicability of the ordinary-disc inverse obstruction

## Verdict and scope

The stated ordinary measured-disc obstruction does **not** apply to the
hypotheses or derivative models used by the 18 native interior-chart
implementations. Their local chart/index arguments require regularity at a
fixed strip. They do not require a bound on the measured disc inverse that
remains uniform as the disc scale tends to zero.

The complete `OriginalLocalPacket` does retain uniform estimates for a trine
**strip-gluing** family. Those estimates must not be silently omitted from the
review. Their source and target are the original exponentially weighted strip
spaces, and they concern a different derivative family from the obstructed
ordinary disc rows. The packet does not contain the contradicted disc-norm
premise. No hypothesis has been weakened or removed to obtain this conclusion.

This is a read-only source, dependency, and manuscript review. It does not
accept an unexecuted audit, re-prove the peer obstruction, close a peer action,
or change the native interior action's status. The native interior action
remains Open pending its fresh compiler evidence and complete audit. Its
original trine-compactness-selection dependency remains present.

## Exact peer statement reviewed

The peer review is present on main at commit
`3b140f25c19b00b2156d21ca736dd4842cf9663c`:

- [Peer disc-norm review](https://github.com/gexahedron/unit-vector-flows-lean/blob/3b140f25c19b00b2156d21ca736dd4842cf9663c/docs/validation/continuation-recovered-index-9cb29c/disc-norm-review.md), Git blob
  `655d46b4f700e1875f269519a975ced74f587599`.
- [Ordinary measured-disc obstruction source](https://github.com/gexahedron/unit-vector-flows-lean/blob/3b140f25c19b00b2156d21ca736dd4842cf9663c/JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean), Git blob
  `4be10f6aadda010774e18843d90265c632be42a6`.

The retrieved blob identities were checked against the actual locally read
bytes. The accompanying JSON records both Git blob hashes and SHA256 hashes.

The theorem
`ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face` fixes
`W : RetainedJointOriginalDiscW P δ`, a stage `s`, and an actual ordinary disc
face `c`. Under `StageWeight G φ P δ`, `W.PhysicalDomains`, and a nonempty dart
set, it states that for every proposed bound `B ≥ 0`, all sufficiently large
`R` exclude a right inverse with norm at most `B` for the derivative of
`W.ordinaryMeasured s c 0 (exp (-3 * R)) _`.

Its source is `FaceConformalW1p side 0 ε δ Q.native.chart.planes`, with the
unsubtracted inherited conformal norm. Its target is
`Lp Fibre 4 (faceConformalMeasure side 0 ε)`. Thus the excluded assertion has
a bound chosen before the degeneration parameter. It does not exclude
surjectivity or a bounded inverse chosen separately at each fixed parameter.

The peer's consequence for a closed normalization kernel is correct at the
level of these stated hypotheses: composing a uniformly bounded sliced right
inverse with the norm-nonincreasing inclusion into the full source would
produce the forbidden uniformly bounded full right inverse. The source norm
and quantifier order are essential to that consequence.

## Actual premises used by the interior proof

The source locations below are pinned by SHA256 in
`disc-norm-applicability-d032.json`.

| Premise or proof | Actual requirement relevant here |
| --- | --- |
| `StageRegularity/Main/AllStrips.lean`, `AllStripsRegular` | For each nonempty stage and each actual strip, the selected full section's linearization is surjective. No inverse-norm bound is part of this definition. |
| `NativeInteriorCharts/ProperSlice.lean`, `proper_stage_localInterval_iff_selected_full_index_two` | Uses `selectedMember_nativeQuotientCharts` on that same selected section and identifies its derivative with the chart derivative. The local interval argument is then pointwise. |
| `NativeInteriorCharts/ChartIndex.lean`, `localIntervalAt_zero_iff_full_index_two` | At a fixed realized chart zero, obtains regular sliced zero coordinates, uses surjectivity to identify the sliced index with kernel dimension, and uses `index(slice) = index(full) - 1`. There is no disc scale or uniform norm hypothesis. |
| `NativeBaseStageOriginalPacket.lean`, `originalLocalPacket_nativeFields` | Projects precisely the original pair acceptance and the onto off-center strip witnesses while retaining the whole packet. |
| `NativeInterface/V2/Strips.lean`, `PairRegularityAcceptance` | Contains admissible weight and actual end gaps, decay, realized quotient charts, and regular stationary full derivatives. These are weighted strip assertions. |
| `TrineSpatialOffCenterRegularity.lean` | Retains a real strip, its weighted tube, the represented coordinate, and surjectivity of the actual section derivative at that coordinate. |
| `NativeInteriorCharts/RetainedTrineChart.lean`, `retained_trine_realizedChart_of_actualIndex` | Uses the packet's decay rate above the retained weight and its off-center onto witness to realize the same certified full spatial section. It preserves the original weight, planes, endpoint paths, and index. |
| `SelectedWeight/Interfaces.lean`, `StageWeight` | Contains positivity, admissibility/Fredholmness at the height stages, and the final chordless clause. It has no disc-family inverse estimate. |
| `NativeBaseStageRetainedInverseWeight.lean`, `BaseModelWeightCap` | Gives invertibility of normalized constant strip end operators below a fixed weight cap. It introduces no shrinking disc or measured-disc norm. |
| `NativeBaseStageRetainedProductChoice.lean` | Retains the factor charts, their actual centers and onto derivatives, and their realized product chart. It imposes no inverse bound uniform over a disc degeneration. |

The base rank/slice chain is also being reviewed independently in a separate
review lane. The facts above concern the premise definitions and the direct
proper/trine/local-coordinate consumers; they do not substitute for that
separate base-chain review.

## Uniform estimates retained in the whole trine packet

`OriginalLocalPacket` includes
`Nonempty (TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate)`.
Its ancestor `TrineHeightGluingFiniteFamilyData` records a finite collection
of broken trine strip configurations, correction packets, and a common bound
dominating the individual branch inverse bounds. In
`TrineHeightGluingInverseFamily.eventual_inverse`, the operator has type

```lean
StripLp (E := TrineArcFibre) 4 →L[ℝ]
  StripW1p δ (chordSplicedPlanes ... ℓ) 4
```

and is a right inverse of the actual spliced **strip** spatial linearization.
The uniform parameter there is the strip neck length `ℓ`. The source gauges
of `TrineHeightGluingSplicedSourceData.sourceEquiv` likewise identify the
original `StripW1p` spaces at nearby neck parameters.

These are real uniform estimates, but they are not the same estimate as a
uniform inverse from the measured disc `Lp` space into the unsubtracted
`FaceConformalW1p` space. A coordinate change between degenerating geometric
models does not itself give a norm comparison with constants uniform in the
degeneration parameter. No such comparison or transfer to the measured disc
row is assumed or used by these interior implementations.

The direct `RetainedTrineChart` proof projects the packet's end/decay and
onto fields; it does not project the source-gluing inverse family to obtain
its local coordinates. The full packet remains a parameter of the final
selected statement, so this observation is not used to erase its other
conclusions.

## Complete project dependency check

The review traversed every `JainFirst.*` import from all 18 implementation
origins and separately from the definitions of `OriginalLocalPacket` and
`AllStripsRegular`. It checked that no import directive had an unparsed
non-comment tail. Every source was read and hashed.

- The union of the 18 implementation closures contains **3,445** project
  modules, with canonical module-to-source-SHA256 map digest
  `c68517587b36e9820df0807a199c481959a837159a543365046ad67dc78337f9`.
- `OriginalLocalPacket` has 2,055 project modules in its closure;
  `AllStripsRegular` has 1,430.
- None of these closures imports any `JainFirst.Unconditional.DiscNonlinear`
  module.
- The entire implementation closure contains **zero textual occurrences** of
  `RetainedJointOriginalDiscW`, `FaceConformalW1p`, `faceConformalMeasure`,
  `ordinaryMeasured`, or the exact peer obstruction theorem name.

This is stronger than checking only the 18 immediate source files. It
excludes a hidden use of the particular disc-family interface through their
current project imports. It is still a source dependency check, separate from
the required compiled actual-origin and recursive-axiom audit.

## Manuscript consequence

The manuscript's ordinary boundary calculation around
`eq:pair-square` uses regular index-two strips, breaking, and Maslov-two disc
bubbling in monotone Floer theory. It does not select the unsubtracted
`FaceConformalW1p` norm used in the obstructed Lean disc setup.

The local trine analysis later in the manuscript explicitly fixes a common
small exponential weight, then works in a weighted chart around a given
strip. Its regularity estimate permits a constant depending on that strip
and weight, and its phase construction shrinks a neighborhood of the given
strip. Those local claims match the distinction used here. The other
uniform-in-neck estimate in the continuation discussion concerns a curvature
integral, rather than a measured-disc right inverse.

No change to the manuscript or to the native interior-chart statement is
indicated by this specific obstruction. The peer's separate disc-gluing
norm mismatch remains a substantive issue for its own inverse and coherent
correction actions; this review supplies no repair or acceptance of those
actions. The pending native interior compiler/audit gates and the retained
trine-selection dependency are unchanged.
