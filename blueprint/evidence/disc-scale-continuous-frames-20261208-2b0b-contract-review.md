# Independent contract review: retained disc scale frames

## Review status and attribution

**Status: source review only; final acceptance is pending exact compilation and audit receipts.**

Reviewer: independent agent `/root/independent_referee`, 8 December 2026. The
reviewer did not write or modify the mathematical implementation, the action
claim, or the blueprint status. This report was written directly by the reviewer.

Action: `face-pregluing--disc-scale-continuous-frames`.

The reviewed sources are the working-tree drafts under
`JainFirst/Unconditional/DiscScaleFrames/`, including `LocalChart.lean`,
`Main.lean`, and the expanded `Audit.lean`. The working tree was based on commit
`867a567ca5aa13419ad8989e86cfd9e7e8354c1e`; that commit contains only the early
target-transport checkpoint and **does not identify the complete reviewed draft**.
The final source revision and its matching receipts must be recorded after the
implementation is committed and successfully checked.

**Source-level conclusion:** the draft has a mathematically appropriate route to
the full original action, and no remaining mathematical contract defect was found
in the inspected architecture. This conclusion does not establish that the Lean
draft elaborates. It does not authorize recording the action as proved before the
outstanding checks below succeed.

## Original contract and quantifiers

The review uses the existing statement and assumptions in
`blueprint/milestones.json`, without weakening them. For the same retained `W`,
every original face, every fixed attaching node, and every positive base scale,
the action requires local bounded linear source and target identifications. They
must be the identity at the base scale, preserve the actual completed spaces and
boundary traces, and have locally bounded operator and inverse norms. The same
`W`'s tubes and physical value realizations must be continuous under these
identifications, which must remain available for subsequent equations and
corrections. The action does not assert a uniform equivalence as scale tends to
zero.

The draft producer `original_disc_scale_frames` is universal in
`W : RetainedJointOriginalDiscW P δ`. It covers arbitrary ordinary stages,
including the empty stage, their complete `RetainedOrdinaryDiscCarrier`, and every
original local-S face in `RetainedOriginalTrineFaceFibre`. It quantifies over every
node and every base scale in `Ioi (0 : ℝ)`. This is at least as general as applying
the result to the previously registered `W` at its original selected weight.

The hypotheses `StageWeight G φ P δ`, `0 < εL`, and `εL < Real.pi` are inherited
data of the original construction. They already occur in the prior existence and
uniform-frame producers. The draft does not ask the caller for new projection
continuity, new tube continuity, local frame bounds, or an alternative family of
sections.

## Clause-by-clause source review

| Original obligation | Draft implementation and finding |
| --- | --- |
| Same retained `W` and full carriers | In `Main.lean`, `ordinaryFrames` and `trineFrames` use `W.ordinaryMeasured` and `W.trineMeasured` directly. Their radius is `W.radius`; their compact tubes are the literal tubes in those rows. No new section, preglue, boundary plane, disc representative, or weight is selected. |
| Actual completed source identifications | `sourceTransport` conjugates the original native weighted source gauge by the two original conformal source encodings. Its domain and codomain are the corresponding `FaceConformalW1p` completions with the same `δ`. `sourceTransport_native`, its inverse readback, and `sourceTransport_jet_ae` identify the complete native product rule, including both derivative slots. |
| Actual ordinary source gauge | `OrdinaryProjectionSmooth` derives smooth projectors from actual smooth finite spanning families of constant rank. `OrdinaryFeatures` and `OrdinaryProjection` identify the features, trace ranges, and conjugated Hilbert projectors with the original ordinary planes. `OrdinarySourceGauge` proves norm-continuous projector and derivative profiles and instantiates the existing gauge producer. This is a geometric construction, not a conditional theorem assuming the desired continuity. |
| Actual local-S source gauge | In `SourceActual.lean`, `actualTrineSourceGauge` retains the existing actual positive-scale source-gauge producer for the same `W`. The same chosen family is used by `trineSourceMap` and `trineFrames`. |
| Source identity and local inverse bounds | `sourceFamilyMap_base` supplies the exact identity. `SourceDiagonal` proves norm continuity of the actual forward and inverse conformal diagonal operators. `SourceFamily` composes these with the actual gauge jet operators and bounds the restricted completed-source operators by those continuous ambient operators. `exists_sourceFamilyMap_local_bound` derives bounds on a neighborhood; it does not assume them. |
| Actual completed target and identity | `targetTransport` uses the canonical density isometries of the literal scale-dependent `L⁴` conformal target spaces. It has exact base, inverse, and cocycle identities. Both operator norms are at most one. `DiscScaleFrameFamily.target` retains this same target map. |
| Genuine boundary traces | `sourceTransport_boundary_trace_iff` preserves membership in each original boundary plane in both directions. `sourceTransport_readValue` and `sourceTransport_physicalValue` identify the actual physical values pointwise on the closed strip, so the trace statement is attached to the completed source transport. |
| Actual physical-value continuity | `transportedPhysicalValue` is exactly the original row's physical-value operator after `sourceTransport`. Its difference in operator norm is bounded by the difference of the norm-continuous ambient value readers. `DiscScaleFrameFamily.physicalValue_continuous` exports this conclusion for the retained packet. |
| Actual tubes, including compactified ends | `CompactCoordinate` uses the original finite-strip coordinate and fixed tail neighborhoods. Density identifies its compactification with the original features. `PhysicalTubeOrdinary` and `TubeTrine` use the original fixed lifts and common midpoint, then prove continuity of `W`'s exact compact tubes. Both full end paths are included; the result is not restricted to finite strip points. |
| A nontrivial common domain for physical maps | `DiscScaleFrameFamily.exists_local_window` intersects the neighborhood for source/inverse bounds with a neighborhood controlling the actual physical-value operator. A positive fixed closed ball in the base completion is then contained in every original row's region. This discharges the regional condition for actual transported maps on that product domain. |
| Retention for later consumers | The named `actualOrdinarySourceGauge` and `actualTrineSourceGauge` are used consistently by the source maps and the final frame packets. `ordinaryFrames_source_eq` and `trineFrames_source_eq` make this agreement explicit. Subsequent equation and correction statements should consume these packets or named maps, keeping the same witnesses. |

### Points requiring care in interpreting the API

The neighborhood produced by `exists_local_window` is open in the subtype
`D.gauge.neighborhood`. This is a genuine neighborhood in positive scale because
`ContinuousWeightedSourceGaugeFamily` already retains
`isOpen_neighborhood` and `base_mem`. No uniform bound near scale zero follows
from this argument.

The generic `map_continuous` theorem takes a regional-state hypothesis. This is
not an unresolved geometric assumption in the actual producer: the immediately
preceding `exists_local_window` proves that hypothesis on the product of its
scale neighborhood and its positive-radius base-source ball. A direct combined
convenience theorem would simplify later consumption, but is not necessary to
the mathematical implication checked here.

The compact-value comparison in `PhysicalValues` uses the exact regional
finite-strip pullback and density to extend a supremum-distance bound to the
entire compactified square. It does not replace the retained tube's
compactification by a newly selected map.

The canonical target isometry is an identification of the original completed
target. Its continuity criterion alone does not establish continuity of the
nonlinear residual under the source and target maps. That is a subsequent
obligation.

## Audit design review

Static inspection of the expanded `Audit.lean` found:

- Fifteen distinct implementation origins, agreeing exactly with the roots in
  `ci/lean/contributions/disc-scale-continuous-frames-20261208-2b0b.json`.
- An inventory of 118 distinct explicitly declared public heads, checked for
  existence, exported visibility, actual originating module, and declaration
  kind.
- Direct public imports and direct `import all` checks for every owned origin.
- A scan of every declaration actually originating in those modules, including
  private and generated declarations, with recursive axiom collection and an
  allowlist of `propext`, `Classical.choice`, and `Quot.sound`.
- Per-declaration, per-origin, and aggregate machine-readable audit output.

A source-token scan found no `sorry`, `admit`, or `axiom` declarations in the
implementation files. This is only a supplementary check; it is not a substitute
for the compiled recursive audit. The public-head count and origin coverage were
checked statically against the current draft. Actual declaration counts, private
counts, and axiom results remain pending successful execution.

## Relationship to the paper

The relevant paper passage is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, at `eq:pair-square`.
It uses the ends of one-dimensional strip moduli spaces—broken strips and
Maslov-two discs on either boundary—and multiplicativity of weights to obtain
the differential-square identity.

This contribution supplies one analytic part of the disc-end gluing
implementation: local positive-scale comparison of the already retained
completed face sections and their physical realizations. It does **not** prove
the full compactification or gluing theorem, continuity or differentiability of
the transported nonlinear equation, a uniform right inverse, the correction
construction, the weighted end count, or `eq:pair-square` itself. No discrepancy
requiring a manuscript correction was found in the reviewed local-trivialization
construction. Its scope must remain explicit when reporting progress toward the
paper's argument.

## Required final evidence and final-pass conditions

Before recording the action as proved, the final pass must inspect:

1. The committed implementation revision, with any changes since this draft
   reviewed for preservation of the original contract and same-witness
   attachments.
2. Successful fresh checks of all fifteen implementation roots and the audit
   root against that exact source revision, using the repository's required
   build policy. Cache reuse alone is not evidence that these roots were checked.
3. The compiled audit output showing all required origins and public heads,
   every actual-origin declaration covered, and no axioms outside the standard
   three. The summary counts must match the final sources.
4. Receipts identifying the source commit, CI run and attempt or local build
   provenance, relevant cache/checkpoint identity, and successful final roots.
   Earlier failed or partial target-only runs must remain distinguishable from
   the complete result.
5. Evidence and blueprint wording that claim only this original action and
   retain its quantifiers, same `W`, original `δ`, actual completed spaces,
   boundary traces, and local-at-positive-scale bounds.

The reviewer will perform a final pass once those receipts exist. Until then,
this document records a favorable source-level contract review with compilation
and formal acceptance explicitly pending.
