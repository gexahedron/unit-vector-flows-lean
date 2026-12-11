# Independent review: physical disc position and scale normalizations

## Decision and evidence boundary

Reviewer: the `independent_review` agent in campaign `dd90`, which did not
author or modify any of the implementation, the action registry, the build
controller, or the GitHub submission. Review date: 11 December 2026.

**Mathematical source review: acceptable for the complete original action,
subject to fresh compiler and recursive-axiom acceptance of the exact final
source.** I found no remaining mathematical contract gap in the reviewed
implementation. This is a review of the unchanged original statement, not
acceptance of a weakened implication or of a replacement normalization.

**Compiler/evidence review: pending.** No local Lean runtime was available to
this reviewer. At the time this report was first written, no successful
fresh hosted run or exhaustive audit transcript for the final source had
been supplied. Static inspection, absence of proof placeholders, and the
existence of an audit program are not compiler acceptance. The evidence
section must be completed from the exact successful run before status
promotion or merge acceptance.

The reviewed baseline is `795f192cdcfa3f100692009a84bef56660ba3236` on
`main`. The contribution is associated with claim issue #325, draft PR
#326, branch `codex/disc-physical-normalization-20261211-dd90`, and the one
action `face-pregluing--disc-physical-normalization`.

## Original contract and scope

I independently read the current action records in
`blueprint/atomic/catalogue.json` and `blueprint/milestones.json` and checked
that the complete records agree exactly. The statement requires the same
originally selected local datum `S = F.data aL`, the retained `W`, and the
complete original face carrier. After a fixed finite node assignment, it
requires one family of physical position and scale normalizations with
exact bounded linear pullbacks to the original tube coordinates, literal
closed kernels, and continuous variation of both the pullbacks and kernels
under the original local identifications at every positive base scale.

The action preserves the original norms, positive weight, marked
representatives, datum and full ends. The two rows need not be independent.
It does not assume or prove the restricted Floer derivative inverse, an
inverse-growth estimate at scale zero, or existence of normalized gauges
for all approaching strips. Those are separate actions. In particular,
surjectivity of the two finite moments must not be reported as surjectivity
or invertibility of the Floer equation.

I also read `contract-review.md`. Its author subsequently contributed
`DiscCentre`, `OriginalDiscRegularCore`, `ClockGram`, and `ClockContinuity`.
The present report independently reviews those files as well as the
remaining implementation. It does not treat the earlier author's review
of their own contributions as independent implementation acceptance.

## Contract-to-source assessment

| Obligation | Evidence in the reviewed source | Assessment |
| --- | --- | --- |
| Same original datum and complete carrier | `Main.original_disc_physical_normalizations` quantifies over `RetainedOriginalTrineDiscCarrier F aL`, whose original definition is the sigma of every full local chord, both sides, and each original face fibre. | Met; no selected subset replaces the original carrier. |
| Fixed finite node assignment | `Main` accepts `nodes : RetainedOriginalTrineDiscCarrier F aL → ℝ`; the original `W` already records finiteness of this carrier. The construction works for every such assignment. | Met, with no additional small-node or scale restriction. |
| Same native tube, radius and measured source | `ClockObservation` defines its row using exactly `W.trineMeasured`; `pullback` composes with that row's `physicalValue`. The original `trineMeasured_original_radius` identifies its radius with `W.radius`. | Met. The implementation does not shrink or replace the tube, change source norms, or replace its target. |
| Physical map definition independent of a completed-source preimage | `physicalDomain`, `physicalCoordinate`, `physicalPhase`, and `trinePhysicalNormalization` use the unique continuous inverse field in the original full tube. | Met, with the precise domain limitation explained below. |
| Exact pullback on the entire original region | `measuredMap_isPhysicalCoordinate`, `physicalPhase_map`, and `trinePhysicalNormalization_pullback` apply to every `u ∈ Q.region`, including both boundary edges. | Met; not limited to smooth states, solutions, or a smaller source ball. |
| Actual position and scale geometry | `ActualClocks`, `ActualClockTangents`, and `ActualClockRank` identify the finite formula, its parameter derivatives, and their native readout with the same original preglue and tube differential. | Met; no arbitrary coordinate readers or zero rows are relabelled as physical clocks. |
| Closed kernels in the inherited norm | `trineNormalizationKernel` is literally the kernel of the selected continuous linear map. `trineNormalizationKernel_closed` proves closedness. | Met; the kernel is a submodule of the original source. |
| Positive-scale continuity of the normalizations | `continuous_discPhysicalObservation`, `continuous_varying_pullback_source`, and `continuous_trineNormalization` prove operator-norm continuity through the literal retained `W.trineSourceMap`. | Met at every positive base scale. |
| Positive-scale continuity of the kernels | `trineNormalization_surjective` supplies finite-dimensional rank. `trineNormalization_kernels_continuous` constructs continuous local projections with ranges exactly the transported kernels. | Met in a stronger explicit sense than closedness plus row continuity. |
| Same selected family available downstream | The physical phases, pullbacks and literal kernels are named definitions, and the exact physical-zero/kernel equivalence is exported. | Met as a producer. Later actions remain responsible for consuming these same definitions. |
| No hidden analytic inverse, gauge, rank, or coordinate producer premise | The final theorem takes the retained original data, the existing height/weight range hypotheses and the node assignment. Auxiliary rank, lift and continuity inputs are discharged in the application. | Met. No PDE inverse or approaching-strip gauge appears among its premises. |

## Actual physical clocks and original `W` binding

The geometric binding is substantive. `discClockAmbientCentre_eq_actual`
identifies the finite ambient centre with the ambient inclusion of the
literal original physical preglue at every node, every positive scale and
every point of the original closed strip. Although `discClockReference`
uses node zero and scale one to write the finite ambient formula,
`discClockFormula_eq_actual` proves that this is the same formula at the
actual parameters because the retained midpoint agrees. It is not a new
marked-disc representative.

`discClockDirection` changes exactly the node or exactly the scale while
holding the physical observation point fixed. `discClockField` applies the
genuine native Gram reader to those ambient parameter derivatives.
`discClockAmbient_tube_eq` identifies the entire finite fibre formula with
the actual tube, and `discClock_fibreDerivative_eq_actual` identifies the
vertical derivative being inverted with the original physical tube
derivative. The application obtains the tube equality from the original
`W.trine` record; it is not an extra premise of `Main`.

A left inverse alone would not ensure that an ambient projection preserves
the true parameter velocities. `ActualClockTangents` supplies the needed
additional range argument: the ambient derivative is an included manifold
tangent, the original tube frame carries every such tangent into the
native fibre, and `discClockRead_reconstruct_actual_derivative` recovers
the entire ambient velocity after reading it. This justifies the transfer
of rank into the original native coordinates.

At a regular point of the original disc, the original Cayley clock slopes
are independent. `ActualClockRank` composes those slopes with the original
marked-disc derivative, the same Hamiltonian flow, and the ambient
inclusion. Each factor is injective at the chosen point. The parameter
change `(α, β) ↦ (node + ε α, ε exp β)` has derivative `ε · id` at zero;
positive scale makes this an invertible change back to the literal node
and scale derivatives. No restricted Floer inverse is used in this chain.

## Independent review of regular-point construction

`DiscCentre.trineFibreDisc_nonconstant` uses the established area identity
`2 * Real.pi` for the actual original marked representative on each of
the two sides. A constant disc would have area zero, contradicting the
strictly positive area. The existing holomorphic unique-continuation
theorem then gives an immersed interior point without a new simplicity
assumption.

The regular point used for the moving-window rank proof is obtained by the
stronger `OriginalDiscRegularCore.exists_trineFibreDisc_immersed_in_core`.
Given any nonempty open physical window in the original insertion core,
the proof starts with a point of that window, divides its signed physical
coordinate by the positive scale, and applies the same marked Cayley map.
The inverse Cayley coordinate is continuous near the resulting interior
disc point: the unit marked point is nonzero and the Cayley pole is
excluded. A smaller open disc neighborhood is therefore sent back into
the physical window. Unique continuation supplies a regular point in that
neighborhood, and the exact inverse-coordinate identities send it back to
the required physical core point.

The witness may vary with scale because it is used only to prove rank.
It does not enter the definitions of the selected cutoff, clock fields,
moments or kernels. Thus the proof does not silently reselect a
normalization or marked representative at each scale. The statement
applies to every positive scale, with no upper scale cutoff.

## Moving tests, original-source lifts and positive Gram form

The selected observation is an integral in the original physical strip
coordinates. If `Vε` denotes the original physical value reader, its rows
have the form

\[
  \Lambda_{\varepsilon,j}(u)
    = \int_{\mathrm{openStrip}}
      \langle J A_{\varepsilon,j}(p), J(V_\varepsilon u)(p)\rangle\,dp,
\]

where `J = discClockHilbertEmbedding` is an injective bounded linear
embedding and

\[
  A_{\varepsilon,j}(p)
    = \chi_\varepsilon(p)\,\varepsilon\,
      \mathrm{discClockField}_j(\mathrm{node},\varepsilon,p).
\]

The reference cutoff is selected once from the original strict insertion
core, depending only on the assigned node and side. The selected
`movingDiscCutoff` dilates that reference cutoff about the actual attaching
point by `ρ(ε) = ε / (1 + ε)`. The proof establishes `0 < ρ ≤ 1`, so its
support stays inside the same open physical core at every positive scale.
Its nonempty open plateau has cutoff equal to one. Both actual clock
fields are multiplied by the same positive factor `ε`, corresponding to
the dimensionless node and logarithmic-scale parameters.

There is no omitted change-of-variables factor in the displayed
definition: the moment is defined directly using physical Lebesgue
measure, not claimed equal to an unscaled reference-domain integral. No
scale-zero estimate is inferred from this choice.

`CompactFieldLift.exists_measured_compact_field` realizes each actual
smooth compact field in the original weighted completion. Interior
support gives both boundary trace conditions because the field vanishes
on both edges. The lift is passed through `Q.sourceEquiv`, and its exact
pointwise readback uses `Q.native.tube.value_smooth`. This is an existence
proof in the unchanged source, not a new coordinate-producer assumption.

I independently checked the argument in `ClockGram`. The Gram identity
is the integral of the squared Hilbert norm of the same linear
combination of the two actual localized fields. The compact support and
continuity justify integrability. Independence at one point gives a
nonzero continuous integrand for every nonzero coefficient pair; positivity
on a neighborhood gives a strictly positive integral. Applying this
identity to the two original-source lifts proves injectivity of the
two-dimensional response matrix, hence surjectivity, and therefore
surjectivity of the selected source observation.

The auxiliary Hilbert pairing does not replace the original fibre or
source norm. It is used only to define bounded moments and prove their
positive Gram property. The final maps and kernels are still built in the
original normed spaces.

## Continuity and exact meaning of the physical domain

`ClockContinuity` proves dual-norm continuity by restricting to one common
compact physical set, applying the jointly continuous dual clock field to
bounded continuous values, and using bounded integration on that compact
set. `MovingClockWindow` proves the required joint continuity, including
at the edge of the moving support. This avoids the false inference that
moving point evaluation is continuous in the dual norm of the full
supremum-norm space.

Composition with the original `DiscScaleFrameFamily.physicalValue_continuous`
gives operator-norm continuity of the transported normalization. The
`DiscScaleFrames.trineFrames` source map is definitionally the already
retained `W.trineSourceMap`, as recorded by its original source-equality
theorem. The construction therefore uses exactly the local
identifications stipulated by the action.

The source row is onto, so at a positive base scale a finite-dimensional
right inverse exists. `KernelContinuity.exists_local_kernelProjection`
then uses the Neumann formula near that reference row. It proves
continuity of the resulting right inverses and of
`id - Rε * Λε`, whose range is exactly the transported kernel, which is
idempotent and fixes every vector in that kernel. This is a direct proof
of kernel-family continuity; it does not infer that conclusion from row
continuity alone.

The physical map domain is explicitly

`{m : C(Square, M) | ∃ v : C₀(ClosedStripDomain, E),`
`  ∀ z, v z ∈ ball 0 T.radius ∧ T.tube (z.val, v z) = stripMap m z.val}`.

This domain asks for a continuous inverse field with the original end
decay, not for a completed Sobolev source state. The original tube's fibre
injectivity makes the inverse field unique on the full retained radius.
Every state in the unchanged original region has its own literal physical
value as this field, giving exact pullback for all such states.

The application does **not** export continuity of
`trinePhysicalNormalization` on this domain endowed with arbitrary
compactified-map convergence, nor an openness or physical-neighborhood
coverage theorem for this domain. The generic
`physicalPhase_continuous` lemma has an additional full-radius uniform
inverse-Lipschitz hypothesis and is not instantiated in the application.
It must not be cited as if that stronger property were proved for `W`.

This is not a gap in the unchanged action's requirement that the
normalizations and kernels vary continuously **under the original local
identifications at each positive base scale**: the exact pullbacks and
their transported kernels have precisely that continuity. Neighborhood
entry and normalization of arbitrary approaching strips remain separate
obligations. No claim that every nearby physical map belongs to this
domain is needed or made by `Main`.

## Static audit and provenance assessment

The contribution manifest lists exactly the 16 implementation modules
present under `JainFirst/Unconditional/DiscPhysicalNormalization/`, with
`Audit` as the audit root. Its module list matches the audit's origin
inventory exactly. The required-public list contains 158 distinct names.
I found no `sorry`, `admit`, or `sorryAx` token in these source files.
These are static findings only.

The audit program uses actual originating module indices from the full
Lean environment to enumerate declarations, including private and
generated declarations. It checks every required public head's visibility,
actual origin and declaration kind. It requires each implementation origin
to be a direct public import and a direct import-all. It recursively
collects axioms for every originating declaration, with only `propext`,
`Classical.choice` and `Quot.sound` allowed. It emits per-declaration JSON,
per-origin counts and one aggregate summary. This is an appropriate audit
design for the contribution, provided the exact program actually succeeds
in the fresh accepted run.

No controller or checkout repair was performed by this reviewer. The
checkout is a sparse partial source view; its index status is not evidence
of deleted repository content. Final evidence must compare the accepted
Git tree and build inputs with the reviewed source, rather than infer
provenance from that local index.

## Final compiler and evidence acceptance

Pending receipt and independent inspection of all of the following:

1. The exact final source commit, hosted CI run URL and attempt, and
   compatible dependency-checkpoint provenance.
2. Successful fresh elaboration of every owned implementation root and
   the audit root under the pinned controller and contribution manifest.
3. The complete audit transcript and its per-origin/per-declaration
   counts, visibility/kind checks, and recursive axiom summary.
4. A source comparison confirming that any compiler-driven edits made
   after this review preserve the reviewed statements and proofs.

Until these checks are recorded, this report gives mathematical source
acceptance only and must not be presented as completed Lean acceptance.

## Initial reviewed source fingerprints

SHA-256 hashes of the files read for this first source review follow.
Final CI evidence must either match them or identify and review subsequent
source changes.

```text
36686f3fefa07598d42ad05ac1bf761678fe9922d300c633e5168177dd3bca89  ActualClockRank.lean
d8aa5868b51a7bbdc23a8b0ce230ef7e9e323e671bac993454557345adad57e2  ActualClockTangents.lean
1eebab3609d57741c7023750edcaf3cbab8d9c256f8ff6e7cca52ecba6b7bad8  ActualClocks.lean
5fb4b181c02355fb4bfa55203b4e7a0385f111bcfefbec8dd3f2d51bb7e4afd2  Audit.lean
c8400d5d4863209f3fd726c50ec86404e60b5422f8fa232c13030bf4dba8360c  ClockContinuity.lean
931dee87905fa026051a523d18cc8773198bebe9bd31709c4ade6a5ee6f8e646  ClockCutoff.lean
54222ef95b39ad355c47e4f5784294674d8c316253541f4d20ecdbdeaf9d2949  ClockGram.lean
b19a4ad2fbd961132154bf99eb81c43df49043825928495ba95639b96813bfd0  ClockObservation.lean
f0c65891310cd0ad56b35ea995d9d568c2e8912692ad3b774d5d7d154d1cb5c2  CompactFieldLift.lean
eee369a62508a4ff0e248a09628f6228dc44a1fc7d1c505c35d84ff8ab394190  DiscCentre.lean
d7c6bc3a18d325fc8183c8f1a20958016e1a2fe28a8f6478a9e43a03b5c9bfc3  KernelContinuity.lean
4d4bb57c3ce47f3e11bad9704af19f31df0e7b7d50883fd0b7018fc55fc7e932  Main.lean
d32e2327eb190d83911a4d5710762f343d423c7cc9d01095c05510bd3af4a2b5  MovingClockWindow.lean
65f08e54874eeb25cb2e3793065955432c9df2147d5b39939ab614f8355114bb  NormalizedSlices.lean
f9f07b8b1217335c1a3cc204c1490ae16f532937907d056adc0b32051731153e  OriginalClockRank.lean
f533f78473e6c12728c8f6d8d519c1d94fae241d5dcf5d4be9b417edf737765e  OriginalDiscRegularCore.lean
54e21dcfcf55c028651b0f6561c13ee8d107caaaaf70a7dd1c476c0c979e80e4  PhysicalPullback.lean
```
