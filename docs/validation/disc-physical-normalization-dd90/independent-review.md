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

The renewed source review below covers the source set identified as commit
`1dcd30b9d792f287a592cccef8cc72c30a746708`, together with the provisional
manuscript synchronization. It preserves this mathematical verdict.
Compiler and raw-evidence acceptance remains pending.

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

## Renewed source review through `1dcd30b`

This follow-up was performed by the same independent reviewer, without
editing Lean sources, the manuscript, the mathematical registries or any
build gate. The reviewed current source set is identified by the
coordinator as proof commit
`1dcd30b9d792f287a592cccef8cc72c30a746708`. Its local SHA-256 fingerprints
are recorded below for the later exact-run provenance check.

The earliest published complete source tree supplied for comparison was
`0335c88d011e51d5e0980b0086a41b872fa48b97`. Its files were supplied in a
separate directory after the coordinator fetched them from GitHub and
verified their Git blob identities. I independently compared their
SHA-256 values with the initial fingerprints above. Only eight of the
seventeen files match that initial local snapshot: `Audit`,
`ClockContinuity`, `ClockGram`, `CompactFieldLift`, `DiscCentre`,
`KernelContinuity`, `OriginalDiscRegularCore` and `PhysicalPullback`.
Some early elaboration repairs had already been made before the first
complete published tree. Therefore this is not claimed to be an exact
byte-for-byte diff from every initially reviewed file.

For the other nine files I renewed the full current-source reading:
`ActualClocks`, `ActualClockTangents`, `ActualClockRank`, `ClockCutoff`,
`ClockObservation`, `Main`, `MovingClockWindow`, `NormalizedSlices` and
`OriginalClockRank`. I also reread the changed `ClockContinuity`,
`KernelContinuity` and `OriginalDiscRegularCore`. The five files unchanged
from the initial fingerprints remain covered by the original review.
This closes the review gap that would otherwise arise from relying only
on the available published-tree diff.

I inspected the complete published `0335c88` to `99aa262` diff and the two
subsequent smoothness-order edits through `1dcd30b`. The written theorem
and definition statement blocks agree between the published trees; the
diff changes proof elaboration, notation precedence, imports and explicit
type information. More specifically:

- The clock-geometry repairs expose the same ambient membership,
  finite-product coordinates and linear-map compositions explicitly.
  `discClockFormula_eq_actual` still follows from the same midpoint
  equality; applying that equality with `congrFun` does not replace the
  geometric formula. The derivative-chain proof still uses the original
  disc, Hamiltonian flow and ambient inclusion.
- The explicit `include hTube` directives retain the intended original
  tube equality in the helper theorem context. They introduce no new
  premise in `Main`: `NormalizedSlices` still obtains that equality
  directly from `W.trine` and discharges the helper's geometric input.
- The Cayley-core proof now exposes function application and neighborhood
  membership when applying continuity, and qualifies the neighborhood
  theorem. Its open physical window, positive-scale and regularity
  conclusions are unchanged.
- The compact-moment continuity proof explicitly unfolds pointwise
  bounded-continuous application. The fixed and moving cutoff continuity
  proofs give their composed maps and the zero map explicit types.
  The two final `(n := ∞)` annotations select the already intended
  smoothness order of `ContDiffBump.contDiff`; they do not strengthen an
  input hypothesis or change a conclusion.
- The local `Q` and `X` notation receives an explicit argument precedence.
  The actual measured row, original source type, physical normalization,
  literal kernel and `W.trineSourceMap` definitions are unchanged.
- `KernelContinuity` imports the original generic definitions with
  `import all` so that its existing Neumann/projection formulas can be
  reduced. Its mathematical hypotheses and conclusions are unchanged.

The updated application still discharges all clock-rank, compact-source
lift and observation-continuity premises. It still covers every original
face and every positive scale, and still proves the full-region physical
pullback. No PDE inverse, approaching-strip gauge, coordinate producer,
replacement representative, source norm or physical tube has appeared
as a new application premise.

The exhaustive audit source is byte-identical to its first reviewed
version. A renewed static comparison still gives sixteen implementation
origins matching the contribution manifest and 158 distinct required
public heads, with no `sorry`, `admit` or `sorryAx` token in the sources.
These findings retain their static-only status until the audit root and
all required fresh roots pass on the exact accepted source.

### Current reviewed source fingerprints

```text
d1646790078a81d9343b904c1960bc90eb2c9744d1a52f76dd98346160fd6de4  ActualClockRank.lean
b9f20e9321c03f630775b8e4915e2685e95211cec20f9a12c16ef4f96808f154  ActualClockTangents.lean
14c4fd0fdc799a26222f58e150ff26db7c6eb4b538e1f2c33073d1fbe5167e88  ActualClocks.lean
5fb4b181c02355fb4bfa55203b4e7a0385f111bcfefbec8dd3f2d51bb7e4afd2  Audit.lean
2b553a368f1949250027d3dc609c19f64a33c4529b7f4ed5babd7939ca879ee1  ClockContinuity.lean
aaeeb402aa58f3d0dfe1617fad9fccfebdfa273c0b96149ab43cdd998c2097d2  ClockCutoff.lean
54222ef95b39ad355c47e4f5784294674d8c316253541f4d20ecdbdeaf9d2949  ClockGram.lean
807df794902788a019b9803e3c341b0c720181bdd4a5a89daf7bcc8d6403cad2  ClockObservation.lean
f0c65891310cd0ad56b35ea995d9d568c2e8912692ad3b774d5d7d154d1cb5c2  CompactFieldLift.lean
eee369a62508a4ff0e248a09628f6228dc44a1fc7d1c505c35d84ff8ab394190  DiscCentre.lean
531770303e813099cb12f449c97cde79ffb913723e70bc61fa194dc1ba6dd07a  KernelContinuity.lean
fc945ec25472bdf481868d5de2a14d658959e0a7ecfc50e8aacf38a1e16775ec  Main.lean
fac35da2d5861b4a3149c290e70527d6c12e48aee8406727026fce6be7e1b4b5  MovingClockWindow.lean
d4e0f0613028974844d459938ee63ad8369c91fc382f075af2a9038b8836b641  NormalizedSlices.lean
013bbfd4a0010c404ac79facbee92534aa1a270d234b7299b775f403da38c9df  OriginalClockRank.lean
21f519ee4197c79d0e053fa56b254f4ad9da9014bfae8c664932ed548fdf13dc  OriginalDiscRegularCore.lean
54e21dcfcf55c028651b0f6561c13ee8d107caaaaf70a7dd1c476c0c979e80e4  PhysicalPullback.lean
```

## Provisional manuscript and reference synchronization review

I reviewed the actual proposed TeX and PDF under `paper-draft`, the
`manuscript-scope.patch`, `math-references-publication.json` and
`reference-search-review.json`. An independent diff of the repository's
baseline TeX against the proposed TeX reproduces the supplied patch
exactly: it consists of the two scoped edits in the paragraph labeled
`par:disc-gluing-hypotheses`.

**Mathematical scope: accepted as proposed synchronization, conditional on
the implementation's eventual compiler/evidence acceptance.** The first
edit describes the actual construction by pairings with the original
node and scale velocities, multiplied by the gluing scale, read in the
same native frame and multiplied by compact cutoffs. It states exact
pullback, closed kernels, continuity in retained source identifications,
and locally continuous projections onto the transported kernels. These
are the reviewed implementation's conclusions. It does not claim the
stronger, unproved physical-domain topology statement discussed above.

The same paragraph explicitly leaves the actual centre derivative's
restricted isomorphism and the inverse upper bound unproved. It keeps
the required bound `Mε² √ε → 0`, the absence of a scale-uniform inverse
assumption, and the distinction between ordinary-disc obstructions and
the local vertex row. Thus the normalization result is not being used
to close the open analytic inverse action.

The second edit distinguishes the completed construction of a physical
normalization family from the still-required producers of normalized
gauges for approaching strips and their exact tube coordinates. D2
continues to require the same marked representative, full ends, actual
region, same kernel, zero equation, and quantitative-entry rate.
Qualitative value convergence still does not supply the rate with a
growing inverse bound. The subsequent correction and continuity
arguments remain explicitly conditional on D1 and D2.

**PDF and search-reference checks:** I independently extracted the
baseline and proposed PDFs, normalized their search text, and reproduced
all 88 existing search records in `reference-search-review.json`. There
were no differences from the recorded old or new hit pages, and each
updated range contains its relevant new hit. The proposed PDF has 87
pages. The new physical-normalization search occurs on page 18; the
round-disc regularity search occurs on page 69.

The eight changed existing references consist of seven one-page range
extensions and the move of the single-page round-disc reference from
68 to 69. They are `r-shear`, `r-graph-counts`, `r-polar-caps`,
`r-relative-surgery`, `r-actual-trace-area`, `r-round-discs`,
`r-incoming-area-periods` and `r-trace-geometric-maslov`. Apart from these
page adjustments, the manuscript hashes, the one new normalization
reference, and that action's corresponding note/reference list, the
reference metadata comparison shows no unrelated changes.

The previously supplied `normalization-page-18.png` showed an earlier
wording and was stale. I did not use it as final rendering evidence.
I rendered pages 18, 19 and 69 directly from the current PDF and inspected
those current images. Page 18 contains the final scale-multiplied-velocity
wording and both open-obligation statements; the text and equations are
legible, with no clipping or overlap in the changed section. Page 19
retains the conditional correction and positive-scale block-inverse
argument. Page 69 begins with the round-disc regularity lemma at its new
reference location. The inherited page style was not modified.

I verified that the proposed metadata's PDF and TeX hashes match the
actual reviewed files. The complete draft identities are:

```text
bcd253439e0ab22bd33efc20ad8798067f615df160c1786b584501172913d2bb  s2_flows_bridgeless_graphs.pdf
808069666cea4a20a0773eafb86008e5cc84736c5e0922195c576ebd7ad67308  s2_flows_bridgeless_graphs.tex
1f1000d5456d21bbed64ae7f59b1bae03443ee3fa3569fcf19fd5beb0b691b69  manuscript-scope.patch
87e654b4348ca4fb3b058f072a770715ae77dfb64836e9c8ef395e3b59f33c65  math-references-publication.json
702037761692eea2057dd304e7a0bc9a4049b79f617929be3454be45d8914d8c  reference-search-review.json
```

## Evidence status after the renewed review

Compiler and raw-evidence acceptance is still pending. The coordinator
reports that later hosted runs compiled additional geometric roots, but
the latest run still has downstream failures. I have not treated that
partial progress as success of the contribution. No full original fresh
receipt/audit packet has been independently accepted by this reviewer.

I read the separate review of the read-only evidence exporter for context.
Its acceptance as an extraction worker does not accept any proof source
or imported artifact. The final successful source identities, original
run and attempt, checked commit, complete fresh-root receipts, inherited
input provenance and exhaustive axiom transcript remain to be checked as
specified in the earlier evidence section. Any additional source changes
after the current fingerprints also require review.

## Pending addendum: source `1a37992` and consumer README

The source set recorded by `publication-state.json` as
`1a379926a85687113606a197180c05b306cbc93e` was reviewed after the
`1dcd30b` source review. Fourteen of the seventeen Lean files still match
the `1dcd30b` fingerprints above. The three changed files are:

```text
321f831a9b82ca71a2e609e1cb98dccdb5394e7598f8296ed42ed88a3bbcf096  ClockCutoff.lean
2e87f94c84e09079e62d22d769e0fb895942220878e180b2e1bacc70620965ef  ClockObservation.lean
f62176c0750905ff621c594f46133ced7f00fc6def7eeb9bf13af0977beb1fa1  MovingClockWindow.lean
```

In `ClockCutoff`, the only change replaces the smoothness-order argument
`(n := ∞)` by `(n := 0)` when deriving continuity of the bump. Reversing
that single change reproduces its preceding SHA-256 exactly. This uses
only the regularity needed by that continuity step; the actual localized
clock's smoothness theorem remains unchanged.

In `ClockObservation`, replacing "compact averages" by "compact moments"
is the only change, also verified by reversing that text replacement and
recovering the preceding SHA-256. "Moments" describes the unnormalized
physical integrals more precisely. No definition or theorem changes.

I reread the complete updated `MovingClockWindow`. Its repairs give
positivity of `1 + ε` directly, remove redundant post-simplification
tactics in the dilation inverse laws, explicitly reverse the upper-side
absolute difference, and expose the same inverse-dilation reductions in
the support and continuity proofs. The smooth-clock proof now types its
embedding, clock composition and constant scalar separately before
combining them. Its bump-continuity step also uses `(n := 0)`. These
changes preserve the actual dilation, cutoff, scale-multiplied fields,
support bounds, all-positive-scale quantifiers and conclusions. They do
not weaken smoothness of the fields used for source lifts or add a
continuity premise.

I also reviewed the new pending `README.md`, with SHA-256
`ba39f36960d01dfd9f1c00501b49af9eb5c087307edf447a95e20733979899b9` at
the time of this reading. Its consumer table names the same selected
definitions; its continuity description correctly uses the retained
source identifications and exact transported kernels. It explicitly
keeps the restricted Floer inverse/growth, approaching-strip gauges,
exact-coordinate and quantitative-entry obligations separate. It does
not use the optional generic physical-domain continuity lemma as an
instantiated theorem for `W`, and it accurately marks final compiler and
evidence acceptance as pending.

One minor wording correction was requested from the coordinator: the
sentence saying that every original regional "state" belongs to the
physical domain should refer to the **physical map of** every such state,
because `physicalDomain` is a domain of maps. This does not expose a
mathematical implementation gap; the exact map-membership theorem is
already proved.

This addendum preserves mathematical source acceptance only. The
coordinator reports that the ninth hosted run
`48865980899`, job `150269266565`, still failed downstream and was
packaging its diagnostics. This reviewer has not accepted that failed
run or any raw compiler/audit packet. Final fresh-root and raw-evidence
acceptance remains pending, and subsequent repairs require their own
source check.
