# Independent ownership and original-consumer preflight

Reviewer: the session's coordination subagent, independently of the
implementation authors. Date: 10 December 2026.

This is a source review and ownership check. It is not a successful Lean
compiler receipt, an exhaustive executed axiom audit, or acceptance of the
complete blueprint action.

## Original action and ownership

The inspected baseline is main
`30dfdad5fc88cc08436c3f1e4a98f24134aad287`.
The sole claimed action is
`continuation-maps--breaking-sliced-inverse`.
Its unchanged contract in `blueprint/milestones.json` asks for one positive
inverse bound and one later neck, common to the finite allowed breaking
carriers, for the exact centre derivative restricted to the same physical
one-phase slice at the original weight.

Current open issues, open PRs, and the most recent 100 repository discussion
comments were checked. No competing claim to this exact action was found.
The coherent-corrections owner explicitly excluded the inverse and finite
carrier predecessors and invited separate work on them in
[issue 192, comment 7569363215](https://github.com/gexahedron/unit-vector-flows-lean/issues/192#issuecomment-7569363215).
The old broad coordination phrase about sliced inverses belongs to earlier
local-S work. Existing ordinary and local-S inverse modules remain untouched.
Root subsequently published [claim 210](https://github.com/gexahedron/unit-vector-flows-lean/issues/210).

The following tempting ready-frontier alternatives already have owners:

- Base-stage index-two breaking: PRs 101 and 165.
- Original common local-S compactness selection: PR 151.
- Bubbled boundary limits: the active Quadradot classification lane and PR 189.
- Ordinary broken and disc boundary weights: the cbf0f lane and PR 13.
- Relative universal surjectivity: newly published claim 209.

## Exact phase and correction consumer

The coherent-correction source inspected is PR 193 at
`ffd0d8cbefd46a9983df55c9f03e3f8ea9d3b5ea`.
Its `FramedSliceInverse T phase`, in
`JainFirst/Unconditional/ContinuationCoherentCorrections/Framed.lean`, asks for:

1. A positive bound and a neck at least `T.start`.
2. A continuous linear map from the original `StripLp 4` target into the
   original weighted source of `T.frames` at every later neck.
3. The exact equality `D.comp Q = id`, with `D` the centre derivative of
   that same `sectionMap`.
4. The exact equality `Q.range = phase.ker`.
5. The original source operator norm bounded by the chosen common bound.

The right-inverse and exact-range clauses already imply injectivity of `D`
on the phase kernel. No extra injectivity premise is needed to obtain the
restricted equivalence. The existing main module
`ContinuationBreakingIndex/RightInverse.lean` defines
`sliceEquivOfRightInverse`, preserves the supplied inverse pointwise, and
proves its exact norm equality. Reuse this construction rather than
selecting another inverse.

PR 193's main theorem uses precisely
`continuousRetainedPaperFrames`, not the earlier independent
`retainedPaperFrames` selector. `OriginalFrameData.ofFrames` only reindexes
this same family. Its phase is `physicalPhaseExtension` of the supplied
`OriginalPhysicalPhaseSlice` on those exact tubes. Increasing thresholds
retains each original tube, plane, section, state, and physical phase.
No continuity of the inverse family is required by that consumer.

The phase consumer was compared at its older dependency pin `25f9fa20`
and the current primary phase candidate
`22ae26adfe77c13985f3ca9af270aec517201d19`. The complete
`OriginalPhysicalPhaseSlice` record and generic native gauge contracts are
byte-identical between these pins. The checked surrounding changes are
name-resolution and proof elaboration repairs. In particular,
`PaperPhaseContract.lean` only adds the
`ContinuationBreakingPreglue` namespace opening. These source comparisons
do not confer compiler acceptance on either upstream PR.

The record retains the normalized compact physical covector, its fixed
physical phase, the functional on the exact original weighted trace space,
the full-region physical pullback, closed codimension-one kernel, and local
continuity through the original equation gauges. Nonzero scalar phase
alone does not establish a uniform Floer inverse.

## Independent algebra review

Reviewed source:
`JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Algebra.lean`.
SHA-256:
`a2a1fc7e5ffadfdf13974f4251a5afaab6e5f8416c242899164273c6abf1504c`.

Source review: **PASS for its stated generic implication**.

The general finite-phase theorem reuses the already established quantitative
kernel lift and projection. A full right inverse and an approximate physical
column are used to construct an exact lift into `ker D`. Surjectivity of the
phase restricted to `ker D`, together with the independent kernel-dimension
upper bound, gives injectivity. The projected inverse has exactly the phase
kernel as range, the augmented map is invertible, and the original explicit
norm bound is retained. The scalar specialization gives kernel rank one.

No phase-slice inverse, augmented inverse, or desired index conclusion is
assumed. This is a genuine generalization of the prior two-phase algebra,
but it remains an algebraic supporting result: the physical hypotheses for
the continuation preglue must still be constructed. Compilation and the
actual originating-declaration audit are pending.

## Required physical attachment

Before the original action can be accepted, its native construction must
provide the following data on the identical retained family:

- The derivative must be literally `fderiv` of the restored continuation
  section at zero. The generally nonzero preglue residual must not be
  removed by substituting another equation or ordinary zero-H operator.
- A uniformly bounded full right inverse must come from actual completed
  local operators and native cutoffs at the original weight.
- Reverse cutoff estimates must prove that the full kernel is finite and
  has rank at most one. The continuation component has kernel zero; the
  autonomous component contributes its one translation direction.
- The same compact normalized physical phase must give the uniform scaled
  functional bound and an actual patched translation column with vanishing
  derivative defect and phase response tending to one.
- The final consumers must cover all nine required paper constructors,
  both breaking signs, both moving directions, the empty stage, and the
  complete finite allowed carriers. Common constants precede the breaking
  and neck quantifiers.

Onto-ness alone does not determine the kernel dimension. A kernel rank
premise, approximate column, or local patch comparison left as an input
cannot be presented as construction of the complete original action.
The existing open phase and finite-carrier prerequisites remain explicit.
No mathematical statement, hypothesis, witness, prerequisite, manuscript,
or frozen blueprint record is changed by this review.
