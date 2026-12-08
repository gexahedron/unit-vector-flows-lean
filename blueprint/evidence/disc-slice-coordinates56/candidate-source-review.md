# Candidate original-contract source review

**Decision: SOURCE PASS; current scoped CI, fresh strict compilation,
exhaustive axiom audit and executed-artifact acceptance remain pending.**

Reviewer: `decay_completion`. Date: 2026-12-08.
Candidate source commit: `cc8ec0f35701915c9795da2633935cfa0233fdfa`.
Action: `collar-coverage--disc-slice-coordinates`.

This is an independent mathematical/source review of `InverseGeometry`,
`Inverse`, `EndCoordinates`, `Main` and `Consumer`, including their use of
the retained original completion and end interfaces. The reviewer authored
`Decay.lean` and `Completion.lean` and makes **no independent-review claim**
for those files. Their separate cross-review remains necessary. The reviewer
also authored the promotion checker; this document does not independently
review that checker or certify an executed promotion.

## Exact source and contract bindings

Every reviewed file below was read at its current contents and checked to
equal the corresponding blob in the candidate commit. Paths are relative to
the repository root.

| Independently reviewed source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscSliceCoordinates/InverseGeometry.lean` | `a538655228bdc2a906bc7fe877511cbd1c976277b3081ee51dc3c20f7b198530` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Inverse.lean` | `796d1988af5a4d327a644d83d93ceabf60d8b1fde0fdd269def002bcda06e721` |
| `JainFirst/Unconditional/DiscSliceCoordinates/EndCoordinates.lean` | `3fd4d26cc44a600fb4cb062cd0e323d252e8df698039421347379df42e90228c` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Main.lean` | `fa46557f8bd7564beff46dd69aac33ff0750bc70948d8c515da6eae492d279db` |
| `JainFirst/Unconditional/DiscSliceCoordinates/Consumer.lean` | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |

The preserved `original-action.json` has file SHA256
`7f01229df9accff23737af7144a1aa78353fbfea9dc2420b7b17b319b82d3ea5`
and canonical node digest
`5eb306c3918ca6c7a4c1712c61b046f843023d4114fab3cabd3577e25394a62a`.
The target records in both `blueprint/milestones.json` and
`blueprint/atomic/catalogue.json` still equal that entire original open node.

For interface identity only, the authored dependencies are `Decay.lean` at
`3a40ab2da1612739a2da22d338cec6cf783bfb83de76bf3f1ccd35456cd07ab6`
and `Completion.lean` at
`1688879679ea0f4feceb403f47f8774599866f31c3a4a205953c605755c8b6af`.
These hashes identify the inputs to this integration review; they do not
convert authorship into independent review.

## Original contract: source findings

1. **The required uniform quantifiers are present.** The expanded consumer
   chooses one positive physical-distance tolerance and one positive value
   constant before every ordinary stage, full retained ordinary marked face,
   node and scale `0 < epsilon <= 1`, and before every full retained original
   local-S marked face, node and such scale. There is no nonempty-stage,
   bounded-node, restricted-face or row-dependent physical-neighbourhood
   premise. The constant is the original positive `U.bound`.

2. **The supplied inverse coordinates are constructed.** The geometry layer
   applies the accepted compact boundary-image construction to the identity
   brane and full model plane. This gives a common ambient image radius and
   uniqueness in each original full tube ball. The actual fibre difference
   estimate proves continuity. The original finite ambient formula and Gram
   left inverse prove smoothness up to the closed-strip boundary. Neither a
   pre-existing smooth coordinate field nor a nonlinear PDE inverse is
   assumed by the final construction.

3. **The same retained objects are used throughout.** The original `W`, `U`,
   positive weight, transports, complete face data, full chords and native
   same-ended strip remain fixed. The physical distance is measured from the
   literal original compactified preglue. The returned state belongs to that
   row's `FaceConformalW1p`, `Q.region` and `Q.map`, with coordinate values read
   through the same `Q.sourceEquiv.symm`. There is no replacement tube,
   smaller weight, alternative norm or newly selected ordinary/local packet.

4. **The quantitative bound has the original meaning.** `Main` takes
   `eta = min etaO (min etaT (rB / (U.bound + 1)))` and, for the supplied strip,
   `r = U.bound * dist(w.map, originalPreglue)`. Its argument yields
   `0 <= r < rB < W.radius`. The accepted exact-boundary inverse theorem and
   the original native boundary conditions give membership in the original
   trace planes. The resulting bound is the supremum of coordinate values.
   Small weighted/completed-source norm is neither assumed nor concluded.

5. **EndCoordinates uses actual original ends and first derivatives.** Its
   ordinary construction uses the original native background, original
   retained transport and actual mixed finite-feature inverse; its local-S
   construction uses the corresponding original trine background and inverse.
   Compactness is applied to the fixed row's feature image. Original ambient
   displacement decay is transferred to the already constructed coordinate
   field by uniqueness in the same full tube ball on late tails, including
   the closed-strip first derivatives. The derivative constants, inverse
   tolerance on those tails and tail cutoffs may depend on the fixed row and
   strip. They do not enter the common physical tolerance or value bound.

6. **The empty stage and local-S packet are retained.** The ordinary end
   theorem receives both `StageWeight` and the same `OriginalLocalPacket`;
   the packet supplies the empty-stage case not covered by StageWeight alone.
   The local-S end theorem uses that original packet directly. Each resulting
   decay rate is strictly greater than the original weight. No smaller weight
   is selected to make membership easier.

7. **Completion recovers the required whole map.** Main supplies its smooth
   field, exact traces, actual first-jet decay and value bound to the existing
   same-row completion bridge. The conclusion is an actual state in the
   original completed conformal source and original region, with equality of
   continuous maps on the whole compactified square. It is not limited to
   the open strip or to a formal pointwise coordinate representative.

## Review of the elaboration repairs

The changes since the earlier source review qualify the intended
`Floer.closedStrip`, open the original operator-norm instances, make the
radial inverse bound explicit, and use the correct exposed namespace and
function identities. Unused generic section assumptions are omitted rather
than suppressed; this does not add a premise to the original action.

In candidate `cc8ec0f`, the two `hValue` proofs explicitly pass through
`Q.native.tube.map 0` and then use the exact `hCentre` equality to the original
preglue. The ordinary trace proof explicitly qualifies the existing
`StageRegularity.mixedStageCompatibleCoreMap_map_mem_boundaryBrane` theorem.
Both changes faithfully express the previous mathematical argument and do
not alter a statement, selected witness, quantifier or norm estimate.

## Paper correspondence and acceptance boundary

No mathematical mismatch requiring a manuscript edit was found in this
coordinate lane. This is a coordinate and weighted-membership ingredient for
the geometric face/gluing argument underlying the paper's `eq:pair-square`
discussion. It reduces completion to the existing end-decay machinery.
It does not prove a corrected solution, a uniform PDE right inverse, a
collar, compactification or the complete Jain conjecture. The separately
reported rooted-building and particular unsubtracted-inverse-norm issues
remain separate obligations and do not require a manuscript change for this
action.

This candidate source review is favorable for the complete preserved action,
conditional on successful verification. It does not certify the current
scoped run, fresh warnings-as-errors compilation of all owned roots, the
recursive standard-three-axiom audit of every originating declaration
(including private/generated declarations), exact executed outputs, or
publication compatibility. Those acceptance checks remain pending. If any
reviewed source changes, its patch must be reviewed and this binding refreshed
before it is used for final acceptance. No proof file, status record or Git
history was changed by this review.
