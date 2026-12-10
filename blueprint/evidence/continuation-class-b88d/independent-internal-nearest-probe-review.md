# Independent review: actual internal nearest-probe geometry

## Exact source and scope

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/OriginalInternalNearestProbeGeometry.lean`, GitHub blob `22b4eb8a7607a02d48156f09eb6d26dfd52e7332` (154 lines, three public heads).

This is a source-contract and mathematical review. No compiler pass is asserted. The current 28-root verification inventory is unchanged, and the complete level-class-conservation action remains open.

The source retains the same physical packing P, forest F, native parent labels, signed physical scales, and caller-supplied strict clock σ. It does not construct a modified forest, assert nearest rows for an arbitrary forest, or assume intrusive-chart coverage as a new input.

## Sibling non-ancestry

`NativeForestNearestRows.direct_siblings_not_native_ancestor` uses the actual `F.parent` rows and `hNearest.nearest`. If inner and j are recorded direct children of parent, a native relation inner < j would force parent < j by the immediate-ancestor row, while the actual j-parent edge gives j < parent. Composition contradicts `nativeScaleBelow_irrefl`.

The orientation is correct: `NativeScaleBelow r child parent` means the signed child/parent ratio tends to zero. The two siblings may attach at different parent marks; their exclusion does not assume equality of those marks. The proof also covers the potential j=inner case through the same contradiction.

## Recovering the original parent coordinate

`direct_child_path_of_intrusive_parent_lens` first works on σ. The actual inner-parent row supplies
`(center inner - center parent)/scale parent → q`.
The intrusive old chart supplies its finite center difference from inner in units of d, while `d/scale parent → 0`. The existing relative-center composition lemma therefore gives the old chart's parent coordinate q on σ. Multiplication gives its old signed scale/parent scale → 0. No positive replacement of the actual parent scale is made.

Crucially, the proof does not apply the original forest directly to a subsequence-only relation. It calls `nativeAffineParent_of_strict_refine`, whose actual pair-separation argument recovers ancestry on the original P clock. That theorem may initially return another coordinate q'; uniqueness after composition with σ identifies q'=q. The original-clock coordinate and original-clock scale relation then feed `exists_direct_child_path_at_represented_puncture`.

The output path is `ReflTransGen (Function.swap F.IsParent) k j`: it ascends from the intrusive chart k to a recorded direct child j at the same original parent mark q. Zero steps are allowed. This matches the established `parent_path_native_relation` consumer.

## Nearest-probe contradiction

`nearest_direct_child_probe_excludes_intrusive_lens_point` chooses the represented family exactly as `{j | F.parent j = some (parent,q)}`. It derives both premises required by the existing generic probe theorem:

- Each family member is not an ancestor of inner, including after σ, using strict-refinement recovery and the sibling result.
- The intrusive old chart lies at or below a family member, using the original same-mark direct-child path and then refining its native relation to σ.

The supplied `IntermediateLensOldChart` alternatives, positive d, nonzero finite probe limit, signed scale limits, and nearest-distance inequalities all use the same σ. The generic contradiction is therefore applicable without a new selector, coverage premise, or whole-neighborhood estimate.

## Match to the actual ordered-disc constructor

The isolated source-retaining constructor `OriginalInternalDiscFenceSources.lean`, final blob `66c49fb5ccffea67aae04b1c770564882877d803`, supplies exactly the raw physical `points` and `IntermediateLensOldChart` alternatives needed here at each occupied middle width of its returned C.

For d=C.width i.1 and σ=C.select, C.inner_rate supplies the inner rate. C.ancestor_rate supplies the signed parent rate from the actual inner-parent edge. The exact signed exceptional-set membership uses the coordinate involution `compactBoundaryPhysicalOffset`; raw physical points must not be identified directly with signed points. The upper-edge transformation is complex negation, a half-turn.

This is an actual constructor-to-consumer match. It establishes exclusion of intrusive occupied-lens limits once an actual nearest probe is supplied. Finite probe selection/classification, analytic whole-junction control, finite simultaneous class cutting, and final collar accounting remain separate obligations; none is silently concluded here.

## Sources checked

In addition to the complete candidate, I read the defining types and proofs of `nativeAffineParent_of_strict_refine`, `NativeScaleBelow`, its transitivity and irreflexivity, `MatchedNativeBubbleForest.parent_site`, and the existing relative-center composition lemma. I also checked the retained original direct-child-path theorem in `OriginalForestNearestRetention.lean` (source baseline `20bccdea9295d716087cb3d3c8294d80f5c8031b`) and the generic nearest-probe/path consumer in `OriginalNearestProbeGeometry.lean` (source baseline `72894c`; parent owns its pending proof-only compiler repair). The baseline `NativeForestNearestRows.lean` source is `559c8167febbe7e7098a20576b9ba539b8c72e41`.
