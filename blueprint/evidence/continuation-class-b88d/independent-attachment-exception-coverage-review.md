# Independent audit of original packed attachment coverage

Reviewer: claims_audit.
Date: 2026-12-10.
Scope: read-only audit of the actual all-site packing/extraction contract and its stored attachment sets. No implementation or branch mutation is part of this review.

## Finding

The released actual maximal all-site producer does **not** export a theorem saying that every point of every final `P.attachment` is represented by a child chart. The relevant conclusion cannot be obtained just by unpacking its present fields.

The reason is structural, not a missing convenience lemma: the admissible final packing contract is preserved when its finite attachment sets are enlarged, without changing its original maps, physical affine charts, sequence, frozen labels, terminal curves, cardinality, or maximality assertion. Additional points can therefore be harmless exceptions of the convergence contract rather than actual child locations.

The existing “all-site” surjectivity theorem concerns all original concentration sites of the selected level packet. Its index type is the original site type `ι`. It does not range over the later finite exception sets inside every bubble chart.

This does not identify a mathematical error in the paper. It identifies a distinction that the remaining formal class-conservation argument must respect: represented child locations are controlled by relative chart geometry, while the stored finite exceptions may also contain regular points whose regularity has not been retained in the output.

## Exact source snapshot

The following sources were read by immutable blob and then checked against the Git tree of integrated main `d9f78364c73ef0cad30deb0d00dab165621400d4`. All fourteen are unchanged there from the contribution's original base `9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec`.

All paths in this table are under `JainFirst/Unconditional/ContinuationBubbles/`.

| File | Exact reviewed blob |
|---|---|
| MaximalPhysicalPacking.lean | `f786122df317a8ca136240d0016b4fe7271f362f` |
| TreeFootprintBudget.lean | `3e213c278243ea6d5f7d1ec2940db264f6755b2f` |
| FrozenPayloadPackingTrimmed.lean | `80f8b0e6894a17d21f947233b54571a6baad1f60` |
| FrozenPayloadPackingTrimmedMaximal.lean | `50c5524b39ecc6c33fb4ff0002ff31ed5a2135a7` |
| FrozenPayloadPackingTrimmedAppend.lean | `dc63fa92e27aee7823c822de180ea924a8d73005` |
| FrozenPayloadActualMapMaximal.lean | `c2cb29e5b9f96b911911b68bb6f590c2984f255c` |
| FrozenPayloadActualMapMaximalReadback.lean | `c6b3515027abf9e3ee7d6961810a8a539fbba229` |
| FrozenPayloadActualMapMaximalSites.lean | `9d9baf0d31f19b0d777f4fde55dfb816e4cc8336` |
| FrozenPayloadActualMapMaximalInsertion.lean | `19894e80f33bd411c743e660deb438ad2d5d31d1` |
| FrozenPayloadActualMapMaximalDescendant.lean | `1fc7391eb432578e35a01b51de713ef2f21b440f` |
| FrozenPayloadActualMapMaximalComparable.lean | `515235404f96b3a8eb99c2e697ba86574a045e2e` |
| CylindricalBubbleAllSitePacking.lean | `6f710588d9bb39b610dcbcbeba871fa68eed4cd9` |
| CylindricalBubbleAllSiteExtraction.lean | `41299554bf71540c1bf67a180b3db462162f7da0` |
| CylindricalBubbleAllSitePaper.lean | `609c6fd62e2ca9f53840c54958a4341378d502b5` |

## What the actual producer supplies

`CylindricalBubbleAllSitePacking` stores the original finite selected-site seed and proves `seedAttachment : ∀ i, seed.attachment i = ∅`. It then stores a possibly larger final `packing`, trimmed payloads, a literal seed-retention certificate, cardinality, actual chart shapes/readbacks, and cardinal maximality.

The final attachment sets are not constrained by `seedAttachment`. That field concerns the seed, not all final charts.

The final pack is obtained through `retained_cylindrical_maximal_actual_map_packing` and ultimately `exists_maximal_frozen_actual_map_packing`. In the latter, the exact admissibility predicate is existence of:

- a `FrozenPayloadPackingTrimmed Q`;
- a `FrozenPayloadTrimmedPackingRetains R` from the fixed seed;
- `FrozenPayloadPackingActualMaps level a R`.

The actual-maps structure contains native shapes/anchors and, for each chart, `NativePhysicalAffineMapReadback` away from its stored finite attachment set. It has no reverse child-coverage or minimal-exception field.

The cardinal maximality predicate bounds the number `N'` of any admissible extension. It does not minimize exception sets. Enlarging a final attachment set changes no chart count, so this maximality statement supplies no restriction against harmless additional exceptions.

## Why the root-surjectivity theorem is different

`FrozenPayloadActualMapMaximalSites` proves:

- selected seed roots are surjective from the original site enumeration;
- `retainedRootIndex` picks the precise preserved original chart for each original site;
- `root_surjective_of_enumeration` gives `Surjective Q.root`;
- that particular retained chart keeps the original map, domain, physical center/scale, marked value, and selected clock;
- its original physical readback holds away from the final `P.attachment` for that chart.

These are valuable exact same-source statements. Their quantifier is `∀ j : ι`, where `ι` is the full original concentration-site type. They do not prove

`∀ parent z, z ∈ P.attachment parent → ∃ child, ...`.

The last readback theorem explicitly retains the final attachment set as its excluded set rather than characterizing it.

## Exception enlargement preserves the actual contract

This is a source-level mathematical argument from the inspected definitions, not a newly compiled Lean theorem.

Fix an admissible final pack `P`, its trimmed payload `Q`, retention `R`, and actual maps. Choose arbitrary finite sets `Z j` with `P.attachment j ⊆ Z j`.

The following facts hold on the **same original clock**, without a subsequence:

1. **Pairwise chart geometry survives.** The inductive `BubbleChartPair` has a distant case and two child cases. Each child case stores a genuine relative center limit, scale ratio tending to zero, and membership of its one attaching coordinate in the relevant finite set. Replacing that set by a superset preserves the same witness. The definition has no converse asserting that all members are generated by such witnesses.

2. **Original area readback survives.** `NativeTrimmedFootprintReadback.enlarge_exceptions` explicitly restricts the good compact tests from `S \\ P.attachment j` to `S \\ Z j`. Its `trimmed` theorem then supplies the native-test and native-test-area fields for the new trimmed exhaustion. The complete native domain, terminal map, integrability and positive whole-curve area are unchanged.

3. **Original map and jet readback survive.** `NativePhysicalAffineMapReadback.enlarge_exceptions` explicitly restricts smoothness, local uniform values and all local jets to the smaller good set. It changes no sequence, center, scale, map, or source domain.

4. **Shapes and root anchors survive.** Their definitions refer to the unchanged physical affine chart, native domain, original level shifts and root data, rather than minimality of the exception set.

5. **The seed-retention certificate survives.** `FrozenPayloadTrimmedPackingRetains` stores one original selector, an injection of seed indices, and exact equalities for sequence, center, scale, domain, map, root, and marked value. It has no attachment field—not even a reverse coverage requirement. The same equalities therefore apply after changing only final exception sets.

6. **Cardinality and maximality survive.** The size remains `N`, and `FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N` depends on the fixed seed, threshold, level data and numerical bound, not on the chosen final exception-set representation.

Consequently, a final pack with enlarged exception sets is still admissible with all the same advertised original geometry and analytic data. The `CylindricalBubbleAllSitePacking` structure can retain the original seed and its empty seed exceptions while using this enlarged final pack.

The implementation already uses this flexibility: `FrozenPayloadPackingTrimmed.appendAtRoot` accepts arbitrary finite `Z` containing old and new-child exceptions, and the actual-map insertion proof transports both old and new readbacks using the explicit enlargement lemmas.

For a nonempty native chart one may select a point outside the finite represented attaching-coordinate set and add it as a new exception. Such a point need not be a child location. If it was outside the original exception set, the original readback already controls it; adding it merely discards that usable regularity from the advertised good domain. This is precisely why harmless exceptions and actual child locations cannot be identified without a stronger invariant.

## Same-clock retention and its limits

`CylindricalBubbleAllSitePacking.sequence_exact` identifies the final original indices as

`A.ordered.subsequence ∘ (P.τ ∘ P.retains.select)`.

`NativePhysicalAffineMapReadback.refine` and `NativeTrimmedFootprintReadback.refine` preserve the same exception sets while composing the sequence and affine parameters with one strict selector. `FrozenPayloadTrimmedPackingRetains.refineOriginal` likewise composes the existing original selector and preserves the literal maps, domains, labels and marked values.

Thus clocks and actual maps are already controlled. Refinement alone cannot repair missing exception coverage: it preserves the same stored finite sets. A forward relative-center limit stays a forward witness, but it does not classify unused points of those sets.

`CylindricalBubbleAllSiteExtraction` stores the chosen pack, the matched forest, root/payload identities and the same original-index equality. Its assembler consumes root and four nearest-neck mark equalities. Those inputs concern existing charts and existing nearest relations. They do not add a quantifier over every stored attachment point.

The complementary nearest-parent retention audit may preserve useful forward rows from that assembler. That is a distinct, valid improvement; it does not imply the reverse coverage statement considered here.

## Existing residual exclusion lemmas do not manufacture the missing classification

Three relevant inspected statements are:

- `FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement`;
- `FrozenPayloadActualMapPackingCardMaximal.no_positive_descendant_residual_on_native_complement`;
- `FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal`.

They are genuine maximum-packing exclusion tools. However, each takes an already produced `NativeTrimmedPayloadChart C`, together with its actual original map readback, fence, shape and root/descendant anchor. The comparable theorem additionally receives its scale and ancestor-lens conditions.

They do not start from an arbitrary stored exception `z`, construct a charged original rescaling if convergence fails there, or return local uniform convergence at that point. Supplying such a genuine candidate from a hypothetical singular leftover point remains an analytic producer step.

It would therefore be circular to call these exclusion lemmas with an assumed terminal chart and describe that as having classified all attachment points.

## Relationship to the occupied ghost exceptions

The sibling paper audit has separately identified a lower-level intermediate-lens theorem that retains provenance of its finite ghost exception set, and upper wrappers that discard those witnesses. That is potentially bounded useful work: retaining genuine finite-lens source classifications may identify the old chart behind each nonzero excluded lens point.

It is distinct from this audit's conclusion. An intermediate-lens finite set produced by a specific geometric classification is not automatically the same object as every arbitrary final `P.attachment`. Its source-classification theorem cannot be silently promoted to coverage of all packed bubble exceptions.

This report does not independently certify the sibling's exact lens theorem; that provenance-retention work has its own source review.

## Honest next theorem and remaining obstruction

A useful stronger theorem would classify each **native-domain** stored attachment point by one of two genuine alternatives:

- it is an attaching limit of an actually represented child/descendant, with the precise relative affine limits and same-clock payload;
- the original maps have full relative local uniform control near that point, with the actual boundary label where appropriate, so it can be filled or capped without losing class.

Points of `P.attachment` outside the native source domain can be irrelevant to the source cutting problem; the current basic packing structure does not require every exception to lie in the domain. A blanket coverage statement should not accidentally quantify them as genuine nodes.

Another possible route is to construct a normalized exception-set version of the actual maximal packing, retaining all original maps, clocks and terminal data while proving that only genuine nonregular attachment sites remain. That would be a new producer theorem, not a consequence of merely renaming the stored finite set.

Neither alternative has been implemented or asserted proved in this audit. No bounded field-projection proof of the required reverse coverage was found. New occupied clean-lens local uniformity and vacant padded-mass control are real progress, but their domains explicitly avoid the remaining sites and do not by themselves establish the missing regularity alternative there.

The leaf theorems' hypothesis `P.attachment i = ∅` therefore remains stronger than “this forest node has no represented children” under the existing output contract. Removing it by finite bookkeeping alone would be unsound.

The full level-class-conservation action must remain Open until the relevant original-map coverage/regularity bridge and recursive class surgery are actually supplied.
