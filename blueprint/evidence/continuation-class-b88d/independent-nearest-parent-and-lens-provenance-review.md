# Nearest-parent retention, occupied-lens provenance, and the remaining attachment cover

Date: 2026-12-10. Independent source-contract review for PR #245 and claim #242.
The main action `continuation-maps--level-class-conservation` remains **Open**.
This note records inspected definitions and proofs; it does not claim successful compilation of the new PR modules.

## Findings

Two useful source-geometry certificates are already proved inside existing constructors and then omitted from their public outputs:

1. The actual forest constructor chooses nearest represented parents, including the absence of an ancestor at each root.
2. The intermediate-lens constructor identifies each of its excluded points with a specific intrusive old chart.

Retaining these certificates would keep the actual packing, frozen payloads, original maps, and selected clock. It would remove information-loss obstacles. It would **not by itself** prove a neighborhood cover outside expanding child cores, establish that every attachment is a child, or finish integral class conservation.

The existing nearest-parent argument also follows an actual parent path, but its direct-child theorem exports only the final child's existence. Retaining that path is a third, finite-geometric improvement. No Lean source change is made by this review.

## 1. The actual constructor has the nearest-parent rows

In [PhysicalForestConstruction.lean](../../../JainFirst/Unconditional/ContinuationBubbles/PhysicalForestConstruction.lean), `immediateNativeAncestor P i j` is exactly

```lean
NativeAffineParent P.center P.scale P.attachment i j ∧
  ∀ k, NativeAffineParent P.center P.scale P.attachment i k → k ≠ j →
    NativeAffineParent P.center P.scale P.attachment j k
```

The theorem `native_parent_site_or_root` gives either no represented ancestor, or such an immediate ancestor together with its actual attachment coordinate and relative-center limit.

Inside `exists_matched_native_forest_from_immediate_necks`, the proof chooses

```lean
parent : Fin N → Option (Fin N × ℂ)
hnone : ∀ i, parent i = none →
  ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j
hsome : ∀ i j z, parent i = some (j,z) →
  immediateNativeAncestor P i j ∧ z ∈ P.attachment j ∧
  Tendsto (fun n ↦ (P.center i n - P.center j n) /
    (P.scale j n : ℂ)) atTop (𝓝 z)
```

Here the displayed types make the implicit binders explicit. The constructed forest literally sets `parent := parent`, `root := root`, and `bubble := body`. Its returned statement is only

```lean
∃ F : MatchedNativeBubbleForest P roots,
  F.root = root ∧ HEq F.bubble body
```

The already-existing [NativeForestNearestRows.lean](../../../JainFirst/Unconditional/ContinuationLevelClass/NativeForestNearestRows.lean) names exactly the missing two rows:

```lean
structure NativeForestNearestRows (F : MatchedNativeBubbleForest P roots) : Prop where
  no_ancestor : ∀ i, F.parent i = none →
    ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j
  nearest : ∀ i j z, F.parent i = some (j,z) → immediateNativeAncestor P i j
```

Thus the constructor's own witness supports this certificate directly from `hnone` and `hsome`. There is an import-direction constraint: `NativeForestNearestRows` currently imports `PhysicalForestConstruction`. A low-level strengthening could export the raw conjunction and package it in the higher module; importing the higher module back into the construction would create a cycle.

### Same witness versus an arbitrary public forest

This is a fact about the witness constructed in the proof. It is not a theorem about an arbitrary `F : MatchedNativeBubbleForest P roots`.

[MatchedPhysicalForest.lean](../../../JainFirst/Unconditional/ContinuationBubbles/MatchedPhysicalForest.lean) requires each recorded parent to be an actual smaller-scale attachment with the correct target mark, and each recorded root to have the prescribed filled-level mark. Its record does not require the recorded parent to be the nearest represented ancestor, or require a root to have no represented ancestor.

Consequently, a stronger producer can retain the same witness it constructs. One cannot apply that stronger existential result retroactively to a previously supplied arbitrary weak forest and assert that the new witness equals it.

### The intervening producer chain can preserve the certificate

The relevant exact pipeline is:

| Producer | Existing retained identity | Required retention change |
| --- | --- | --- |
| `exists_matched_forest_of_anchored_native_marks` in `PhysicalForestAnchored` | `F.root = Q.root` and heterogeneous equality of the exact terminal payloads | Forward the constructor's nearest-parent certificate. |
| `exists_original_rescaled_matched_bubble_trees` in `PhysicalForestOriginalExtraction` | `T.forest = F` and `P.subsequence = P₀.subsequence ∘ R.select` | Transport the certificate along `T.forest = F`; this theorem already takes the given forest. |
| `exists_original_rescalings_of_actual_neck_marks` in `PhysicalForestActualMarks` | Root, payload, and original-index equalities | Retain the certificate through its two preceding existential eliminations. |
| `exists_cylindrical_bubble_all_site_extraction_of_marks` | Returns `B.chosen = P` for the supplied actual all-site packing | Retain the stronger forest output in the paper-facing result. |

The original-extraction proof literally constructs the tree from `F` and `actual.maps`. It does not choose new curves or a new clock.

The actual all-site packing also retains `actual`, `payload`, `retains`, `gap`, and

```lean
maximal : FrozenPayloadActualMapPackingCardMaximal
  (FrozenPayloadPackingTrimmed.ofFull seedPayload)
  gap (fun j : A.Site ↦ j.1) (fun i ↦ A.ordered.centre i ∘ τ) size
```

This maximality is available from the actual cylindrical producer. It is absent from an arbitrary public `OriginalRescaledMatchedBubbleTrees` alone. Any later maximality argument must use the actual retained producer, not silently strengthen that weak tree type.

## 2. A represented puncture gives a direct child, but the path is discarded

The current theorem `NativeForestNearestRows.exists_direct_child_at_represented_puncture` assumes

- `q ∈ P.attachment p`;
- `(P.center k - P.center p) / P.scale p → q`;
- `P.scale k / P.scale p → 0`;

and concludes

```lean
∃ j, F.parent j = some (p,q)
```

The proof ascends the actual well-founded parent relation from the supplied chart `k`. In the recursive branch it calls the induction hypothesis on the actual parent of `k`. It therefore already traces the information needed for a stronger conclusion of the form

```lean
∃ j, F.parent j = some (p,q) ∧
  Relation.ReflTransGen (Function.swap F.IsParent) k j
```

This displayed strengthening is a proposed finite-geometric output, not a newly proved theorem in this PR. It keeps the original `k`, actual parent edges, and specified puncture `q`.

The path matters for quantitative use: an intrusive old chart must be related to the particular direct child whose expanding core is being removed. Existence of some child at the same point loses that association.

Useful existing pieces are `MatchedNativeBubbleForest.parent_wellFounded`, `reaches_original_root` (which retains the upward path to an original root), and `nativeAffineParent_eventual_distance`:

```lean
NativeAffineParent c r Z k i →
(∀ᶠ n in atTop, r i n ≠ 0) →
∃ C > 0, ∀ᶠ n in atTop, dist (c k n) (c i n) ≤ C * |r i n|
```

Nearest-parent rows do not say that every element of `P.attachment p` has a represented smaller chart. The direct-child theorem explicitly needs such a chart. Finite exception enlargement is permitted elsewhere in the readback interfaces, so the missing reverse implication cannot be inferred merely from the word “attachment.” The separate all-site coverage audit addresses that issue.

## 3. Occupied-lens exception provenance exists before a later constructor forgets it

[DescendantNeckRefinementNoRepeatLens.lean](../../../JainFirst/Unconditional/ContinuationBubbles/DescendantNeckRefinementNoRepeatLens.lean) defines `IntermediateLensOldChart b a d r Z`. Its `some p` branch is specifically

```lean
intrusive (p : ℂ)
  (hPoint : Tendsto (fun n ↦ (a n-b n)/(d n : ℂ)) atTop (𝓝 p))
  (hScale : Tendsto (fun n ↦ r n/d n) atTop (𝓝 0))
```

The other branches are a distant chart or an ancestor chart, and produce `none`. The theorem `IntermediateLensOldChart.refine` preserves this classification, including the same optional point, under a strict refinement.

The existing `intermediate_lens_common_old_trim_avoidance` in [DescendantNeckRefinementNoRepeatLensPacking.lean](../../../JainFirst/Unconditional/ContinuationBubbles/DescendantNeckRefinementNoRepeatLensPacking.lean) returns all of:

```lean
∃ τ points F, StrictMono τ ∧
  (∀ j, IntermediateLensOldChart
    (c inner ∘ τ) (c j ∘ τ) (d ∘ τ) (r j ∘ τ) (Z j) (points j)) ∧
  (∀ z, z ∈ F ↔ ∃ j, points j = some z) ∧
  -- eventual avoidance of each fixed compact old trim by each
  -- compact lens test disjoint from F
  ...
```

The finite set is literally the union of the `Option.toFinset` values of `points j`. Every point in that set therefore comes with a genuine intrusive old chart and its exact relative-center and scale limits.

In contrast, `exists_interior_common_finite_old_fences` in [PhysicalForestInteriorCommonFences.lean](../../../JainFirst/Unconditional/ContinuationBubbles/PhysicalForestInteriorCommonFences.lean) destructures this result as

```lean
obtain ⟨κ, _, A, hκ, _, _, hAvoid⟩ := ...
```

and retains only `insert 0 A`, its zero membership, and compact-test avoidance. The predicate passed to simultaneous strict refinement likewise retains only those fields. This is the exact place where the old-chart identities and the membership equivalence are lost.

A stronger version could retain `points`, their role certificates, and

```lean
z ∈ F ↔ z = 0 ∨ ∃ j, points j = some z
```

through the same construction. The hereditary step is supplied by the existing `.refine` theorem. This would require producer retention work; the current weaker record does not imply the displayed equivalence for arbitrary admitted finite sets.

The downstream `OriginalMovingRootOrderedBands` keeps the clock, ordered widths, separation, the actual old-chart index realizing each occupied width, `F`, zero membership, compact-test fences, and vacant-gap radial exclusion. It has no exception-provenance field.

For the signed boundary version, `signed_exception` is exactly

```lean
((B.F i).map (compactBoundaryPhysicalOffsetEmbedding top)).filter (· ∈ HP)
```

The offset is the identity or negation according to the boundary side. Provenance therefore needs transport through this actual map and filter. The mixed clearance configurations must retain their own projection and drift identities; they should not be identified with the signed boundary case without those identities.

## 4. What the two new analytic bridges establish, and what remains

The PR's source-reviewed, compiler-pending modules have the following scopes.

- `OriginalMovingVacantPaddedMass`, blob `2d79cdadd9fefda8b777d82400d7baf62a1fd8ad`, proves small mass on sufficiently deep padded cuts of a vacant adjacent band, using the original sequence and native density. Its ordered-producer corollary keeps the same returned readout. The quantifiers are **for every fixed admissible pair of cuts, eventually**; the eventual index may depend on the cuts.
- `OriginalMovingOccupiedUniform`, blob `14f53eb0878662667ed9d62cd36023be36fd5f69`, upgrades the same occupied ghost's native mass/pointwise readback to locally uniform convergence on `HP \ F`, including its real boundary. It uses the same clock and chooses no further subsequence. It makes no claim at `F`.

These facts do not directly control an arbitrary moving source-point sequence approaching an excluded occupied point. The missing geometric statement for the recursive-convergence route is a classification of points that approach a parent attachment but remain outside every prescribed expanding direct-child core.

A sufficient prospective statement would retain the same actual parent, original signed charts, finite ordered bands, and compatible child radii. After one strict refinement, such points would lie either in the image of one **fixed compact** regular occupied-lens test disjoint from its exceptional set, or strictly between two adjacent vacant widths. This is a geometric cover statement; it is not already a consequence of a forward compact-test avoidance field.

The retained nearest-parent paths and intrusive-point provenance suggest a finite-geometric proof strategy: select a closest direct-child center, refine to fix that child, classify its distance by the finite ordered widths, and rule out an intrusive occupied limit using the corresponding old chart's path to a direct child and the center-versus-scale bound. This is a proposed route, not a completed proof. It additionally requires handling points at attachments with no direct child and the original mixed sphere/boundary clearance cases.

Neither nearest-parent retention nor cardinal maximality alone proves this cover. Maximality must be paired with a theorem extracting an admissible new actual terminal from a failure of the required control, preserving the original payload, label, and clock contracts.

Compatible cap choices, finite forest class assembly, the same actual boundary label at cancelled seams, and the separate collar/index comparison still need their own exact adapters. Small scalar area or a Maslov equality cannot be substituted for an integral `PolygonClass` equality without an appropriate theorem.

Whole-mark uniform control is a sufficient bridge for the recursive-convergence route. It is not a logically necessary formulation of the full action: a direct capped-component proof could instead establish zero residual neck/junction class with compatible labelled caps. The present review establishes neither route's remaining cover or class theorem.

## 5. Relation to the paper

The inspected paper is [s2_flows_bridgeless_graphs.tex](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), blob `989aa144cb30cfc23a40119ad34f10212b403f1c`; current main returned exactly this same content.

| Paper location | Relevant obligation |
| --- | --- |
| Lines 631–661: labelled mapping cone, class `[u]`, sewing and disc attachment | Exact labelled-chain additivity, before evaluating weights. |
| Lines 771–805: ordinary monotone Floer theory and fixed-relative-class compactification | The paper explicitly invokes standard monotone Floer compactness and gluing, citing Oh93/Oh95. |
| Proposition `prop:cone`, beginning at line 1170; lines 1243–1250 | The moving lower side has the fixed full coefficient label `ℂ × P′`; upper sides use the fixed label `V`. |
| Same proof, lines 1258–1274 | A finite matched chain is retained; actual bubble costs and chain additivity exclude bubbles in the cross-block compactification. |
| Same proof, lines 1332–1355 | Endpoint caps and collars compare the original moving strip with genuine fixed Lagrangian boundaries; relative index and area follow there. |
| Same proof, lines 1437–1449 | Continuation compactness up to breaking and common labelled evaluations produce the weighted chain and homotopy identities. |

The paper expects the usual geometric content of bubble compactness, including enough compatibility to account for classes and weights. It does **not** state that each finite auxiliary exception set introduced by an implementation is concentration-minimal, nor does it define the Lean records `P.attachment` or `OriginalMovingRootOrderedBands.F`.

The source inspection therefore supports two different conclusions: some useful finite-geometry information is already proved and then forgotten, while the required whole-neighborhood cover or an alternative residual-class argument remains unfinished in this formalization. It does not establish that the paper lacks the corresponding standard analytic justification. No mathematical counterexample, paper contradiction, or reason to amend the paper has been found by this bounded review.

## Source fingerprints

All Lean files below are under `JainFirst/Unconditional/`. These are exact inspected blob identities, so the findings do not depend on a moving branch name.

| Module | Blob SHA |
| --- | --- |
| `ContinuationBubbles.PhysicalForestConstruction` | `0074f7de744f7ae2a582cbe1d27a0ee3d2f8a470` |
| `ContinuationLevelClass.NativeForestNearestRows` | `559c8167febbe7e7098a20576b9ba539b8c72e41` |
| `ContinuationBubbles.MatchedPhysicalForest` | `9a8b7a17e366134e20c08d76b31102fb5086eb8a` |
| `ContinuationBubbles.PhysicalForestAnchored` | `78069ae59c43c7bcd39bb8cfaa18faaa702b3779` |
| `ContinuationBubbles.PhysicalForestOriginalExtraction` | `312f8dd524696c4f36179e587514716a569a0490` |
| `ContinuationBubbles.PhysicalForestActualMarks` | `b8f78c17ebacf1e00ecdaf4bf3b0e8856f119c71` |
| `ContinuationBubbles.CylindricalBubbleAllSiteExtraction` | `41299554bf71540c1bf67a180b3db462162f7da0` |
| `ContinuationBubbles.CylindricalBubbleAllSitePacking` | `6f710588d9bb39b610dcbcbeba871fa68eed4cd9` |
| `ContinuationBubbles.NearestPhysicalAncestor` | `e99faafeb50d88509075611460bc1d0624e021aa` |
| `ContinuationBubbles.DescendantNeckRefinementNoRepeatLens` | `a7a008c7be5c0035e1f0752c4c2f74be3e407b30` |
| `ContinuationBubbles.DescendantNeckRefinementNoRepeatLensPacking` | `d38ecc97963aa26ea88596e308ff7c8a6c756f48` |
| `ContinuationBubbles.PhysicalForestInteriorCommonFences` | `9355619accb6ca7033dd0cfd7871144e4db9bbf9` |
| `ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry` | `ebbe6a2cca9bf1a6275a23c4dcb48f673310ec7c` |
| `ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedSignedTests` | `8d8a9374e65caac93473d1c62038d9add0f66aa7` |
