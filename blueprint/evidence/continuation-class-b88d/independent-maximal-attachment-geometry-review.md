# Independent review: maximal attachment geometry

Date: 2026-12-10. Source-contract review for PR #245 / claim #242.
The full action `continuation-maps--level-class-conservation` remains **Open**.

## Reviewed source and acceptance

Reviewed module: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMaximalAttachmentCoverage.lean`.

Final source blob: `04a5a3cdf9964a8f562900c36a693bd55be6528c` (198 lines).
The predecessor `78ef8806ae08d21bb2374bd6cc06b061dc1e24ee` was read in full. Fetching the final blob confirmed that its only change is the documentation correction from “A common strict tail discards only zero scales” to “A common strict refinement makes all scales nonzero.” Every theorem statement and proof is unchanged.

**Mathematical contract review passes. Compilation remains pending.**
This is an independent review of the written proof and its exact producer/consumer types, not a Lean build or axiom-audit receipt.

The public theorem is

```lean
FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment
```

It removes the pair-compatibility and root-anchor premises that would otherwise be needed to insert a genuine chart at an unrepresented attachment. Those conclusions are derived from existing signed affine geometry and the actual maximal packing.

## 1. Exact scope of the public theorem

The inputs retain the supplied actual objects:

- An original physical packing `P`, frozen trimmed payload `Q`, and retention certificate `R` from the original seed `Q₀`.
- Actual-map cardinal maximality `hMax` for that same seed, gap, level assignment, and original level-center family.
- `oldActual : FrozenPayloadPackingActualMaps level a R`.
- A specified `parent : Fin N` and exact point `z ∈ P.attachment parent`.
- A supplied strict original refinement `ρ`.
- A genuine `NativeTrimmedPayloadChart` on the sequence `P.subsequence ∘ ρ`, with exactly the parent's root datum, source site, lower label, upper label, and confinement set.
- The new chart's actual native source fence, native shape, and physical affine map readback.
- The actual limits of the new chart's center to `z` in the parent's original affine coordinates, and of its signed scale divided by the parent's signed scale to zero.

Its conclusion is

```lean
∃ child : Fin N, child ≠ parent ∧
  Tendsto (fun n ↦
    (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
    atTop (𝓝 z) ∧
  Tendsto (fun n ↦ P.scale child n/P.scale parent n)
    atTop (𝓝 0)
```

Both conclusion limits are on the **original packing clock**. They do not contain `ρ`, the auxiliary refinement, or a new chosen packing.

The conclusion provides an old represented descendant at the point. It does not assert that this descendant is already recorded as a direct child in an arbitrary weak `MatchedNativeBubbleForest`. Retaining the actual nearest-parent certificate and using the direct-child theorem remain separate finite-forest steps.

## 2. Pair compatibility is derived, including every direction

The private helper `append_pair_of_unrepresented_attachment` uses the original pair alternatives and a precise negation of the desired old descendant at `z`. It appends the new chart with `Fin.lastCases`, keeping every old center, signed scale, and finite exception set exactly.

The checked cases are:

| Pair | Derivation |
| --- | --- |
| Old / old | The original `BubbleChartPair` is transferred through `Fin.lastCases_castSucc`, preserving the distant, child-right, and child-left alternatives. |
| Parent / new | Direct `.childRight` at the supplied `z`, using its original attachment membership and the two relative limits. |
| Other old / new | Existing `finite_child_pair_from_ancestor` gives compatibility, or identifies that old chart as a smaller descendant at exactly `z`. The latter contradicts the supplied no-descendant hypothesis. |
| New / old | The preceding pair is reversed explicitly. The distant case swaps both distance and the maximum of absolute scales; the two child cases exchange `.childRight` and `.childLeft` without changing their attachment data. |
| New / new | Excluded by the pair's distinct-index premise. |

The old / old branch does not enlarge attachment sets, and the new exception set is exactly the chart's own exception set. No compatibility field is assumed for the new chart.

The helper uses signed relative scales throughout. It does not replace signed scales by positive ones or silently change the upper-boundary orientation. Absolute values occur only where the existing distant-pair alternative requires them.

## 3. The original-clock conclusion is justified

The proof negates the original-clock existential conclusion. It obtains a common strict selector `κ` making all old scales on `ρ` and the supplied new scale nonzero, and defines

```lean
ν := ρ ∘ κ
C' := C.refine κ hκ
```

This is a strict refinement, not necessarily a literal translation tail. The final docstring now says so.

A possible repeat detected by the pair helper lives initially on `ν`. The proof does **not** apply the original-clock negation directly to that refined limit. It first invokes

```lean
nativeAffineParent_of_strict_refine
  P.scale_nonzero (P.pair j parent) hν
```

to recover an original ancestry relation. That theorem relies on the already-separated original pair alternatives; it is not the false general assertion that every convergent subsequence makes its whole sequence converge.

The recovered original ancestry has some finite coordinate `q`. Its center limit composed with `ν` and the newly detected refined center limit both describe the same sequence, so `tendsto_nhds_unique` proves `q = z`. The original limit and original signed scale limit then contradict the exact original-clock negation.

This checks the most consequential quantifier issue in the proof: a descendant found after refinement is returned with its original index and exact original limiting point.

## 4. The insertion uses the genuine original chart and payload

`NativeTrimmedPayloadChart.refine` composes only the center, scale, sequence, and compact-test readback with the strict selector. It preserves the domain, finite exceptional set, map, integrability proof, and frozen terminal object.

Consequently `C'` is the same terminal on the composite original sequence `P.subsequence ∘ ν`. The source fence, physical shape, and actual map readback passed to insertion are the corresponding refinements of the supplied certificates. There is no fresh terminal choice.

The root anchor is derived using

```lean
oldActual.shapes.anchors.descendant_anchor_refined
  parent hν hPoint' hScale'
```

Its source clock is exactly `a (level (Q.root parent)) ∘ (R.select ∘ ν)`, matching the input of the existing actual-map insertion theorem. Thus the anchor is a consequence of the genuine parent geometry, not an additional analytic assumption.

The final call is to the existing

```lean
FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement
```

with the original `g, Q, R, hMax, oldActual`, the single composite selector `ν`, the exact parent root, and the refined genuine chart. All old exception sets and the new chart's exception set are preserved by equality. The contradiction is the existing cardinal-maximality argument for an admissible packing of size `N+1`.

## 5. What is and is not discharged

This is a substantive finite-geometric bridge. A proposed actual terminal at an unrepresented attachment no longer needs a separately supplied all-chart compatibility proof or root anchor.

It is not a theorem that every declared attachment is a genuine singularity, and it does not claim that every auxiliary exception point is represented. The input chart must already be a genuine frozen terminal from the same original maps and carry its fence, shape, and actual readback.

The remaining analytic application must obtain such a chart, with the exact parent root and relative limits, from the specific failure of regularity or neighborhood control being analyzed. This review does not certify that extraction step.

Likewise, this theorem alone supplies neither whole-neighborhood convergence outside expanding child cores, nor zero residual neck/junction `PolygonClass`, nor compatible caps or full forest class additivity. The full action remains open, and the source is not presented as a proof of its entire conclusion.

No paper inconsistency is exposed by this theorem. It formalizes one geometric part of the bubble-compactness bookkeeping required by the paper's matched-chain and weighted-class argument.

## Inspected prerequisite fingerprints

All paths below are under `JainFirst/Unconditional/ContinuationBubbles/`. The exact current-main sources were fetched during review.

| Source | Blob SHA | Checked use |
| --- | --- | --- |
| `DescendantNeckFiniteRefinementHeredity.lean` | `0488c3201194299c780b6175de37af318819f3d4` | `finite_child_pair_from_ancestor` and the precise same-point exceptional alternative. |
| `DescendantNeckRefinementNoRepeatLensEventual.lean` | `da9f3a9a6fa166731950222ce9489996d4877725` | Original ancestry recovery from a strict refinement of a separated packing. |
| `FrozenPayloadActualMapMaximalInsertion.lean` | `19894e80f33bd411c743e660deb438ad2d5d31d1` | Exact clock, labels, actual-map, anchor, exceptions, and compatibility inputs to the contradiction. |
| `FrozenPayloadAnchoredMaximalInsertion.lean` | `b69dba7c998b98c089b84ca0c2169b823dac17e6` | `descendant_anchor_refined` on the parent's original root clock. |
| `FrozenPayloadPackingTrimmed.lean` | `80f8b0e6894a17d21f947233b54571a6baad1f60` | Genuine terminal structure and what `NativeTrimmedPayloadChart.refine` preserves. |
| `TreeFootprintBudget.lean` | `3e213c278243ea6d5f7d1ec2940db264f6755b2f` | `BubbleChartPair` directions, signed ratios, and finite-coordinate membership. |

Mathlib's `Order/Filter/AtTopBot/Basic.lean`, theorem `extraction_of_eventually_atTop`, was also read in the prepared local dependency source. Its output is a strict selector with the predicate true at every selected index, which is exactly the proof's use.
