# Independent review: original parent atoms force represented descendants

Date: 2026-12-10. Source-contract review for PR #245 / claim #242.
The full action `continuation-maps--level-class-conservation` remains **Open**.

## Source and verdict

Reviewed module: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMaximalAttachmentAtom.lean`.

Final reviewed blob: `939e8e4a8081c8faebf4b0d6b86044edddbc9079` (379 lines).
Its predecessor `b87ed6237be94d23b800dd10ada675757a79449b` was read in full. Fetching the final blob confirmed that the only change is explicit simplification of `abs_zero` when passing `hd₀.abs` to the positive-width compact-localization helper. The theorem statement and proof strategy are unchanged.

**Mathematical contract review passes. Compilation remains pending.**
This is an independent review against exact existing producer types and their proofs. It is not a successful build or an executed axiom audit.

The public theorem is

```lean
frozen_actual_old_descendant_of_original_parent_atom
```

It derives a represented old descendant from a positive atom in the original native density, at the exact stored attachment and on the original packing clock. It constructs the actual terminal needed by `OriginalMaximalAttachmentCoverage`; that terminal is no longer an external premise of this atom theorem.

## 1. The input atom and output retain the original objects

The theorem uses the supplied original packing `P`, frozen payload `Q`, seed-retention certificate `R`, actual-map certificate `hActual`, and actual-map cardinal maximum `hMax`. The point satisfies `site ∈ P.attachment parent`.

For an arbitrary supplied strict selector `ρ₀`, its atom hypothesis is exactly

```lean
∀ r > 0, ∀ᶠ n in atTop,
  η ≤ ∫ z in ball site r,
    affineDensityPullback
      (P.center parent (ρ₀ n)) (P.scale parent (ρ₀ n))
      (continuationBubbleComplexDensity (u (P.subsequence (ρ₀ n)))) z
```

with one fixed `η > 0`. The density is the original continuation density. The parent center and signed parent scale are unchanged. The premise does not concern a patched map, frozen autonomous substitute, residual complement, or a separately chosen terminal.

The conclusion returns an index of the old packing:

```lean
∃ child : Fin N, child ≠ parent ∧
  Tendsto (fun n ↦
    (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
    atTop (𝓝 site) ∧
  Tendsto (fun n ↦ P.scale child n/P.scale parent n)
    atTop (𝓝 0)
```

Neither conclusion limit contains a new selector. The final geometric consumer recovers the original-clock ancestry and exact point, as checked separately in the review of `OriginalMaximalAttachmentCoverage`.

## 2. Signed normalization is faithful

The private normalizer follows the existing `selected_gauged_smaller_lens_hofer_normalization`, but accepts `d n ≠ 0` and returns the shrinking width ratio `ε n / |d (τ n)| → 0`.

The parent-coordinate offset remains

```lean
(b n-c (τ n))/(d (τ n) : ℂ) → site
```

The signed denominator is not replaced by its absolute value.

The one additional localization step is valid. Every point in `closedBall site 1` has norm at most `‖site‖+1`. The existing positive-width localization theorem is applied to `|d|` on the symmetric closed ball centered at zero with that radius:

- If `d > 0`, use the same test point.
- If `d < 0`, use its negative, which remains in the same symmetric ball.
- The identity `|d| • (-z) = d • z` recovers the original signed affine image.

This reflection is only a proof of containment in the fixed physical neighborhood. It changes neither the atom hypothesis nor the actual source coordinates used for normalization.

The final source explicitly converts `hd₀.abs` to a limit at zero with `by simpa only [abs_zero] using hd₀.abs`. This avoids relying on definitional reduction of the target `|0|`.

The underlying `exists_normalized_native_descendant_of_parent_concentration` already accepts signed nonzero parent scales and returns the relative width and normalization-radius estimates divided by their absolute values. Its proof uses the actual affine pullback density, including the squared scale factor. The new helper is therefore a signed adapter to an existing signed analytic theorem.

The shift handling also matches the original producer. The temporary map is the gauged graph composed with subtraction of the real shift. The normalized original-source center `b₀` is converted back to `b = b₀ - shift`; the relative-center identity follows by algebra. Real shifts preserve the closed strip, and the derivative identity is the existing `real_strip_clock_shift_fderivWithin`.

## 3. Every selector and graph input matches

The selector chain is:

| Stage | Selector / sequence |
| --- | --- |
| Supplied atom | `ρ₀` on the original packing clock |
| Ensure the signed parent scale is nonzero | Strict `ρ₁`, with `ρ := ρ₀ ∘ ρ₁` |
| Hofer normalization | Strict `τ` on `P.subsequence ∘ ρ` |
| Plane/lower/upper graph extraction | Strict `κ` |
| Terminal and maximality consumer | `ν := ρ ∘ τ ∘ κ`, on `P.subsequence ∘ ν` |

The parent root shift is exactly `s := a (level root) ∘ R.select`. The graph inputs, trace rows, first-coordinate identity, confinement, and eventual energy bound are all restricted using these same selectors.

The local center is `c n := P.center parent n - (s n : ℂ)`. Its convergence to the original root source point and the signed parent scale's convergence to zero come from the supplied actual anchor. They are derived, not additional hypotheses.

The equality `(s n : ℂ) + c n = P.center parent n` converts the supplied atom to the normalizer's exact source expression. The same positive `η` and each fixed positive radius are retained through `ρ₁`.

No selector is silently applied only to the maps while leaving centers, widths, traces, or anchors on a different clock.

## 4. The terminal is produced by the actual graph cases

The call to `selected_physical_graph_cases_of_supplied_normalization` uses the supplied normalized centers and widths. It does not choose replacement Hofer centers. Its output explicitly covers the plane, lower-boundary, and upper-boundary cases of the same original graph.

The call to `selected_native_trimmed_chart_of_supplied_graph_cases` then returns an actual `NativeTrimmedPayloadChart` on `P.subsequence ∘ ν`, at the parent's original root datum and labels, together with:

- Native source fence and physical shape.
- Actual physical affine map readback.
- The genuine frozen terminal, including the required disc closure when applicable.
- Empty terminal exceptions.
- For a fixed `M₀ ≥ 0`, eventual estimates
  `‖T.center - (s ∘ ν + b ∘ κ)‖ ≤ M₀ * (ε ∘ κ)` and
  `|T.scale| = ε ∘ κ`.

The sphere case uses its actual center and positive width. The boundary cases project the Hofer center to the true edge and use the exact signed boundary scale. The displayed center error accounts for that projection rather than assuming it is zero.

The source-level total mass bound supplied to this producer is derived from the original eventual energy bound using `selected_shifted_bubble_density_control` on `univ`. It is not a residual-mass hypothesis.

## 5. The terminal retains the exact parent attachment

The terminal center error is divided by the signed parent scale. Its norm is bounded by

```lean
M₀ * (ε (κ n) / |P.scale parent (ν n)|)
```

which tends to zero by the normalization output. Adding this error to the signed normalized offset gives

```lean
(T.center n-P.center parent (ν n))/(P.scale parent (ν n) : ℂ) → site
```

For the scale ratio, the eventual equality `|T.scale| = ε ∘ κ` gives

```lean
|T.scale n / P.scale parent (ν n)|
  = ε (κ n) / |P.scale parent (ν n)|
```

and hence the signed ratio tends to zero. This argument works for either sign of the parent scale and either actual terminal type.

The final call to `exists_old_descendant_at_original_attachment` receives the original `gap, Q, R, hMax, hActual`, the same stored point, the strict composite selector, and this exact extracted terminal with its fence, shape, and map readback.

No all-chart compatibility, old-clean lens, residual fence, or root-anchor premise is inserted into the public atom theorem.

## 6. Applicability and remaining scope

The analytic graph contracts remain explicit: symplectic structure, the actual embeddings/readout, selected graph input and original-density comparison data, closed Lagrangian graph traces, terminal disc closure, confinement, and the original eventual energy bound. They are the same contracts used by the existing actual smaller-terminal pipeline. This review verifies that the theorem consumes them correctly; it does not replace them with a claim that every possible graph already satisfies them.

The theorem now discharges the step from a positive original atom to a represented old descendant. For an attachment with no such descendant, it therefore excludes this atom configuration on every strict refinement to which its input contracts apply.

The subsequent conversion from a failure of neighborhood control to an atom of this exact form still requires its own argument. Direct-child incidence additionally requires the nearest-parent certificate. Control outside expanding child cores, mixed junction geometry, compatible caps, exact integral class assembly, and the collar comparison are not conclusions of this theorem.

No scalar energy or Maslov equality is used as a substitute for `PolygonClass` equality. No paper correction is indicated by this source review.

Static inspection found no further concrete syntax or unused-instance issue after the explicit `abs_zero` correction. The graph-input refinement helper and its `omit [I.Boundaryless]` match the existing template. Successful elaboration, lint acceptance, and the stated axiom guard still require the pending compiler run.

## Source fingerprints

All existing source modules below are under `JainFirst/Unconditional/ContinuationBubbles/`.

| Source | Blob SHA |
| --- | --- |
| `DescendantWindowsNative.lean` | `dfc4f37a62b941a2af0928f95c24a92ccdd98a8c` |
| `CompactBubbleComparableInterior.lean` | `dd071d70970ecfe197c4562038aae9c71bec091e` |
| `CylindricalBubbleResidualActualMixedGaugedBound.lean` | `867b7b8e7e730fe496e8463bd4d17e600a33c9de` |
| `CylindricalBubbleResidualActualMixedSmallerNormalization.lean` | `11a9dfb1a28ae8c72353914f144a5e80fccd9410` |
| `CylindricalBubbleResidualActualMixedSmallerGraph.lean` | `d6b3d009fa60d7421316d1eeb3c4f2db66c54dcf` |
| `CylindricalBubbleResidualActualMixedSmallerTerminal.lean` | `a9cb896583bdfd10d31c3c301a26d40ffe839156` |
| `CylindricalBubbleResidualActualMixedSmallerExclusion.lean` | `2a33749020d38d29bdf9eaf78ff8b56eb449c83e` |

The new geometric consumer is `ContinuationLevelClass/OriginalMaximalAttachmentCoverage.lean`, final blob `04a5a3cdf9964a8f562900c36a693bd55be6528c`, independently reviewed in blob `eeecb1de0ac54aa558bb6fd467aa852f16d7000c`.
