# Interior original-map consumer: fifth 28-root compiler repairs

## Exact source and diagnostic binding

File: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean`.

Old blob: `d495bb507bed81e27296bf7d495f288c93ff12ed`.

Replacement blob: `38344e088cd5d1a6c71658cb6d505bf91ff257fd` (388 lines).

This correction addresses hosted run `48567191944`, job `149225103840`, source prefix `50116445`. I read the complete archived raw log `08703e90bb4bc25e673d602f8b0e908e346c9ff5` (224,756 characters). Line 61 resolves `mul_le_mul_left` to an order-preservation theorem rather than a cancellation equivalence; line 67 reports an unused private `hr`; the coordinate readback proof at lines 234–242 leaves product projections opaque before `ring`; and line 342 needs an explicit type for open-strip membership after simplification. No successful compile of this replacement is asserted.

## Four source changes only

1. Replace `(mul_le_mul_left hD).1 h` with `(mul_le_mul_iff_right₀ hD).1 h`.
2. Rename the unused private positive-radius binder `hr` to `_hr`. Its type and every positional caller remain unchanged.
3. Replace the failed product-component/ring coordinate proof by the exact linear-map identity:
   `L (shift n : ℂ) = (shift n,0)`, then reverse `map_add`, unfold only `c` and `planeRescale`, and close the complex additive identity by `abel`.

4. Give `hz.1` its definitionally equal explicit type `z.2 ∈ Ioo (0 : ℝ) 1` before the existing inverse-coordinate simplification. This only exposes membership in the same original `Floer.openStrip`.

The public theorem statement is mechanically byte-identical. The actual original strip map, P.subsequence, signed parent scale, gauge, compact carrier, full native mass, and conclusion are unchanged.

## Pinned cancellation API, checked directly

The repository manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

At `Mathlib/Algebra/Order/GroupWithZero/Defs.lean`, lines 296–306, the exact declaration is:

```lean
@[simp]
theorem mul_le_mul_iff_right₀ [PosMulMono α] [PosMulReflectLE α]
    (a0 : 0 < a) :
    a * b ≤ a * c ↔ b ≤ c
```

Thus, despite the suffix, this theorem cancels the LEFT factor `|d|` in the actual goal
`|d| * dist y q ≤ |d| * r`.
The neighboring `mul_le_mul_iff_left₀` cancels a right factor. The file also defines the alias `mul_le_mul_iff_of_pos_left := mul_le_mul_iff_right₀`.

The original failing name is a different theorem in `Mathlib/Algebra/Order/Monoid/Unbundled/Basic.lean`: it takes an inequality and a multiplier. No order or sign premise has been changed.

## Exact coordinate proof

The replacement follows the already-established repository proof pattern in
`CompactBubbleComparableBoundaryActualGeometry.lean`,
`compact_boundary_comparable_signed_source`: convert a real-product shift to L of the corresponding real complex number, combine by additivity, and prove the underlying additive identity.

Here `c n = P.center parent n - (shift n : ℂ)`. Therefore
`planeRescale (c n) (d n) z + (shift n : ℂ)`
is exactly
`planeRescale (P.center parent n) (d n) z`.
This retains the actual signed scale and counts the horizontal displacement once. It introduces no new source fence or PDE hypothesis.

## Status

The native interior-disc analytic helper passed cleanly in this hosted iteration, according to the parent's live compiler report. This file's four representation/lint repairs are saved for the next standard compiler pass. The complete failed log also reports nine unused automatically included section instances. They are retained: the compiled oscillation helper explicitly requires `[I.Boundaryless]`, and the actual maximality/mass producer uses the existing finite-dimensional and manifold structures. Such warnings can arise when a failed theorem body is replaced by an elaboration placeholder. We do not weaken the public context or disable a linter in response to that possible cascade. The old coordinate-block unused-simp warnings are removed with that entire failed block. Compiler and axiom-audit acceptance, and the complete original level-class-conservation action, remain separate and unclaimed.
