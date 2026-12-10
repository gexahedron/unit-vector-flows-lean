# Read-only design: finite boundary graph-leaf excision with local support

Audit source: commit `ff9880ed2826d713264a20664ff1f4270f3b2bff`. Current files were kept unchanged. This is a bounded implementation design, not a new theorem or an accepted finite-forest proof.

## Finding

Exact localization of the boundary seam perturbation needs no new analytic theorem. The existing compact-seam construction already accepts an arbitrary protected closed set. The current continuous boundary excision instantiates that set only with the protected inner core and then exports global small perturbation. Adding the complement of a slightly larger source rectangle to the protected set forces exact exterior equality for the same constructed seam and complement.

The current approximate-parent/slow-diagonal route can avoid requiring exact exterior equality for preservation of regular parent reads. It does not by itself package finite sibling excision or restore represented attachment neighborhoods. Thus exact local support is an implementation simplification for finite leaf assembly, not a logically necessary new analytic hypothesis.

## Exact existing inputs

`JainFirst/Floer/BoundaryScaleProtectedSeam.lean`, blob `5b067fd4ca1211f56c5e5f418a63413f79be54f7`:

`exists_signedSquare_lower_compactSeam_controlled` takes the original continuous labelled square `f`, the already constructed target contraction, a compact nonempty seam `A`, an arbitrary closed protected set `Z`, and

`A ⊆ lowerPatchChartRegion f q δ ∩ Zᶜ`.

It returns the same labelled square `g`, a class-preserving fixed-end homotopy conclusion, the collapsed seam, controlled changed values, and

`∀ z ∉ lowerPatchChartRegion f q δ ∩ Zᶜ, g z = f z`.

In particular, every point of the supplied `Z` is fixed. There is no locality restriction on the choice of `Z` beyond closedness and disjointness from the seam.

`BoundaryDiscContinuousExcision.lean`, blob `c2d4afec38870928706cfe49fb3a46e19f85661e`, currently sets

- `γ := lowerSeamSquareRead (s n) (a n)`;
- `core := boundaryHalfPlane ∩ closedBall 0 r`;
- `seam := γ '' lowerBoundaryRectSeam R`;
- `Z := γ '' core`.

The proof already derives `0 < a n`, `0 < r < R`, and `a n * (2*R) < 1`. Its target contraction, seam-chart membership, protected-core disjointness, class identity and quantitative closeness are established before the exterior witness is discarded.

`JainFirst/Floer/BoundaryScaleRectangleComplement.lean`, blob `17f1df67510f036a79e6787fc76a503486948411`, supplies `exists_lowerRectangle_complement`. The resulting complement `k` equals `g` throughout `lowerRectangleExterior l b m` for the inner cut rectangle.

## Smallest faithful geometric strengthening

At each retained index define the larger relatively open square region

```text
O₂ = Ioo (stripParameter (s − a*(2R)))
         (stripParameter (s + a*(2R)))
     × Iio (chordParameter (a*(2R))).
```

All intervals here are in the compact interval type, so the lower edge at time zero is allowed: `Iio` is relatively open and contains that edge because `a*(2R)>0`.

Use

`Z₂ := γ '' core ∪ O₂ᶜ`

as the protected closed set. The image of the compact core is closed; `O₂ᶜ` is closed.

The only source-geometry facts to add are:

1. Under `0<a`, `0<R`, and `a*(2R)<1`, the image `γ '' lowerBoundaryRectSeam R` lies in `O₂`.
2. The inner closed cut rectangle at radius `R` lies in `O₂`; hence the complement of `O₂` lies in the existing inner `lowerRectangleExterior`.

Both follow directly from the seam's real-coordinate bounds `−R ≤ re ≤ R`, its imaginary-coordinate bounds `0 ≤ im ≤ R`, strict monotonicity of `stripParameter`, and the literal `chordParameter` formula on `[0,1]`. The already proved `hRead` and `hTime` in the current seam proof provide the exact coordinate conversions. No original-map value estimate outside the current compact test is needed: the target-chart region remains an independent intersection in the existing cutoff construction.

The old protected-core argument gives seam disjointness from `γ '' core`; the new first fact gives seam disjointness from `O₂ᶜ`. Therefore the same compact-seam theorem applies to `Z₂`.

Its `hOutside` now yields `g=u n` on `O₂ᶜ`. The second source fact and the existing rectangle complement give `k=g=u n` on `O₂ᶜ`. The original core, full end paths, opposite boundary, quantitative estimates and exact disc class are retained.

A convenient additional output is equality with the original square on the enlarged exterior

`lowerRectangleExterior (stripParameter (s−a*(2R))) (stripParameter (s+a*(2R))) (chordParameter (a*(2R)))`,

which is exactly `O₂ᶜ`. The upper version follows from the same existing half-turn transport as `BoundaryDiscUpperExcision.lean`, blob `97ff81f54ee456d67cdbdf4ef37e9d7f3f587cc9`. Its oriented class-difference correction and full-end cancellation need no change.

The economical code organization would retain the long existing seam and surgery proofs once, strengthen their internal witness, and expose old statements by projection if compatibility is required. A wrapper over the existing existential statement alone cannot recover locality of the chosen map, since that witness property was not exported. There is no reason to duplicate the complete target contraction or long class-surgery proof.

## Important radius distinction

The original inner rectangle of half-width and height `R` lies in a physical ball of radius `sqrt(2)*R*a`, so the existing approximate exterior consumer can use `2*R*a`.

The newly proposed exact support rectangle has half-width and height `2R`. It lies in a ball of radius `2*sqrt(2)*R*a`; a convenient bound is `4*R*a`. The old `2R` circular bound must not be reused for this enlarged exact support. The strict radius diagonal permits either fixed multiplicative enlargement.

## Why finite graph leaves can have disjoint supports

The actual retained `NativeForestNearestRows` source is blob `559c8167febbe7e7098a20576b9ba539b8c72e41`. Its theorem

`exists_direct_child_at_represented_puncture`

turns an old chart with the exact relative-center limit at a recorded attachment and relative signed scale tending to zero into a direct child at that same point.

For two distinct actual graph leaves, apply the existing `P.pair` trichotomy. Either they are distant, or one is a represented smaller chart of the other. In either nested case, the cited nearest-row theorem produces a direct child of the supposedly childless node, contradiction. Thus distinct actual graph leaves satisfy the original-clock distant-chart limit

`dist(center_i n,center_j n) / max |scale_i n| |scale_j n| → atTop`.

`affineFootprint_disjoint_distant_eventually` in `ContinuationBubbles/FootprintSeparation.lean`, blob `b5f28644d1f62b4ea057abcfcff874f8c6d8b059`, already turns that limit into disjointness of every pair of bounded fixed native footprints. It applies to the enlarged boundary rectangles or their enclosing balls and to spherical cut supports.

For each fixed accuracy/radius index, finitely many leaf-cut certificates and finitely many pairwise-disjointness conditions form one eventual certificate. `ActualForestSlowRadiusDiagonal.exists_strict_refinement_vanishing_weighted_scales`, blob `e4133b662cfabf8a168e236d95b39e6bdef6870e`, accepts an arbitrary such certificate and retains it on one strict selection. The finite pair conditions can therefore be included without changing the original forest, roots or payloads. A proof assembling this finite surgery has not yet been written.

The actual graph-leaf value theorems should be applied to the original maps once. Subsequent excisions should use the existing generic continuous-square surgery core, whose inputs are continuity, labels and retained value convergence. Applying a maximality or continuation-equation theorem to an already patched map would be unjustified.

## What the approximate route already achieves

`ActualParentReadbackAfterApproximatePatches.lean`, current blob `aa3b09d49932e62ce0512687f7dd80d1e4a9f973`, needs only an exterior error `ε(n)→0`, relative child widths tending to zero, and actual parent/child attachment data. It already preserves the original parent locally uniform values away from recorded attachments. Exact support is therefore unnecessary for that statement.

In principle one can also perform finitely many leaf excisions with only approximate support: choose per-stage tolerances tending to zero, use distant-footprint separation to protect each next leaf's compact tests, and telescope the exact individual class identities. Later seam perturbations may alter an earlier cap by a vanishing amount, but that does not undo an already established algebraic class subtraction. This requires a generic perturbation/readback adapter for incomparable leaves and a finite sequential construction. The present parent-readback theorem does not directly instantiate there, because its changed charts are required to be actual children of the tested parent, whereas another leaf is incomparable.

Exact localized support would make that finite bookkeeping cleaner and preserve previously cut pieces literally. Either route still leaves the represented parent-attachment/junction control and full finite-tree induction. Neither local support nor the existing approximate-parent theorem alone establishes full bubbled continuation class conservation.
