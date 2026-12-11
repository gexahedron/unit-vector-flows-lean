# Independent review: growing frontier cut geometry

Final source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalSlowGrowingFrontierCuts.lean`, blob `6ae5e426286349311c1a1d7d5201506ede8d6abc` (five public theorem heads).

Status: mathematical and exact-source contract review passes; compilation remains pending. The source is isolated from the active parent24 batch.

The final source differs from initial `aa3b325d9ec6d18723a37c9bfda5085c9771110a` only by replacing `div_lt_iff₀ hd` with `div_lt_one hd` in the numerator estimate. Full-file reverse comparison was exact. The replacement has precisely the required conclusion, without an unproved definitional identification of `1*d` with `d`. Its pinned declaration is in Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Order/Field/Basic.lean`, blob `f6fd3f68aa48befc3f531140642c8d942bceacce`.

## Five contracts

1. Two growing closed balls become disjoint from the original chart separation and two weighted-width limits. Absolute values turn possibly signed radius schedules into valid upper bounds. Eventual nonzero first scale and positive separation ratio justify division by the centre distance. The sum of radius bounds is strictly smaller than the original centre distance, so the result includes the closed seams.

2. The actual ready-frontier theorem derives path incomparability from the original processed-set closure and readiness. The original nearest-forest separation, transported along the supplied strict clock, supplies the geometric ratio. The new and retained old weighted widths give a simultaneous eventual disjointness statement for all nonchild frontier nodes. No disjointness conclusion or new forest is assumed.

3. Actual direct-child rows and their relative support-width limits place all affine preimages in one fixed native parent ball. Since the selected parent radius tends to infinity, all child physical supports eventually lie strictly inside the growing parent ball. The proof uses signed parent coordinates, eventual nonzero parent scale, exact inverse affine cancellation, and absolute physical scale. It does not discard a child or replace its stored attachment.

4–5. Lower and upper corollaries convert that physical containment into the full native closed rectangles. The hypotheses retain the original literal boundary edge, scale sign, physical strip membership, and vanishing physical width. Those supply the explicit clamp range `a*R ∈ [0,1]`. The upper centre is literally `s+i` and its scale is `-P.scale`; its reversed vertical cutoff is preserved. Both seams remain included.

## Read dependencies

* `OriginalChildCutAbsorption.lean`, `406e436c0f05b4bfa3c1baf60c34b5bf16190c67`: the actual parent rows yield the fixed-radius bound on affine child preimages, with the finite simultaneous quantifier and strict norm inequality used here.
* `NativeBoundaryCutSupport.lean`, `dfc3a13c804e604adb506b5128ada9318d19f48a`: the actual lower/upper ball-to-rectangle lemmas retain the square clamp and complete seams.
* `OriginalReadyParentCutSeparation.lean`, `4e9232af4af1bfb51bf017845ec15f7fd3c2ee15`, and its original nearest/frontier dependencies: orientation of the incomparable paths and the supplied slow weights agree with the new growing version.
* `OriginalForestPostorderFrontier.lean`, `97edf15444029f5fcfbb996dd58054d8ba176df2`: the ready-frontier classification is exactly direct child or path-incomparable.

These are geometric consequences of support bounds and schedules that the cut construction must retain. They do not assume a modified map satisfies a differential equation, infer an exact class from mass, or assert existence of the completed finite surgery.
