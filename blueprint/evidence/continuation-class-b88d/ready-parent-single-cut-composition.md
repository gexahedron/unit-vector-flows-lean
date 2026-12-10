# Actual single-node cut composition and remaining state input

Source-only composition note. No compiler acceptance is asserted for the new drafts.

## Exact sources

- Actual whole-parent readback: OriginalReadyParentConvergence `5e97e6a1eda3dd51028abd9642f63e3e433ebf33`; independent review `4a485f1ec4338ffc3e249e4bb0170c5b3f9287ab`.
- Actual coefficient-node excision: NativeContinuousCoefficientNodeExcision `be9d07602baeab7f811dd41fcdcae0727cccc47d`.
- Growing, vanishing-error cuts: NativeContinuousCoefficientSlowCuts `c9317acffa1f5b30f488f4a95eb0bcac5c337dbb`; independent review `79ac4c382e387791574ce6d69c0605f5e008565d`.
- Actual absorption and two-growing-frontier separation: OriginalSlowGrowingFrontierCuts final `6ae5e426286349311c1a1d7d5201506ede8d6abc` (one explicit div_lt_one correction from early aa3b).
- Earlier actual finite absorption: OriginalChildCutAbsorption `406e436c0f05b4bfa3c1baf60c34b5bf16190c67`.
- Full rectangle support and ball containment: NativeBoundaryCutSupport `dfc3a13c804e604adb506b5128ada9318d19f48a`.
- Actual original frontier classification: OriginalForestPostorderFrontier `97edf15444029f5fcfbb996dd58054d8ba176df2`.

## Input state

Keep one original packing P, its original matched forest T and parent function, a supplied strict original clock sigma, and a downward-closed processed finite set done. A ready parent is outside done and all its original direct children are in done.

The current state consists of continuous, common-labelled squares w; physical cut sets for the current original frontier; original cut radii with their growing, parent-relative and incomparable-chart weighted limits; the concrete full-circle/full-rectangle exterior readback and support bounds; and one error epsilon tending to zero. Epsilon controls both the maps on current frontier caps near their original attachment values and the exterior of the union of ALL frontier cuts near the unchanged original solution.

These are construction-state properties of already performed cuts. They are not an assumed next cut, a whole-parent image estimate, a modified-map PDE, or a class-conservation conclusion.

ReadyParent5e97 obtains whole-domain original affine value convergence from this state. It includes both represented child sites and extra stored exceptions, using the actual no-atom filling for the latter. Therefore no equality between the stored attachment set and child sites is needed.

## Actual next cut

The coefficient primitive applies directly to that restored continuous w. For stage n the scheduled theorem invokes the actual primitive with minimum radius max(Rmin,n+1) and error 1/(n+1). It then chooses one strict diagonal through the actual eventual cut certificates. The caller does not supply an existential cut callback.

The resulting core and outer radii tend to infinity in the original chart. The physical outer width tends to zero; the relative width at the original parent tends to zero; and its maximum-scale-weighted width against EVERY incomparable original chart tends to zero. Every old convergence/error/support statement persists through the strict refinement.

The final class equation at every selected index is exactly

    class(w) = class(new square) + T.coefficientNodeClass hLo hHi parent.

Both full end paths are preserved pointwise. Lower and upper discs also preserve the opposite full boundary. The sphere preserves its full physical circular exterior exactly. A disc preserves that exterior up to the displayed 1/(n+1) error, through the uniformly close intermediate square.

## Absorption and retained cuts

Use the literal physical full cut: the entire strip-intersected closed circle in the sphere case; in the boundary case the entire closed compactified rectangle, including its seam, pulled back by (stripParameter re, chordParameter im).

The original direct-parent rows and old relative support-width limits place all child cuts in one fixed native parent ball. Since the new radius grows, the full supports lie in the new physical parent ball eventually. For lower and upper nodes, dfc3 turns this ball containment into full rectangle containment. The literal edge and signed scale come from the same actual node shape, and aR in [0,1] follows eventually from the new physical-width limit; it is not assumed uniformly at arbitrary stages.

The other frontier components are path-incomparable to the ready parent by the actual original frontier classification. Both the old and the new weighted support widths vanish. Their sum is eventually smaller than the physical center distance, so the FULL new cut is disjoint from every retained frontier cut. Boundary support uses the factor 2; multiplying a vanishing width by this fixed factor preserves the limit.

This proof does not assume arbitrary supplied cut disjointness and does not replace the original forest by a pruned forest.

## State update and error sum

Insert the ready parent into done. The new frontier is exactly the original old frontier with its direct children removed and the parent added. Retain each other old cut on the selected clock, and use the new full cut at the parent.

At a retained old cut, disjointness puts it outside the new full cut. The new square differs from w by at most kappa=1/(n+1) there, so the new cap error is at most oldError + kappa. Outside the entire new frontier union, absorption also puts the point outside every absorbed child cut, hence outside the entire old frontier union; the same triangle inequality gives the exterior error oldError + kappa. The new disc cap is exactly its original attachment value; the sphere cap is within kappa of its original attachment value. Taking |oldError|+kappa makes the bound nonnegative without an extra positivity premise, and tends to zero.

Finite coefficient-class bookkeeping is algebraic: substitute the exact displayed node equation into the old processed-node sum, then use parent not in done and Finset.sum_insert. No positivity or energy-to-class inference is involved.

The bounded implementation now needed is this construction-state update, choosing the actual maps from c931 and applying the proved geometry and triangle inequalities. Global induction is separate.

## Coefficient scope

Every class here is the literal forward mapping-cone pushforward into the common coefficient labels. Original frozen root labels may differ and are retained. This note does not claim injectivity of that pushforward or recovery of the original collared statement. The concrete graph-label deformation and the algebraic mapping-cone comparison are being handled independently.
