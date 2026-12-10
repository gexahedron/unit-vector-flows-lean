# Coefficient-label reuse and the remaining collared class comparison

Status: mathematical interface audit and uncompiled source candidates. This note does not close `continuation-maps--level-class-conservation`.

The accepted `ContinuationMovingCoefficientLabels.NativeView` and `OriginalContract` already read each original moving continuation map in a common fixed coefficient label. The map, equation, complete chord paths, original analytic trace and energy are unchanged. The common lower label allows every planar coordinate over the same moved compact graph support; the actual upper label is unchanged. This is an existing construction, not a new choice of a solution.

The isolated `OriginalFrozenCoefficientLabels` candidate (blob `24cd545910a56b6228ff47cd43a1a2e63e9101d9`) makes the corresponding forward inclusion for each actual frozen bubble. It preserves the disc/sphere map, signed affine map, domain, marked value and area, and identifies the common-label class with the mapping-cone pushforward of the original frozen labelled class. The independent source review is `a2816d77ca2a89623d47b90775b9d19d84816030`. This candidate is not compiled.

The isolated `NativeContinuousCoefficientNodeExcision` candidate (blob `be9d07602baeab7f811dd41fcdcae0727cccc47d`) applies the existing continuous-square excision proof with that same disc map viewed in the larger coefficient boundary. The original packing, forest, node and frozen payload remain authoritative. It does not place a differential equation or maximality condition on the modified complementary squares.

## Exact limit of this reuse

The Open action asks for the original relative class equality and, in moving comparisons, the retained full-product collars and endpoint caps before Maslov or area evaluation. Equality after an arbitrary label inclusion does not imply equality before that inclusion. None of these candidates asserts injectivity or an inverse.

The accepted `ContinuationCollaredClass.WholeStripComparison.actual_cappedWindow_class_eq_whole` identifies the actual capped window in the fixed outgoing **graph** boundary with its same sewn whole collar. `ClassIdentification` then retains the two signed endpoint corrections explicitly. `ClassDifference` cancels those corrections only under its exact same-full-end and clock hypotheses. These are different class operands from the larger coefficient cylinder, so their compatibility cannot be suppressed.

## Concrete route worth checking next

For a continuous planar profile, the inclusion of its graph in the full complex plane has the explicit deformation retraction
$
(x+iy,k) \longmapsto (x+i((1-t)y+t f(x)),k), \qquad 0\le t\le1,
$
with the compact graph coordinate (k) unchanged. Thus this **specific** lower-label inclusion is a plausible route to an isomorphism on the closed relative homology classes, using the mapping-cone functor and the identity on the ambient target and upper label. This observation is not an assertion that the whole nonclosed `PolygonClass` map is injective.

A complete implementation still must prove that homological comparison, bind the original moving square and every frozen bubble to the retained collars, and retain or cancel the literal full endpoint correction chains with the same signs. It must also prove that the difference to which injectivity is applied is closed using the actual full chord paths. No inference from area, Maslov index or coefficient evaluation alone can replace these steps.

The fixed-pair forest assembly and the common-coefficient assembly remain useful independently. The full blueprint action stays Open until the final class equation has its exact original/collared operands.
