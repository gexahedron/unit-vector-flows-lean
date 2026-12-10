# Independent actual parent-cut shrinking source review

## Exact source and scope

Candidate: JainFirst/Unconditional/ContinuationLevelClass/ActualParentCutShrinking.lean.

Git blob: 9f037cc94c839f863e839e463517fcb821e96e40.

Public heads in JainFirst.Unconditional.ContinuationLevelClass:
- actual_affine_child_support_shrinks_to_attachment
- original_parent_child_cuts_shrink_to_actual_attachments

This review covers the complete source and its mathematical contract. It does not assert compilation or fresh/exhaustive audit acceptance. The source remains outside the frozen 15-module junction inventory.

## Core geometric argument

The core uses the same signed affine norm identity as the accepted OriginalParentPatchSeparation.lean, blob 3d832e7223d69d335c04f981ee1c7f9b06313b2d, which I read and compared directly. For every eventually nonzero real parent scale r, the physical distance from the parent-rescaled z to the child center a is |r| times the distance from z to (a-c)/r. This handles either sign of r; the complex division uses the actual signed scale and the metric estimate uses its absolute value.

The normalized child center eventually lies within delta/2 of the original attachment q. The relative physical support width b/|r| is eventually below delta/2. Every point satisfying the stated physical support bound therefore has parent-coordinate distance below delta from q by the triangle inequality. No positivity assumption on b is needed: if b is negative the support inequality is impossible, and otherwise the same inequality directly yields the required normalized distance bound.

The quantifiers are uniform over every z satisfying the physical bound after one tail for the fixed positive delta. The statement concerns the complete geometric support, not only a selected probe or a trimmed subset.

## Actual forest attachment and preserved data

The actual adapter uses the original matched forest's parent_site field to obtain the exact signed normalized child-center limit at q j. It uses P.scale_nonzero parent for eventual nonzero parent scale and the supplied relative support-width convergence for the same child, parent and radii. It then intersects the tail with the actual geometric containment of cut j n.

The adapter preserves the same P, parent, child function, attachment function, radii, cuts and original sequence. It neither introduces a selector nor assumes a changed-map PDE, image control, or homological conservation.

## Result and boundary

The mathematical/source contract passes. The relative-width limit and the geometric physical support containment remain explicit inputs. In particular, the theorem does not claim to construct cuts or to establish containment for a particular surgery. Its contribution is exactly to derive shrinking to the genuine original attachment once those geometric producer outputs are available. That is a valid input for subsequent matched-cap restoration.
