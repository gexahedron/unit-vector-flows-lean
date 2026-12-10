# Read-only audit: original internal-junction probe geometry

This note records a bounded geometric composition design. It does not claim a new compiled theorem, modify a source file, or close the level-class-conservation action.

## Genuine end scales of the actual packet

CylindricalPackedDiscOrderedFences, in PhysicalForestCylindricalPackedDiscData (blob `f2369a18aad038be37904268ae7ea99d282ce6d0`), retains eventual exact identities:

- C.width 0 n = |P.scale inner (C.select n)|.
- C.width (Fin.last C.m) n = |P.scale outer (C.select n)|.

Both identities survive any later strict selector by composition. The native parent scale must retain its sign until taking the norm of the complex affine coordinate.

Suppose F.parent inner = some (parent,q), and an original physical probe x_n approaches q in the actual parent coordinate:
\[
(x_n-c_{\rm parent,n})/r_{\rm parent,n}\longrightarrow q.
\]
F.parent_site supplies the corresponding original child-center limit with the same signed denominator. Subtract the two limits and take norms:
\[
\operatorname{dist}(x_n,c_{\rm inner,n})/|r_{\rm parent,n}|\longrightarrow0.
\]
This discharges the large endpoint of the radial classifier. It uses no positive-scale replacement and no analytic assumption.

## The small endpoint must use a full physical cut

For each child, suppose the bad probe lies outside the growing full native cut of normalized radius R_n, with R_n tending to infinity. In a plane chart the full ball gives
\[
|r_{\rm child,n}|R_n\leq \operatorname{dist}(x_n,c_{\rm child,n}).
\]
For a signed boundary chart, the full rectangular cut contains the relative half-ball of radius R_n. Literal edge membership, the actual eventual sign of the scale, and original strip membership place the inverse native coordinate in the correct half-plane. The same lower bound follows. It implies eventual positive probe distance and
\[
|r_{\rm child,n}|/\operatorname{dist}(x_n,c_{\rm child,n})\leq 1/R_n\longrightarrow0.
\]

Two qualifications are essential.

First, the old trimmed cores have holes at their attachment sets. Avoiding only those old trimmed footprints does not imply the displayed distance lower bound. Use the actual full filled rectangle/ball supplied by surgery, or prove an equivalent full-core inclusion.

Second, the existing closed rectangular exterior includes seam points and uses clamped chordParameter. When deriving its physical-radius lower bound, retain |r_child,n|R_n<1. Otherwise a clamped opposite-edge point can lie in the closed exterior without the intended large physical radius. The current slow-radius diagonal can retain this: actual child width times R_n tends to zero (or its ratio to the actual vanishing parent width tends to zero). This is a geometric shrinking condition already available from the diagonal, not new analysis.

The exact cut definitions and monotonic compactification maps are in Floer/NativeStripBoundaryDiscMainComponent (blob `5a431d4ad8128912347fa32b4a51020f13c2ae27`), Floer/NativeStripUpperDiscMainComponent (blob `76e7dbd61c8838b512d050c909c2f9220bc89419`), and the underlying rectangular seam modules. The existing normalized rectangle bound is 2R; the half-ball-inside-rectangle bound uses R. These two constants serve different inclusion directions.

## Nearest choice over all direct children

The finite comparison family is exactly
\[
\{j:F.parent\,j=\mathrm{some}(parent,q)\}.
\]
It must contain every direct child at that mark, including plane children. It cannot be restricted to same-edge disc children before minimizing.

For a nonempty family, Finset.exists_min_image supplies a nearest child at each original index. Filter.frequently_exists (or its finset form) freezes one child on a frequent set; Filter.extraction_of_frequently_atTop supplies a strict selector on which all the finite nearest comparisons hold. All subsequent selectors preserve those inequalities.

A clock-ordering issue matters: do not first freeze the child on one subsequence and then select an unrelated packet on the unrefined original packing. Construct the packet on the selected packing P.refineOriginal, carrying Q.refineOriginal, R.refineOriginal and oldActual.refineOriginal. Actual cardinal maximality hMax remains the same predicate on the seed and cardinal bound; it is not reconstructed or assumed for a modified map. Existing packed-disc maximality producers already use this exact refinement pattern.

ActualForestSlowRadiusDiagonal (blob `e4133b662cfabf8a168e236d95b39e6bdef6870e`) contains the private refineOriginalForest constructor retaining the exact original forest root, bubble, parent, curve and class data while composing parent-site limits and readbacks. It does not currently export the corresponding nearest-row transport. That transport is a short genuine bookkeeping gap: no_ancestor follows from nativeAffineParent_of_strict_refine, and nearest follows from immediateNativeAncestor_refineOriginal_iff. It should retain the same literal parent function, rather than choose a second forest.

## Compact normalized direction in an occupied band

After scalar radial classification gives a positive finite ratio
\[
d_n/w_{k,n}\longrightarrow A>0,
\]
the signed normalized physical probe has norm exactly d_n/w_k,n. It is eventually in the compact complex closed ball of radius A+1. Mathlib's IsCompact.tendsto_subseq' applies directly to eventual membership through .frequently and gives one further strict selector and a convergent normalized direction.

The norm of the limit is A by continuity and uniqueness of limits, so the limit is nonzero. Original strip membership and the actual signed edge give membership in the closed half-plane; closedness retains it at the limit. The current occupied consumer then applies without filling the auxiliary finite exceptions. In the strict-gap case the current vacant consumer needs only the two actual ratios and eventual positive distance.

The exact compact-subsequence API is in pinned Mathlib/Topology/Sequences.lean, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, theorem IsCompact.tendsto_subseq'. An existing native proof of the same normalized-coordinate compactness pattern is DescendantNeckWindowsAncestor.neck_child_comparable_ancestor_attachment (local source blob `64fcd3b90de36b50716d3a52eb4bb68ba7731261`).

## Remaining composition scope

The disc packet handles the branch in which the nearest child is a disc with the same actual edge as its disc parent. Choosing among all children also permits a plane child; that branch needs the existing interior/mixed chain geometry and its own image-control consumer before a total internal-disc junction result can be claimed. Neither nearest selection nor radial classification alone discharges it.

No step in this design transfers the Floer equation or maximality to a surgically modified map, and no energy or Maslov scalar is substituted for the integral class identity.
