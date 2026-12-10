# Independent source review: locally compact spherical leaf excision

Reviewer: paper_audit subagent. Date: 2026-12-10.

## Reviewed objects

- CompactReferenceSquareHomotopy.lean: 4a8eb620dd1c7252ff785d420f6aeb5744568fe6.
- InteriorLeafHomotopy.lean: 11de49c1d4047469a1731484024d384ed7fda7e5.
- InteriorLeafActualSurgery.lean: b50138467234c73af91b59a3e180e3a50f2a53a9.
- InteriorFixedSphericalLeaf.lean: 4828c0682e741dd59a223a185197656f4e285439.
- InteriorActualForestSphericalLeaf.lean: cb7b4afbce378e61cb14a1db5972c1a231b830c3.

This review concerns mathematical contracts and source proof structure. Lean compilation, exhaustive axiom checks and current-head build evidence are separate required checks.

## Compact-reference argument

The new ambient helper uses local compactness to obtain a compact neighborhood K' of the given compact reference K. A positive uniform thickening radius puts every point sufficiently close to K inside K'. The nearby comparison map is therefore confined in K' by its distance estimate against the reference map. The original ambient retraction comparison can be applied on K'.

This is not a circular use of cap confinement. The unknown comparison cap has no initial image-containment premise. The reference g is the second map in exists_uniform_ambient_homotopy_near_compact, and the changed leaf proof applies it as hCompare w g hg hDist, with the correct reference-image argument.

The square helper analogously preserves the actual lower and upper labels and every full column where the two maps agree. The ambient sphere helper fixes every exactly shared marked value. No label or ambient retraction is replaced.

## Actual sphere and class identity

The surgery selects K = range g for the actual limiting sphere. The compactness proof is isCompact_range g.continuous; it uses the compact domain of that same sphere. It does not impose a new confinement premise on the original sequence or on the surgically constructed cap.

The remainder of the source surgery is unchanged: the same original square, signed affine center and scale, large shell, protected marked infinity, complete end paths, exterior equality and small filled-core estimate are used. Negative real normalization remains complex multiplication, with the existing signed-scale homotopy retaining positive sphere orientation.

The resulting relative class term is still the actual sphere's absolute homology image. The fixed continuation and original forest wrappers identify it with the original payload's frozenLabelledClass and T.fixedPairNodeClass, without selecting another curve or class.

## Scope of the generalization

The three excision theorems replace CompactSpace M by LocallyCompactSpace M while leaving their other input and output contracts unchanged. This is a genuine weakening applicable to the actual noncompact cylindrical target.

The standalone native_leaf_cap_homotopic_from_original_core helper previously worked in arbitrary metric targets when both sphere and cap were confined to K. Its changed signature removes cap containment and adds local compactness, so that isolated signature is not a pure weakening for arbitrary nonlocallycompact spaces. The existing ambient comparison theorem for two maps already confined in K remains available unchanged. Existing project callers of the cap helper were behind a compact-target assumption and remain covered.

The original forest statement still requires an unpunctured marked spherical node. This change does not establish convergence through attachment marks, whole finite forest recursion, or moving boundary-label transport.

No mathematical contract mismatch was found in the reviewed changes.
