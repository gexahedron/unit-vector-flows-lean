# Intrinsic tangents of original embedded supports

This source proves that two smooth embeddings with equal supports near the same physical point define the same tangent vectors there. Their BraneData records, carriers, and parameterizations remain distinct.

The proof factors the first original embedding locally through the second using the pinned TauCeti immersion API, differentiates that actual germ, and repeats in the reverse direction. A second theorem handles global support equality. Neither compactness, a dimension equality, nor a boundaryless condition is required by that API.

## Application boundary

Both records must be genuine smooth embeddings. The current `FramedSectionAt` type does not contain that validity certificate, so support equality in a weak generic record alone is insufficient. Concrete fixed compact factories use the original bundled embeddings; the actual moving factory provides literal gauge-image embeddings. The latter has a cylindrical target and cannot be silently substituted into a sphere-product theorem.

Two public mathematical theorems and one private helper are authored, with no definitions or instances. This is uncompiled research source; no compiler acceptance, boundary transport, or completed sliced-inverse conclusion is inferred from it alone.
