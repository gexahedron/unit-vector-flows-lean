# Retire the redundant cylindrical retraction constructor

Baseline: `08cf884729a8d1e4b99545643f33a60d35bae685`.

## Certified candidate

Retire exactly `cylindrical-comparison`, replacing it at every consumer by its two ORIGINAL inputs:

- `cylindrical-comparison--identify-end-complexes`;
- `cylindrical-comparison--identify-triangular-complex`.

Keep `joint--edge-comparison` and its full strict original `EdgeComparison` construction unchanged. This deduction does not identify independent P and Q stage operators, assert a counted map, or add compact round trips.

## Exact constructor proof

The target statement is: “Construct the original ChainRetract from the actual finite triangular strip-count operator to its identified sphere-end strip-count operator.” The source `JainFirst/Pairwise/EdgeReplacement.lean` defines `ChainRetract d d'` with exactly six fields:

1. `i : W →ₗ[K] U`;
2. `p : U →ₗ[K] W`;
3. `h : W →ₗ[K] W`;
4. `inclusion : ∀ x, d' (i x) = i (d x)`;
5. `projection : ∀ x, d (p x) = p (d' x)`;
6. `homotopy : ∀ x, x = p (i x) + (d (h x) + h (d x))`.

The unchanged `identify-triangular-complex` evidence explicitly requires assembly of the SAME two moving continuation counts, their chain-map identities and the retained triangular-based homotopy in this convention; its inputs retain `continuation-homotopies` and `comparison-chain-maps`. The unchanged `identify-end-complexes` supplies their exact target end reading. Neither record is being enlarged here.

After those original inputs, let `i,p,h` be those literal maps and retain the literal `d,d'`. The chain-map inputs have

`i.comp d = d'.comp i`, `p.comp d' = d.comp p`,

and the retained H result has

`LinearMap.id = p.comp i + (d.comp h + h.comp d)`.

Evaluate the first two equalities at `x` and reverse them. Evaluate the third at `x`. Those are exactly the three proof fields above. Applying the existing `ChainRetract` constructor completes the target, with no new estimate, carrier identification, witness, coefficient convention, index comparison, square-zero premise or analytic hypothesis.

Thus the separate Open constructor row asks for no mathematical work beyond its unchanged inputs. Its removal saves one Open obligation, introduces none, and changes no surviving contract. The full original row and source reference should be archived.

## Boundary of the reduction

The actual native K maps and H count, weighted boundaries, selected data identifications, and strict P–Q edge comparison remain unfinished where they were unfinished. This is not a claim that the comparison has already been constructed, and no new Lean acceptance is needed to apply an existing structure constructor after its exact fields have been supplied.
