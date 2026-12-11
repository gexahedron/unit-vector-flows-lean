# Independent source review: continuation end accounting and comparison

Status: **source-level GO for further integration and validation; UNCOMPILED**.

Reviewer: `paper_gap_review`. Reviewed files are pinned by SHA256 in `end-source-review-inventory.json`. This review covers exactly those two source bodies. It does not give acceptance to later edits, the unfinished final consumer, compiler receipts or cached dependencies.

## Findings

No mathematical blocker was found in the complete source statements and proof arguments of `EndAccounting.lean` and `EndComparison.lean`.

`EndAccounting.lean` uses the actual original continuation density and its original total integral. `DensityReading` is a local a.e. convergence predicate on the existing fixed exhaustion; it contains no uniqueness or no-loss-of-energy conclusion. The closed-strip integral agrees with the original open-strip integral because only the two null boundary lines differ. The exact limiting energy budget is correctly obtained by applying the existing whole-level Fatou bound at every `energy + epsilon` and letting epsilon decrease to zero.

The frequent boundedness theorem permits the two autonomous components to come from different endpoint data. It requires positive energy only for the competing nonstationary autonomous component. It does not assume positivity or nonstationarity of the central continuation component. If relative centres were unbounded in the required strong sense, the central-plus-two-end budget would contradict the original central-plus-one-end energy limit. The final theorem excludes bounded relative centres for opposite signs by their actual signed escape to negative and positive infinity.

`EndComparison.lean` correctly generalizes the existing bounded-centre argument to an arbitrary sequence of continuous maps on the compactified square. It does not assert that a shifted continuation strip solves an autonomous equation. A bounded real relative-centre subsequence and compact-local C0 convergence identify the original autonomous limit maps up to a literal real source shift. The frequent-bound variant restricts the supplied sequence only for the comparison argument; its conclusion concerns the originally supplied limit maps. The separate complete-path theorem evaluates the map equality at every transverse time on both compactified end faces; it proves equality of full Hamiltonian chords before any quotient comparison. The same-fibre theorem uses the repository's original `stripPoint` and `stripTranslation` quotient.

## Required remaining attachment

These two modules do not close the blueprint action by themselves. The final implementation must:

- Derive their `DensityReading` hypotheses from the original smooth strip-level convergence and the same selected family's exact endpoint coefficients.
- Identify both complete central maps and complete matching chord paths, transporting to one full chord fibre before applying the quotient theorem.
- Exclude interior/broken convergence using original full-square C0 convergence, without assuming interior energy convergence.
- Cover all ordered interior/negative/positive cases, and descend representative readings to the original autonomous quotient.
- Instantiate the result for all required stored continuation families and both moving directions, without changing selected parameters, endpoint data or tracks.

## Audit inventory

There are currently two owned implementation origins and eleven required exported heads: one definition (`DensityReading`) and ten theorems. Neither file currently contains a source-written private declaration. This fact does not establish an exhaustive compiler declaration count: private and generated declarations must be enumerated from actual module ownership in the full imported environment.

Use the established exhaustive audit pattern: direct public and `import all` imports for each owned module, closed actual types with exact source-declared kinds and owners, complete rendering of all exported types and the bodies of all contract predicates, and recursive axiom checks over every actual-origin declaration. Only `propext`, `Classical.choice` and `Quot.sound` are acceptable. The final audit must include the complete later-owned module inventory and required public heads; this draft list must not be used as if it covered the final assembly.

Fresh strict compilation and independent original-artifact validation remain mandatory before mathematical acceptance or any blueprint status change.
