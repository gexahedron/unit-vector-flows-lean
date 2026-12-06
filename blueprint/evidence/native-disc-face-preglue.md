# Actual maps for marked minimal-disc faces

## Current acceptance boundary

This contribution constructs explicit trial maps from the original marked disc and full Hamiltonian chord. Independent mathematical source review passed. Strict Lean 4.36 checks have passed for the domain algebra, its exterior estimate, and the fixed-cutoff/side-coordinate module. An initial physical-map check was resource-killed during import paging. A bounded diagnostic subsequently isolated ordinary elaboration issues, which were repaired and independently reviewed; fresh checks of the physical-map chain and exhaustive audit are pending. The exact current source hashes and observed root checks are in `native-disc-face-preglue.json`. **The broad `face-pregluing` action remains Open.**

The seven implementation modules and audit are additive. No other contributor's proof source, selected family, blueprint status, dependency arrow, frozen position, or manuscript is changed.

## Explicit construction

One actual smooth cutoff β is one on the radius-1/8 disc, zero outside radius 1/4, and takes values in [0,1]. For ε>0, the source insertion is

`c(ε,z) = (z - i ε β(z)) / (z + i ε β(z))`.

On the closed upper half-plane the denominator is nonzero, the image lies in the closed unit disc, and the real boundary maps to the unit circle. The map is smooth there. Where β=0 it equals1; where β(εz)=1 the exact scaled readback is `(z-i)/(z+i)`. The denominator norm is at least ‖z‖, so away from zero the displacement from1 is bounded by `2ε/‖z‖`.

The lower physical coordinate is `(s-node)+it`; the upper coordinate is `-(s-node)+i(1-t)`. Both preserve complex orientation. The original boundary mark multiplies this coordinate, so the supplied mark stays fixed rather than being normalized by a new disc choice. The map is then transported by the SAME original Hamiltonian flow, anchored at the attached side's time0 or1.

The resulting physical trial map has both original brane labels and equals the entire original chord whenever `|s-node|≥1/4`. It extends to the original native square with the full chord on both end edges, including corners. Every finite strip point reads back the explicit physical formula. Applying the same inverse flow on the scaled core reads the SAME original marked disc exactly; the valid core is proved to lie in the closed physical strip.

## Original fibres and witnesses

`AttachedDisc` accepts an already retained original disc, mark and endpoint equality directly. No preglue is supplied by its input. `fibreRepresentative` handles an element of the existing `MaslovTwoEvaluationFiber` by selecting one representative of that SAME full-class marked conformal quotient before node or scale varies. The quotient equality and original evaluation equation are proved; the original holomorphic structure, integral disc class and Maslov-two tag are retained. `fibrePreglue` is the actual compactified map produced from that fixed representative.

A quotient representative selected here is not asserted equal to a representative previously retained in a native endpoint chart or `FullBuilding`. That later consumer should use `AttachedDisc` with its retained representative, or prove the appropriate conformal/chart transport. This distinction is essential to the same-witness contract.

## Exterior convergence and precise limits

On ANY region in the closed physical strip satisfying one fixed bound `0<r≤‖sideCoordinate‖`, the coordinate distance from1 is at most `2ε/r`. Uniform continuity of the same original disc on the closed disc, followed by uniform continuity of the same original flow on `[0,1]×M`, yields the full original chord as the uniform exterior limit. The region may be longitudinally unbounded. The native fibre-map theorem accepts any positive scale net tending to zero and uses the exact physical readback.

There is no global uniform convergence claim across the bubble node. No derivative convergence, Floer equation, residual estimate, right inverse, nonlinear correction, smoothing-class identity, multiplicity-one collar, or `FullConverges` assertion follows from this raw-map construction alone. The class theorem identifies the inserted original disc's class; it is not the stationary-plus-disc surgery identity for the preglued or corrected square.

## Paper correspondence and action scope

The manuscript's fixed-boundary structures and Maslov-two boundary terms at `eq:pair-square` require precisely original marked discs on the two original physical branes. The construction retains those labels and their original full chord. The upper insertion reverses both real coordinates, avoiding an antiholomorphic reflection. Native positive-end `input` and negative-end `output` conventions remain unchanged. No scoped mathematical mismatch requiring a paper amendment was found.

The original-fibre construction is a substantive geometric producer, but the complete action still needs a literal attachment to the required native faces and their retained representatives/gauges, with the original selected local-S/ordinary data checked. The `face-list` classification is a separate Open action; the round minimal-disc charts are already Proved. Weighted residual/operator packaging and correction/collar consumers are separate obligations and are not assumed as preglue inputs.

## Independent review and prepared audit

The root-authored Cutoff, Map and Fibre proofs were independently reviewed by `/root/same_family_applications` and `/root/coordination_audit`; the Domain/DomainEstimates/Convergence proofs were reviewed independently by the root and coordination reviewer; Compactification was reviewed independently by the root and domain reviewer. The seven-origin audit was authored by the domain agent and independently source-reviewed by the root.

The audit requires all91 source-declared public heads, checks their actual owners, exports and declared kinds (18 definitions,72 theorems,1 inductive), and independently inventories EVERY originating declaration, including private/generated declarations. Recursive axioms must be among `propext`, `Classical.choice`, and `Quot.sound`. The91 figure is a source inventory, not an executed declaration count. Compiler execution and exact-artifact review remain mandatory before reporting audit acceptance.

## Compiler-guided source repair

The bounded Map diagnostic completed its import phase and checked all declarations. Its reported elaboration issues were repaired by exposing the exact image-membership goals, removing unused finite-dimensional/boundaryless/compact-target instances from pure disc lemmas, and passing the same original form-nondegeneracy proof explicitly to inverse-flow rewrites. The matching pure Fibre facts received the same scoped omission and inverse-flow repair. Independent comparison against the first published source passed; the maps, disc representatives, marks, classes and 91-head inventory are unchanged. The repaired exact sources still require their own successful strict root receipts.
