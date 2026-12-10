# Retained homotopy small energy — full-source checkpoint

Owned action: `continuation-homotopies--parameter-small-energy`; claim #231; draft PR #232.

This is a full-source checkpoint, not acceptance evidence. The active blueprint is unchanged. The final theorem `retained_homotopy_small_energy` is now written, and development compiler corrections are in progress. Fresh audited acceptance has not yet been obtained.

## Exact target

The relative direction pair c is fixed before the threshold and constant. The conclusion then quantifies over every T >= 0, every original native solution between complete chords of the same retained member, every point of the closed strip and every radius 0 < r <= 1/4. It uses the actual translatedData, lowerTrack, fixed upperBrane, original continuationDensity and original fixed ambient inclusion. The existing retained geometry constructs both closed Lagrangian embeddings, and translatedData_uniform_confinement supplies the common compact target.

## Proof

A compact real parameter is lifted as a constant holomorphic coordinate; it contributes zero area and zero derivative. Pointwise vertical tameness, openness and compactness construct one graph area coefficient. Compact tangent quadratic domination constructs a uniform comparison with the actual continuation density. A jointly smooth ambient extension of the actual gauge constructs a uniform derivative readback. The central theorem has local equation and boundary hypotheses so that it applies to exact translated readings without pretending that a local reading is a global one-way solution.

For T >= 1 the exact affine members b_first + alpha(T)c_first and b_second + alpha(T)c_second are retained. For 0 <= T <= 1 two fixed source patches suffice. Exact autonomous collars allow remaining source centres to be moved into the same bounded reference patches. A finite minimum of four thresholds and sum of four derivative constants supplies the all-neck estimate.

## Review and validation status

Independent mathematical source review approved the constant-coordinate construction, finite-cover taming argument, compact quadratic energy comparison, full within-closed-strip ambient derivative readback, exact source recentering and final retained-geometry instantiation. The final statement contains no supplied uniform chart, taming, gauge or confinement bound. This review is distinct from compiler acceptance.

The contribution manifest lists all 21 implementation roots and one exhaustive audit root. The audit checks exact originating modules, required public declaration names and kinds, full types, all generated/private declarations and recursive axioms, permitting only propext, Classical.choice and Quot.sound. It is not yet a passing audit receipt.

Development compilation uses the unchanged local_ci controller with source-qualified native Linux caches. TranslatedParameters and TranslatedSmoothFamily have passed; remaining new roots are being corrected and checked. No action status promotion or merge is claimed at this checkpoint.

Latest main reviewed: 12c328d9fde7d002071c04dbacc8672493899ad8. The original action contract is unchanged and the intervening proof-reduction merge changed no Lean source.

## Paper conventions

Finite-neck affine parameters agree with the manuscript. Local source balls use the established repository metric on R x R, which is the max norm. Euclidean discs are obtained by using the inscribed max-norm ball of radius r/sqrt(2), positivity of the original density, and doubling the derivative constant. This elementary norm conversion is a proof-level explanation, not a separately compiled conversion theorem at this checkpoint.

## Offline recovery and hosted validation

The local execution host became unavailable before complete compiler and audit acceptance. Recovery commit `1df408cbf86de5b8f117208579005f549484dd6f` preserves the five pending source repairs and the independent mathematical review; all six recovered branch files were fetched again and checked against their intended contents.

Validation now resumes through the unchanged official repository workflow and contribution manifest. The matching main cache baseline is run `48480698927` at `bb695709`, with native ABI `46bc52e7df9951794fac271d46a5013a`; using that cache does not itself establish acceptance of these new sources. Implementation compilation, exhaustive audit, and original-action acceptance remain pending. The active blueprint is unchanged.
