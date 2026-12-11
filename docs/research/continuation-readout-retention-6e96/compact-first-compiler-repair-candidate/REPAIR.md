# Compact directional first compiler repair

This is an author-prepared, source-only candidate for the actual failure of run **48698300057**, attempt **1**, job **149691102690**. Independent review and a new hosted strict replay remain required. No Lean or Lake command was run locally, and the failed run is not accepted.

## Exact source and diagnostics

The source parent is `13a796f54bb3cc4a5eb61b3a704219020ef6acbc`, tree `e421fab1b9d31c7a7963f2e8c5fac3fed1926a5f`. The sole proposed production owner is `JainFirst/Pairwise/NativeCompactPhysicalOriginalDirectional.lean`. The original source has 30,576 bytes and SHA256 `0feff6e57e3bb0fd9915e8ccc4b03637a5bade4d1dc6cf022ad29dd4b7382a25`; this candidate has 30,527 bytes, 512 LF, and SHA256 `69c56a9af2c72847d0beca5d60f88d6bad3d23153549c6cbb5a869f66b83833d`.

The original 3,634-byte incremental log has SHA256 `3aa954289672293546454eb8a052418a545b8f226c7ffa7a85b93dbcec2a2389`. The indexed compiler output reports one error at the private helper's Lagrangian hypothesis, two deprecated simplifier names, and a downstream uses-sorry warning at the public theorem. The source contains no `sorry` or `admit` token. The original summary records exit code 1 and no acceptance. The source-order relationship makes the public warning consistent with the failed private declaration; only a later strict run can establish that it disappears.

The diagnostic inventory independently binds the source, producer `896b385fa50e9ce56902cce71002ed46077bd784`, run and attempt. A read-only native ZIP check reproduced all 13 indexed member hashes, compared the three already materialized plan/summary/incremental copies and the index byte-for-byte, and confirmed the original owner equals its complete public source. The ZIP has 14 unique safe members including the index. No additional extraction was written. The archive and complete job are not part of this research checkpoint.

## Three source sites

1. Join `.IsLagrangian` directly to the completed `continuationActualForm` expression in the private helper's existing `hLag` hypothesis. The existing original-form, boundary-point, and plane arguments are retained. The production `NativeSelectedContinuationFredholmCompactActual` owner at the same source revision uses this exact attached-field syntax when deriving its actual Lagrangian boundary planes. The previous private declaration failed to elaborate, so this record does not claim that a previously accepted private telescope was preserved; it restores the written intended predicate.
2. Replace the first `ContinuousLinearMap.smul_apply` simplifier by `smul_apply`.
3. Make the same replacement at the second occurrence.

Pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` declares the old protected name as a deprecated alias of the root theorem `smul_apply`. Both replacements therefore use the same canonical simplification rule, without changing either shifted-potential expression or its algebraic proof. The manifest pins both this Mathlib revision and TauCeti `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`; the exact primary source identities are in `PRIMARY-SOURCE-PINS.json`.

## Preserved mathematical scope

The entire public `actualCompactRetainedChart_directional_rightInverse` declaration, from its name through the end of the file, is byte-identical. The first private helper, all imports, options, local instances, and proof prefix before the repaired helper are byte-identical. The only body differences inside that helper are the two deprecated-name replacements. The other three implementation copies are unchanged, as are the audit, parser, manifest, compiler controls, and five-root scope.

The original supplied compact chart, branes, physical frame, nonzero endpoint potentials, scalar shifts, and weighted onto input remain exactly those in the prior source. This repair adds no inverse, Fredholm, zero-potential, centred-state, or desired-estimate premise. It does not claim that the centre theorem alone attaches an arbitrary state; the separately reviewed original-state and named-brane owners retain their existing roles.

## Mechanical validation and publication boundary

`EXACT-REPLACEMENTS.json` records two replacement groups affecting exactly three sites. Native forward substitution reproduces the complete candidate, and its exact inverse reproduces every original source byte. The complete unified diff is included. No compiler, receipt wrapper, fresh audit, or binary replay was invoked for the candidate. This is an isolated research copy; production promotion and controller activation belong to the root reviewer after an independent source review.

The full breaking sliced inverse action remains **Open**.
