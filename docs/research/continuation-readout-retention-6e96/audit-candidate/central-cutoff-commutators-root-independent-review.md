# Independent source review: actual central cutoff commutators

Result: PASS for the mathematical contract and source/API review. This is not a Lean elaboration or fresh-build acceptance.

## Immutable candidate

- Commit: `920463adbd06584d14bdcfb1f05a0c222bc04709`
- Tree: `0d8e06d9be9f5392c32711b88c2af66b6cbe8a12`
- Research owner: `docs/research/continuation-readout-retention-6e96/central-cutoff-commutator-candidate/JainFirst/Pairwise/NativeContinuationPreglueCentralCutoffCommutators.lean`
- Full public source: 21,933 bytes; SHA-256 `199295558e9873d921c219f00032f209d834595259aa51b368347937d7527805`
- Git blob: `b9c0720d1c8f1c76d839614131c24f2e1e7d8adf`
- Public suppliers: `exists_negative_originalCentral_cutoff_commutators` and `exists_positive_originalCentral_cutoff_commutators`.
- Two explicit private lemmas; four local instances. Generated declarations must still be enumerated from the actual fresh compiler audit.

The root reviewer read the complete native source and the complete immutable public source and checked their SHA-256 and byte agreement. The two signed proofs were read separately.

## What is proved by the source

The original continuation component C, its actual state x, parameter a, nonnegative geometric weight δ, readout geometry g, original end jets, and the same breaking-frame family T are fixed throughout. The actual coefficient N of the derivative of C.sectionMap at (x,a) is chosen before the neck R. One positive constant B is then chosen before every R and before the proof hR that the original T is defined.

For every R at least 64 and every original hR, the conclusion supplies the coefficient L of the derivative of the actual W := T.frames R hR at its zero section, together with the pure-longitudinal identities for both coefficients. It also retains the exact central forward and reverse fibre maps, their full first-jet bounds, all four completed map-norm bounds, and their complementary partition identity on the closed strip.

Both completed operator commutators have norm at most (64 * cutoffDerivativeBound / R) * B. The operators act at weight zero only after using the smooth-weight symbols associated with the original δ. No new geometric weight or translation-isometry assertion is introduced.

## Checks of the proof

1. The private smooth-weight lemma changes only the value slot. At the pure-longitudinal jet (0,v,0), the weight correction vanishes because its value slot is zero. It therefore derives, rather than assumes, the longitudinal identity for the actual smooth-weight symbols.

2. The private exact-cutoff lemma applies the independently reviewed full-jet longitudinal product-rule estimate to a local exact covariance identity with error zero. It then applies the completed fibre-map commutator bound. It does not use a pointwise value-only surrogate for the derivative.

3. In each application, the covariance is supplied by the actual central completed-coefficient theorem. The forward direction uses L, N and componentToPreglueReadout. The reverse direction uses N, L and preglueToComponentReadout. The coefficient and frame order are swapped explicitly.

4. The local domains are strict: z.s > -R/2+1 in the negative case and z.s < R/2-1 in the positive case. The closed supports of the central guard and complementary weight lie inside these domains by the exact central-cutoff support theorems. The generic product-rule lemma handles the entire complement, including vanishing of the full cutoff first jet outside its closed support.

5. Smoothness and boundedness of both raw readout matrices come from the actual solution and the same original retained geometry. The proof restricts their closed-strip smoothness to the local open domain and uses the existing closed-strip bounds on open-strip points.

6. The scalar cutoff bounds are used with their correct components. The central guard derivative is bounded by 64*c/R. The complementary derivative is bounded by 16*c/R and then by 64*c/R using c >= 0 and R > 0. The value bounds are derived from membership in [0,1].

7. The uniform constant is B = max 1 (max (Bcut*(2+c)) (max Bcut Braw)). This dominates the existing completed source-map norm, the target-map norms, and the raw matrix bounds. Monotonicity with k >= 0 transfers the full derivative bounds Bcut+k*Bcut to B+k*B.

8. The actual central partition is retained unchanged. The proof does not claim that the preglue solves its equation globally, and it does not discard the residual away from the local central region.

The source contains no new inverse premise, requested commutator estimate as a hypothesis, replacement retained chart, weakened phase, arbitrary radius change, axiom, or sorry.

## Dependencies and limits

The completed coefficient bridge is frozen at `65b595272d922c54809fba2181d529e89ec4dc68`, source SHA-256 `6bcda95e67c2112c399bd09ef5b882a7548cd3cea7e3d8615836838ca9aa153d`. The generic cutoff-defect bridge is frozen at `5ccce487cd020038c412a8065340b969158a47c5`, source SHA-256 `c2c9e8d5dbdd341fe7eb22e7aced584057e94b0db80eb6185ad85b7bca147fb2`. These remain source-reviewed research dependencies until actual compilation.

The retained-state coefficient prerequisite is undergoing its original four-root fresh build after repair `212b991cad55c959696cb951dffb5c2d8814d8dd`. That repair changes a direct private-owner import and product-zero normalization only; this review does not treat the failed earlier builds as acceptance. The separate half-strip package supplies UniformJets but its own pending status must also be preserved.

A minimal transitive owner inventory and exact fresh-root audit are required before production integration. The ordinary completed commutators, component inverses, physical phase response, and common finite-family inverse bound remain to be attached. The full action `continuation-maps--breaking-sliced-inverse` stays Open. No blueprint or manuscript status is changed by this review.
