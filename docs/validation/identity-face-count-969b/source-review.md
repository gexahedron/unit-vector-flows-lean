# Identity-face count: source and original-contract review

Date: 2026-12-10. Claim: [#260](https://github.com/gexahedron/unit-vector-flows-lean/issues/260).
Action: `continuation-homotopies--identity-face-count`, manuscript §3.1.

**Status: source review only; the reviewed 12-root snapshot has not passed the complete Lean build or runtime audit.** This document does not authorize a blueprint status change or assert that the original action is accepted. It records the source-level contract, exact source identities, and requirements for acceptance.

The checkout base was `09692e7ad331ea1e78cf343b74824940234fcf71`. The blobs below bind the reviewed later working-tree revisions without assuming the SHA of their forthcoming checkpoint. In particular, they include the four direct original-selector corollaries and the source repairs prompted by the successive compiler diagnostics.

## Original statement and final exports

The original action asks for the native index-zero identity fibre for every ordered pair of complete original chords, at the retained common weight. Different chords have no such solution. An equal pair has exactly the stationary strip, whose actual native continuation weight is one. The review found no source-level weakening of that statement.

All names in this table are in `JainFirst.Unconditional.ContinuationIdentityFace`.

| Original obligation | Source-level result |
| --- | --- |
| Use the entire native zero-neck fibre, with its two full endpoint paths | `zeroNeckStripEquiv` supplies inverse conversions between native identity solutions and ordinary strips, preserving the map and endpoints. |
| Read index from the actual original selected joint section | `retainedNativeSection_fredholm_index` compares an arbitrary compliant supplied packet's literal `stateDerivative` to the ordinary full index. The final four `selectedNativeIdentity_*` corollaries specialize it to the unchanged `select_retainedStageSection`. |
| Exclude nonstationary index-zero solutions | `selectedNativeIdentity_index_zero_iff_stationary` derives classification from ordinary all-strip regularity and the actual derivative comparison. |
| No index-zero solution between different complete chords | `selectedNativeIdentity_fibre_isEmpty_of_ne` concerns the full native fibre and complete `HamiltonianChord` equality. |
| At most one index-zero solution for any fixed endpoint pair | `selectedNativeIdentity_fibre_subsingleton` supplies uniqueness as equality of native strips. |
| One stationary solution for equal complete chords, with original coefficient one | `selectedNativeIdentity_existsUnique_with_weight` gives existence, index zero, uniqueness, the map `u.map z = x.val z.2`, and the literal `installedContinuationWeight` of the original `relativeStripCoefficientView` equal to one. |

The direct selector corollaries take precisely the original retained selection windows `S`, the selected stage regularity `hStage`, the retained nonnegative weight, and the original outgoing/incoming spectral-rate witnesses. They introduce neither an arbitrary replacement packet nor a supplied index equality. They preserve the original `Kplus`, `Kminus`, their Hamiltonian parameters, the relative parameter `c`, the retained datum, and both endpoint paths. They hold for every `c`, hence for the retained choice required by the action.

The condition `forward = false → edge ∉ s` is the domain of the existing incoming-profile selector. The action already concerns proper stages `edge ∉ s`, including the empty stage, so this is not an additional geometric restriction.

## Actual derivative comparison and witness preservation

The old zero-neck producer proved the identity derivative equality locally but exported only a packet and surjectivity. That existential did not retain the equality. The proof here does not try to recover discarded information from `Classical.choose`, and it does not replace the old selector by a new choice with a stronger specification.

Instead, `RetainedComparison.lean` works for any supplied `NativeSectionChosen` with its existing physical readout properties. At neck zero, its reference map is the same ordinary strip. Its original frame, compact tube, trace planes, raw spatial tube, and physical first-jet bound are retained. `PrescribedNormalizer.lean` constructs an auxiliary ordinary section on that compact tube, using the original certified section's normalization. `SameCompactTube.lean` derives equality between the supplied packet's actual state derivative and this auxiliary linearization from the literal off-shell residual on the dense smooth core. The bare-plane wrappers avoid changing or recasting the selected operator in the public conclusion.

`FrameGauge.lean` constructs inverse bounded changes of physical frame on the full weighted raw first jets. `ExactConjugacy.lean` proves the product-rule residual intertwining for the two actual linearizations; it uses the original zero-Hamiltonian strip equation and the same normalization. The auxiliary section is then Fredholm with the same index as the original ordinary certified section. No target Fredholmness, target index formula, or numerical index equality is assumed. The reference-frame bound is obtained from the supplied physical feature bound, and the ordinary-frame bound from its actual section background.

Ordinary all-strip regularity and the established nonzero translation-kernel argument then exclude nonstationary index zero. The retained outgoing/incoming stationary-index results handle the converse. The coefficient computation identifies the original relative coefficient view with the autonomous class of the same map, proves that stationary class zero, and evaluates the installed original character at zero.

The generic implications in `Count.lean`, and the strengthened alternative existence theorem in `Selected.lean`, are useful auxiliary results. They are not the evidence for closing the full original action. The final evidence must use the direct existing-selector exports in `NativeCount.lean` and their actual derivative/weight dependencies.

## Chosen-proof prerequisites

After complete source-qualified compilation and independent runtime review, the source-level proof supports marking this action **Formalized**, with its statement and assumptions kept verbatim and its active dependencies revised to the actual proof. No unconstructed geometric input was found for this count itself.

| Established input | Exact role in the proof |
| --- | --- |
| `cylindrical-test-curves--all-strip-regularity` | Supplies the retained original selections and all-strip regularity at the selected stage parameters; includes stationary regularity transitively. |
| `cylindrical-test-curves--selected-comparison-endpoints` | Supplies the two original opposite moving comparison families with the retained endpoint datum and supports. |
| `continuation-analysis--parameter-data` | Supplies the original relative round-trip datum and its exact zero-neck identity. |
| `continuation-analysis--common-weight` | Supplies the retained common weight and both-profile spectral/rate witnesses on the original proper stages. |
| `capped-weights--continuation-moving-track-labels` | Supplies the actual relative coefficient view and common original moving labels. |
| `cylindrical-comparison--autonomous-continuation-weights` | Identifies/evaluates the installed coefficient for the autonomous identity map. |

These nodes are recorded as `proved` in the reviewed blueprint. The source chain was also checked: `movingRelativeContinuation_fullEndJets_of_retainedRates` consumes the two exact retained rate witnesses and the original comparison families; `exists_movingRelative_nativeContinuationSection` constructs the physical readout packet; and `SelectedIdentityAdoption.select_retainedStageSection` is the existing concrete selector consumed by the new corollaries.

Thus the new count proof does not assume the open general parameter-Fredholm theorem, a finite continuation operator, or the remaining native open-neighborhood/homeomorphism realization in the larger parameter-sections action. The physical section construction needed here is already concrete. The old identity-face-regularity prerequisite is also unnecessary for this proof: the actual derivative comparison and ordinary regularity derive the needed index statements inside this contribution. This assessment concerns this one action, not an unconditional proof of the whole Jain conjecture.

## Exact reviewed sources

All files below are under `JainFirst/Unconditional/ContinuationIdentityFace/`. The public-head counts are the source inventory checked against the manifest and Audit; they are not yet runtime declaration counts.

| File | Git blob | Required public heads |
| --- | --- | ---: |
| `Index.lean` | `cf10584b17c516e574742c65b5fee820ece16788` | 8 |
| `Stationary.lean` | `ff8d6f00cb097ecc04d9b12565b5a59468110325` | 3 |
| `Weights.lean` | `c6b3a8a95cd83e4c941a5d961ec7efb04ff0dc36` | 3 |
| `Count.lean` | `00c18301fc793b5ce089625c33d121737d481beb` | 7 |
| `Selected.lean` | `54e2109ce9aceb7494219047463b81a0c3f0c6c0` | 1 |
| `FrameGauge.lean` | `a407300fb3721d3bd2252318cc2c980e4f3e1d27` | 12 |
| `ExactConjugacy.lean` | `8cc86b5b7b3cc371c5493fb596ff6489617b1b4d` | 4 |
| `PrescribedNormalizer.lean` | `61a58b9f8bf0902ebf1a8d49d694d79160873506` | 1 |
| `SameCompactTube.lean` | `7e203d132a7cfd6489aa753e25ad6a4ef4a23a91` | 4 |
| `RetainedComparison.lean` | `fe58123242aba951032f325aff46fffa54bf6562` | 3 |
| `NativeWeight.lean` | `255bbb208bf6985dac65d14f9bb068dc3a155d20` | 3 |
| `NativeCount.lean` | `36d0f0234a73dd8b328a90ee0369ef7e543295d0` | 21 |
| `Audit.lean` | `024fe3c1852e87885e00896a1ae5ae61d03ed17a` | audit |

The manifest is `ci/lean/contributions/identity-face-count-20261210-969b.json`: 12 implementation roots and one audit, for exactly the claimed action. The checked source inventory is 70 distinct public heads: 64 theorems and six definitions. The four direct selector theorems are included.

## Runtime requirements and review limits

Audit's source requires all 12 actual module origins, verifies every required exported head's declaration kind and actual owner, prints complete closed elaborated public types, and expands the bodies of all six contract definitions. It rejects omitted renderings. It dynamically enumerates every declaration owned by each implementation module, including private and generated declarations, and recursively collects axioms. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Acceptance still requires a successful fresh build of every owned root and Audit from the exact published source, with source-qualified dependency reuse; review of all 70 elaborated public contracts and six expanded bodies; and an independent inspection of the exhaustive runtime origin/axiom records. A successful cache restore or dependency warmup is not acceptance. Any later change to a listed source blob requires a renewed binding and review of the affected contract.

The first hosted run, [48540325453, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48540325453), compiled an earlier eight-root source snapshot `a12d704ca6acfa7f1b806e1fa334b091135061a1` under workflow head `7448ac2067c0d9d643cdb03e47f7547d2418c246`. It returned real source diagnostics; it does not validate this expanded snapshot. The full retry [48546364632, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48546364632) checked source `78d6c0da9a4f4a11bbcf5ff76661c645565c99e7` and returned further elaboration diagnostics. The next retry [48551070967, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48551070967) checked source `0970776ee1dfee2b8645c09560b53301fe6c29d0`; it still failed in FrameGauge and Index, while the SameCompactTube repair passed. The present blobs include the resulting repairs: literal section-variable binder types, removal of contextual projection quotations, explicit inclusion of proof-only section hypotheses, a compact bound for the continuous real-valued derivative norm with the canonical operator-space instances, and an explicitly typed chain-rule comparison. These preserve the intended mathematical statements and assumptions, but remain unverified until the next complete run. The next full attempt [48555161614, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48555161614) checked source `fd29d01c2f44941901e83f1fdf1ac4c22f588936`. FrameGauge and Index now passed, while Count and ExactConjugacy returned concrete errors and downstream roots remained blocked. The present Count repair retains the intended endpoint name through explicit substitution. The present ExactConjugacy repair uses the existing public closed-strip neighborhood theorem, the canonical bounded-continuous-function norm scope, an explicitly typed derivative of the same continuous linear map, and the nondeprecated addition lemma. The full next snapshot and exhaustive Audit remain unaccepted. The imported peer identity-section work was taken from immutable PR #205 head `59d68d1204d8a9b14ea2dfcc15f7a0ca7f667e74`; its source qualification and acceptance must also be preserved in the final evidence. The exact fourteen imported dependency sources and their matching V14 compiler-source blobs are recorded in `peer-dependency-map.json`.

The following exact-source attempt, [48560638416, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48560638416), checked source `6bff486b22bde939aaaf6317c919349f6a4798db`. Nine owned roots, including Count, passed; ExactConjugacy failed and the remaining dependent roots and Audit were not accepted. The newly reviewed ExactConjugacy blob addresses those actual diagnostics only. It fixes the translation function explicitly in the affine-jet chain rule; reads the horizontal derivative directly from its definition and the unchanged exact zero-section map; follows the compiled model-space additivity proof for the actual residual; installs the canonical spatial-jet norm instances inside the bound proof; names the same compactified frame point; and beta-reduces the variation equality before rewriting. These changes do not modify any public contract, import, normalization, operator, or required audit head. The parent and paper-alignment collaborators independently approved the source repair; the next full compiler run and exhaustive Audit are still required.

The next exact-source attempt, [48565324973, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48565324973), checked source `6a061f91a9e912e1b9abd7d40bbcfbdb407b21d3`. ExactConjugacy produced no elaboration or type errors, but strict warning rejection still failed it: an unreachable tactic after `convert!`, two unnecessarily included finite-dimensional instances on its private zero-residual lemma, and the proposition-proof style for two local canonical instances. Nine other attempted owned roots passed; the dependent comparison/count roots and full Audit remained unaccepted. The present warning-only cleanup removes the unreachable tactic, scopes `omit` to that private lemma, and uses `let` for the two local instances. All four public contracts, their finite-dimensional hypotheses, the actual operators, and the strict warning/audit gates are unchanged. This source is not accepted until the next complete exact-source build and independent runtime review pass.

A separately authenticated external batch supplied diagnostic feedback for the identical old `RetainedComparison.lean` blob `f095c103baa00dc50320d76249f90a1dab034b9d`: the three local-notation projections `v.map` and `v.Nonstationary` were parsed as unresolved qualified identifiers. The external source was `3e28ae2682eea44da09b49ae79a5f8bef5114c64`, artifact 16417311030 (ZIP SHA256 `24424055a5a62acd995a847fc9f3f88ed961a94a6e802a111c0a47127e45aeb2`). Its ExactConjugacy blob `fdbd4c8dec65f9d2983c79a817f188cf7aaa5e8f` differs from this contribution's `8cc86b5b7b3cc371c5493fb596ff6489617b1b4d`, so the external run is used only for matched-source diagnostics and supplies no acceptance for this contribution. The revised RetainedComparison writes the exact existing `zeroNeckOrdinaryStrip hQ W s p b Kplus Kminus bplus bminus c u₀` application before each projection. This is precisely the former local notation's expansion; no mathematical premise, selected packet, derivative, endpoint, weight or parameter changes. The independent frontier review checked the complete three-error log and the exact three-projection diff. Our own exact-source run [48569903439, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48569903439), pinned to `e3587bdf66c6e903ea6a0eee55de32e0f2fbb2e0`, remains the authority for that earlier source; the present candidate needs a new exact-source check before acceptance.

This review was performed by the frontier-audit collaborator separately from the final count/selector assembly. The reviewer authored `Index.lean`, `FrameGauge.lean`, `ExactConjugacy.lean`, and `SameCompactTube.lean`, so this document is not an independent review of those four implementations. Independent original-contract and runtime review remains required for the complete contribution. No paper correction was indicated by this source review; compiler errors or a later contract discrepancy must be reported before acceptance.
