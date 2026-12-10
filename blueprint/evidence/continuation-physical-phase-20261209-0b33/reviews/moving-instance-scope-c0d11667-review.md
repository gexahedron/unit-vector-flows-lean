# Moving instance and model-scope repair: independent source review

**Result: source-level GO for the eight implementation changes at `c0d11667c07b310c17fec24e0b65c2e0e3784730` relative to `e777745d0d7d9f7c78892752fd89dc633ff1e988`.** Full compiler and action acceptance are separate obligations.

## Exact implementation delta

Every complete reviewed file reconstructs the baseline byte-for-byte after removing one six-name `attribute [local instance]` block and compressing the displayed `IM` and `Target` expansions. No other import, proof body, public head or mathematical premise changes.

| Implementation file | Reviewed candidate blob |
|---|---|
| MovingAlignment.lean | `21b2eb1a097ce55dbf777c9618a003d25551a898` |
| MovingContinuity.lean | `3346c037f9c707ab907d880491b8cf6eccf50119` |
| MovingNativeContinuity.lean | `9d869727fc58e2ba9c48b094969036ba3bdb91e4` |
| MovingPhase.lean | `8a32c3123a25c89637c0d1188d00464c5448f905` |
| MovingReference.lean | `7e49abc1a058ad7cb2cd21c35f36fb2812c131e9` |
| MovingTube.lean | `fc1bd081ad7c2bc763660ad0d78a46f66aea7716` |
| PaperPhaseContract.lean | `d215c034ddb5a9876a06c9e3209d10e2d32979ff` |
| PaperReferences.lean | `fe01e80745041fb290bda24cd3c9f73acac4c663` |

The six activated definitions are the original `ContinuationBreakingFrames.movingAssemblyBaseNormedGroup`, `movingAssemblyBaseNormedSpace`, `movingAssemblyFeatureNormedSpace`, `movingAssemblyFeatureDerivativeNormedSpace`, `movingAssemblyJetNormedSpace`, and `movingAssemblyJetProper`. Their source is `MovingAssembly.lean`, blob `43768ef7571aa1978ee806ee42ba01a61ea32985`, identical in the candidate and freshly checked main.

They construct the original product and continuous-linear-map normed structures and finite-dimensional properness under the existing `Fintype D`. Activating them does not add a properness hypothesis or create an owned declaration. Each file opens the original namespace, and the original definitions are exposed in a public section.

The explicit model is exactly the original product of the complex-plane model, the two real two-plane models, and `sphereProductModel D`. The target remains `CobordismFixedBoundaryAmbient (D → UnitSphere)`. The section's existing `D` is used directly. There is no factor permutation, dimension change or new family selection.

## Original mathematical contract

The reviewed formulas retain the literal source `StripW1p δ (T.frames R ...).planes 4`, the supplied gauge `G`, and `(G.gauge q).sourceEquiv δ hδ 4`. The native contract retains its original positive source-ball radius, open neighborhood, base membership, source-ball inclusion and joint native-map continuity. The conclusion appends dual-norm continuity through that same gauge.

The later-ray construction uses `G.pullbackParameters` with `neckRayInclusion`. It raises only the neck threshold. It does not choose a replacement gauge or frame family.

The nonlinear comparison uses the full original tube radius, equal to `T.coefficients.radius`. The phase pullback applies to every state in the original `tube.region`. Negative phases retain shift `R`; positive phases retain shift `-R`. Both values of the original moving-direction Boolean remain covered, and reference existence still requires the autonomous endpoint's original `Nonstationary` hypothesis.

The full-fibre readout formula matches upstream `FullFibreReadoutNatural` exactly and remains outside the base/gauge quantifiers. Upstream `HasLocalGaugeNativeC1` projects through the unchanged adapter's `h.2.2`, preserving the same witnesses and native map. The all-nine `PaperContinuation` attachment is unchanged. The final native-C0 route adds no feature-continuity premise.

## Corrected census

The candidate carries primary audit blob `7a0b4583cc1e1f7b5b39a18e08b5c11def69d88f`, independently reviewed previously. The eight activation/alias changes create no new heads.

| Scope | Implementation owners | Required heads | Expanded definitions |
|---|---:|---:|---:|
| Primary | 33 | 257 | 55 |
| Selected-predecessor integration | 34 | 263 | 56 |
| Native core | 12 | 49 | 7 |

The corrected integration audit is `c883a7d04c4c77bd67bbf32eb033cb4028b0cba3`; the unchanged adapter is `a64b31d1b66bba66cfd05ae608486bc31c8e0946`. The JSON records all 33 current implementation source pins.

## Exact predecessor direct-import audit

The checked main is `a82fc0b38e1b6aa4da03ce4247a5380087c3b45e`. PR134 remains open at `ce64be11f681e2d7f4a14d503af8c8fc723df174`.

All 57 predecessor Lean files were fetched and pinned: 56 implementation files and its audit. Their 192 internal import edges resolve inside that namespace. Their 85 external import edges name 57 unique direct imports:

- All **51 JainFirst project imports** exist on checked main and have **identical Git blobs** to the predecessor.
- The other six imports belong to Lean, Mathlib and TauCeti.
- `lean-toolchain` and `lake-manifest.json` also have identical blobs between checked main and the predecessor.

No required unmerged project source outside `ContinuationEquationContinuity`, and no different direct project source, was found. The complete comparison rows and importer lists are in the JSON.

This is a direct-import audit. It does not certify the external recursive import closure or compiled-cache compatibility. Those remain checks on the actual candidate tree.

## Concrete main-preserving composition plan

Use the following ordered parents, with the **tree based on the first parent's current main tree**:

1. Main: `a82fc0b38e1b6aa4da03ce4247a5380087c3b45e`
2. Predecessor: `ce64be11f681e2d7f4a14d503af8c8fc723df174`
3. Reviewed primary: `c0d11667c07b310c17fec24e0b65c2e0e3784730`
4. Prior isolated integration: `1cc2a9dfa125af99febb8852962ba3a5eb546afd`

The fourth parent preserves ancestry only. Do not copy its stale source tree or use it as the base.

Both contribution namespaces are absent on checked main. Add the exact 59-file predecessor namespace—57 Lean files plus its contract and original-action metadata—and the complete current primary phase directory: 33 implementation owners, its two audits, and contract. Add the unchanged adapter and corrected integration audit. Outside those namespaces, add only explicitly owned contribution, evidence and recipe paths.

Before publishing, verify a complete tree inventory: every main path outside the explicit owned allowlist must retain its exact blob and mode, with no deletion. Also verify all 33 primary implementation blobs and the adapter against the pinned source manifest. A capped GitHub comparison is insufficient for this preservation check.

Create new current metadata recording `MAIN_SOURCE`, the four ordered parents, the exact 34-owner/263-head/56-body inventory and source hashes. Preserve historical metadata unchanged. Strengthen the owned helper's main-source and parent-order guards, and repin its composition, inventory and audit blobs. Keep the common CI/gate, strict fresh validation, and all audit checking algorithms unchanged.

After independent preservation and recipe review, validate the exact candidate through the existing common gate. The old isolated integration must never be directly merged. No merge or action-status promotion is authorized by this source review. Re-pin and repeat affected checks if main or a chosen source advances before construction.

## Review limits

The reviewer authored several moving phase modules; this is independent verification of the parent's narrow repair and a direct dependency inventory, not non-author mathematical acceptance. No Lean process was launched, and no new strict receipts were reviewed here. Only review files on the reviewer's helper branch were published; no primary, predecessor, main or integration ref was changed.
