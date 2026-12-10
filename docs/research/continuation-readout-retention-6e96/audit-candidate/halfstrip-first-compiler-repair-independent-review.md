# Independent review of the first actual half-strip compiler repair

**PASS, bounded source/API review only.** This review binds the exact two-owner repair at `63b8180deca2f74a6e68ffc090e8b7808d532ac6` to the original failed run `48657016859/1`. It does not assert successful elaboration, fresh receipts, or proof acceptance for the repaired package. The unchanged twelve-root fresh gate and exhaustive audit remain required.

Reviewer: `/root/evidence_review`. Date: 2026-12-10.

## Exact immutable delta

The candidate is a direct child of `bd272c1b68e4ce3b0ae6444f9331635835f8fbef`, tree `a8269d55dcd27329208897a39c26d491b3cdbff6`. The complete public Git comparison contains exactly two modified implementation paths and one added diagnostic document, `docs/validation/continuation-ordinary-halfstrip-symbol-6e96/source-promotion/first-compiler-repair.json`. I fetched and read both complete public source files and independently compared them with the frozen native candidates. The only other added blob is `ab76f0d042bb8db8274ff4bf7d36a2b509b67432`.

| Owner | Original SHA256 | Repaired SHA256 | Repaired bytes / Git blob |
|---|---|---|---|
| `JainFirst/Pairwise/NativeContinuationPreglueReadoutUniformJets.lean` | `5d3c8fea5d4273395d4b458f1d08c7355aec767d0fa6b9cd0b9a54cd5f31e8f4` | `3eefb1120061f1a60ddd15544ea3a0161dd2ae5e3a303d15f474bd39369082c7` | 15,984 / `e0d9f23d2a970863dddec2678e14204bb6d342a3` |
| `JainFirst/Floer/V4/PairExistence/SpatialTubeAmbientPairJet.lean` | `048cabe0bfcdaa94d31df89f1f3c2299cbe9c1422ba98a1ae87227419970c229` | `31e5a9dbdd7e2d43c0a9fbee16127b83da5302d3e9c5ab076785784f2ac32fd0` | 11,140 / `cb922c9afea983f92e92f78194bff8df8f1e99dd` |

The original copied source bytes and the original incremental log were read from the authenticated failed-run packet. The incremental log is 13,502 bytes, SHA256 `63890c8959b5a0cc0af4699587f7b616dbb22cb104038607032bc17ccb0f82dc`. The frozen disclosure `repair-details.json` is 4,531 bytes, SHA256 `094e6154e322140b547f202528b39bcdebc155da9de7944c81900c9870a1412f`.

I reversed each disclosed change, with occurrence checks, and recovered every original byte in both files. The Git comparison proves that the other ten fresh roots, the existing exhaustive audit, the contribution manifest, parser, and control files are unchanged. No heartbeat or warning budget changes are included.

## Original diagnostics and exact response

The actual failed run reported only the two listed owners as failed. In UniformJets it reported the unqualified closed-strip mismatch against the original `Floer.closedStrip`, a shifted membership `change` failure, and incompatible smoothness domains. Its repair is exactly 31 standalone `closedStrip` spellings qualified as `Floer.closedStrip`. The full mathematical review of that owner is separately assigned to `/root/witness_geometry`; this report independently verifies its complete literal delta, domain intent and header preservation.

In SpatialTubeAmbientPairJet, the actual log reported the missing `∞` notation scope at the local `Fact`; unqualified open-strip memberships; the private tube smoothness helper being unavailable; two unresolved smoothness-order obligations; failure to infer the model tangent-space addition/subtraction through an untyped local differential; an unreduced shifted time coordinate; and an underdetermined product projection derivative. The repair contains only the disclosed responses:

1. Eight original strip-domain spellings become `Floer.openStrip`.
2. `import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition` exposes the already-imported private helper. The existing public import is retained.
3. `ENNReal` is added to the local notation scopes for the existing `Fact ((1 : ℝ≥0∞) ≤ 4)`.
4. Both original affine insertion functions receive explicit `ContDiff ℝ ∞` witnesses before the existing manifold differentiability conversion.
5. The existing embedding differential is explicitly typed `E →L[ℝ] W`.
6. `dsimp only` and `simp only [add_zero]` normalize the original shifted time expression before the existing residual algebra.
7. The actual first and second product projection derivatives are explicitly typed; the original derivative chain uses their `.fst` and `.snd` consequences.

All of these are bounded responses to the authenticated diagnostics. This is a source-level repair hypothesis until the unchanged hosted gate compiles it. It is not a claim that the compiler already accepted the new code.

## Pinned API checks

The original production `JainFirst/Floer/StripDomain.lean` at `823065e09d10b0251c770b0f399ce9424fd15f50` is 2,554 bytes, SHA256 `838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93`. It defines the intended open strip by `z.2 ∈ Ioo (0 : ℝ) 1` and the intended closed strip by `z.2 ∈ Icc (0 : ℝ) 1`. The explicit qualification selects these original geometric domains. It does not replace the strip by a smaller interval or a stronger arbitrary smoothness region. Because the old unqualified spellings failed to elaborate at the intended domain, this review describes the intended-domain preservation precisely; it does not claim literal textual equality of the old and new theorem headers.

The exact production `SpatialTubeFrameTransition.lean` at the same baseline is 9,949 bytes, SHA256 `05a84ea72e2f2834d4c8c3c967c26ecbc97cc1c1a25ead461b49c246c6cb553f`. Its private `SpatialStripTube.tube_contMDiffAt_of_interior` takes the original `hz : z ∈ Floer.openStrip` and original fibre-ball condition `hx : x ∈ ball 0 T.radius`, and returns the actual full tube's manifold smoothness at `(z,x)`. The new direct `import all` is the exact visibility mechanism needed by the existing calls; it introduces no new geometric input or replacement tube.

The two typed affine insertion maps are exactly `y ↦ (z + (shift,0), y)` and `q ↦ (q,x)`. Giving their original smoothness order explicitly fixes the order used by the subsequent `mdifferentiableAt` conversion. It does not change their derivatives or any source translation.

The product derivative APIs were fetched from the exact official Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, file `Mathlib/Analysis/Calculus/FDeriv/Prod.lean`, Git blob `ca6c9ca11a73874b92fc7b30708b6af1fafb3c61`, 26,720 bytes, SHA256 `e7ecc434dce627691c5d2d757d9719cef9b784407e0559382c56d1ccf3d24375`. The public `hasFDerivAt_fst` and `hasFDerivAt_snd` give precisely the two stated continuous linear projections at `p : E × (E × E)`. Their `.fst` and `.snd` consequences then select the original longitudinal and transverse slots. The proof still differentiates the same coefficient-jet residual and retains both the principal derivative on the value slot and its action on the actual transverse state.

Primary API links: [original strip domains](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Floer/StripDomain.lean), [original private tube smoothness helper](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Floer/V4/PairExistence/SpatialTubeFrameTransition.lean), [pinned product derivative APIs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Prod.lean).

## Contract preservation

I read the complete 230-line repaired SpatialTubeAmbientPairJet source and its exact diff. The two public definitions, `ambientShift` and `coefficientJetResidual`, retain the same mathematical bodies. All six public theorem heads retain their original parameters and conclusions, with only the intended Floer open-strip qualification. In particular:

- `ambientShift` is the literal original physical tube under an affine source shift; no completed translation map or weighted isometry is introduced.
- Vertical and horizontal derivatives are the actual original tube/embedding derivatives on the full original fibre ball.
- The Gram reader is attached to the original embedding differential and original tube frame.
- The nonlinear residual identity retains the existing `hJ` and `hX` compatibility hypotheses, the same Hamiltonian pair datum, the original time coordinate, and the full nonzero zeroth residual. No equation-zero premise is added.
- The finite coefficient-jet derivative keeps the same value, longitudinal and transverse slots and all four terms.

A mechanical signature comparison confirms all eight source-written Spatial heads and all five source-written Uniform heads are exactly identical after normalizing only the explicit original Floer qualification. The Uniform set comprises its one private compact-reader helper, two public readout definitions and two public bounds. No parameter, witness, radius, weight, brane, frame, inverse hypothesis, desired coefficient estimate, or premise was added or dropped by the disclosed repair.

## Result and remaining validation

The exact immutable delta and inspected APIs pass this bounded review. Both public sources match their frozen hashes and complete Git objects; every inverse substitution recovers the original failed-run bytes. This report is an independent repair review, not a fresh acceptance report. The repaired twelve-root contribution must still complete the warning-as-error build, all scoped fresh roots, the unchanged exhaustive actual-origin audit, readable receipt consistency, and full actual contract review. The full continuation breaking sliced inverse remains Open.

No compiler, source, workflow, or compiled cache was changed by this reviewer. The only new artifact is this isolated review document and its local derived byte checks.
