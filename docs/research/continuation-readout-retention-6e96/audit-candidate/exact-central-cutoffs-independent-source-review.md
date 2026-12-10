# Independent source review: exact-central auxiliary cutoffs

**Result: PASS for the scalar mathematics and inspected source/API uses. This is an UNCOMPILED research candidate; no kernel, fresh-audit or integrated inverse acceptance is claimed.**

## Immutable scope

The reviewed source is `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs` at research commit `b80a6578a4986a109c76c0869688c60faa1c0a99`, stored under `docs/research/continuation-readout-retention-6e96/exact-central-cutoffs-candidate/`.

Its 576 physical LF lines occupy 25,863 UTF-8 bytes. SHA256: `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c`; Git blob: `06aa9b4bcf4cf28b3f91906e327432faa4f9a37e`. I read the entire implementation, independently fetched its immutable public bytes, and matched the author's exact inventory: six public definitions, 38 public theorems and six private proof helpers. These are source-written declaration counts, not observed generated-declaration or compiled-audit counts.

The direct public and import-all dependency is `JainFirst.Native.StripAnalysis.StripThreePieceCutoffs` at accepted reference `823065e09d10b0251c770b0f399ce9424fd15f50`, SHA256 `1765a9ef0414f964bb825d4259dcf20291e6c374a549150f09822735d1c704f8`. Its underlying `JainFirst.StripGluingSplice` has SHA256 `486bbba8a73b32ad132a726c701873d9e25fa6e0ac468551bfbe331e06c9100a`. The public import supplies the existing cutoff and calculus APIs; the explicit import-all exposes the directly used private scalar helpers.

## Definitions and support arithmetic

Writing D for the existing production `cutoffDerivativeBound`, the negative definitions are exactly

- χ(s) = neckCutoff(R/16, s + 3R/8);
- g₀(s) = neckCutoff(R/64, s + 19R/64);
- g₁(s) = 1 − neckCutoff(R/64, s + 29R/64).

The positive definitions reflect the same functions by s ↦ −s. The central target weight is the literal complement 1 − χ. No component, chart, state, radius, weight, phase or recovery witness occurs among these definitions' inputs.

For R > 0, the statements and proofs give these closed-support containments, not merely pointwise nonzero-support claims:

| Multiplier | Negative closed support lies in | Closed derivative support lies in |
| --- | --- | --- |
| χ | s ≤ −5R/16 | [−7R/16, −5R/16] |
| 1 − χ | s ≥ −7R/16 | [−7R/16, −5R/16] |
| g₀ | s ≤ −9R/32 | [−5R/16, −9R/32] |
| g₁ | s ≥ −15R/32 | [−15R/32, −7R/16] |

Reflection gives the positive intervals with the correct reversed endpoint order. Each derivative interval lies inside the growing ordinary comparison window [−3R/4, −R/4], or its positive reflection. The source states the exact narrower intervals; this larger-window containment follows by real arithmetic.

At R ≥ 64, the whole ordinary target and guard closures lie in s < −R/4. The whole central target and guard closures lie in s > −R/2 + 1. The limiting central guard endpoint has margin R/32 − 1 ≥ 1. Thus the source correctly covers the closed support required by the cutoff-map interface. The positive central region is s < R/2 − 1.

## Exact partition, smoothness and first derivatives

The plateau arguments prove g₀χ = χ and g₁(1 − χ) = 1 − χ everywhere, followed by the exact guarded sum 1. The stronger later statements show that each guard equals one on the full closed support of its target weight. Every multiplier lies in [0,1], and all are smooth, including the unconditional smoothness statements at R = 0 under the existing definition of real division.

The derivative bounds are 16D/R for the two target weights and 64D/R for each guard when R > 0. Complement and reflection use the genuine derivative sign changes before absolute values. The proof of derivative-support containment uses local constancy strictly outside each closed transition interval; it does not assume differentiability to infer a derivative at a transition endpoint.

The strip lifts are the literal functions (s,t) ↦ f(s). The source separately proves closed-support containment under the first projection, smoothness by composition, and the full source-derivative norm bound through the continuous linear first projection. It introduces no coordinate or frame derivative estimate as a premise.

## Original phase support and physical domain

The whole original unit-width physical splice is on the scalar plateau χ = g₀ = 1 and g₁ = 0 once R ≥ 64. This fact does not assert physical map equality on that splice.

For the same original phase cutoff κ, the support theorems use the actual negative translation z + (R,0) and positive translation z + (−R,0). The original bound |w.1| ≤ S on tsupport κ and R ≥ max(64,2S) suffice for those scalar plateau values. Neither theorem chooses a replacement phase.

The separate physical threshold is correctly stronger. Under R ≥ max(64,2S+4), the negative phase window satisfies s ≤ −R/2 − 2 < −R/2 − 1; the positive one satisfies R/2 + 1 < R/2 + 2 ≤ s. At R = 2S, a phase-window endpoint may instead reach the physical splice centre, so the source correctly avoids deducing ordinary-collar equality from the weaker scalar threshold.

## Inspected calculus APIs

A separate bounded independent check of all six private helpers and `norm_fderiv_longitudinal_le` agrees with this source review. It verifies the direct import-all/namespace exposure, affine-cutoff derivative arguments, complement/reflection signs, local eventual-equality derivative orientation, the first-projection norm bound and the scalar/full derivative norm identity against pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its unchanged report is preserved alongside this review as `exact-central-cutoffs-api-review.json`, SHA256 `ad1bb8fc2c6baa3e36e3a5cb3eb38d76a0c05e68c3f5cbdfac8a90ac2b69e4f7`. No concrete missing name, wrong argument, hidden geometric premise or mathematical mismatch was found. This source/API conclusion still requires actual Lean elaboration and a future full actual-origin audit.

## Integration scope

These lemmas supply scalar support, product, smoothness and derivative data for the generic completed cutoff-map construction. They do not themselves assemble a trace-preserving fibre map or instantiate the existing fixed three-patch comparison record with this two-patch arrangement.

The layout permits the intended central patch to stay in the exact central physical region. Attaching it still requires the original same-C,x physical/frame identities and the original central derivative/index data. The ordinary side still requires the same original-Q recovery certificate, both trace conditions, growing-overlap comparison and actual coefficient/frame estimates. Scalar plateau values alone do not prove the phase-frame identity.

The real cutoff bounds introduce no weight change and make no weighted translation-isometry claim. The directional/smooth weight-zero realization, the variable-frame commutator and its reciprocal-neck budget, the same original phase attachment, and the final inverse smallness argument remain separate integration work. The full continuation breaking/sliced-inverse action remains Open.

No source mutation, compiler invocation, cache operation, production manifest activation or workflow change was performed for this review.
