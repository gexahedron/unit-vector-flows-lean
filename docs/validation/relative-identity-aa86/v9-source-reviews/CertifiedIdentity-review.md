# Independent review of the actual V9 CertifiedIdentity repair

This source review is bound to published cbc481b33a981efcb8211eae61c99ce6c23ccf57 and the authenticated V9 source 9e6 diagnostic. It approves the precise candidate for compilation; it is not compiler acceptance or an action-status decision.

## Exact candidate comparison

CertifiedIdentity candidate SHA256 is 49b9a5623d9c0865fef3633aa49da453e561d64d03f01fc22287ddf36984a132; Git blob 851ee49d985cc870d78b1bbc4142ff48180c89d6. I independently verified the original 889778 source, the four-order-only 132b0051 intermediate, and the final 10319-byte candidate. Apart from the four previously reviewed omission/doc-comment transpositions, the final file is exactly the intermediate with the single manifest-listed final simpa replaced by hId.trans of congrArg₂.

The raw log SHA256 59f3aa7d6b99c62b8b27828727efcc057d0fb198a779a40229e96154282d3754 records four unexpected-omit parser errors and the 159:2 equality mismatch. Both displayed sides of that mismatch print identically. The review does not assert the precise hidden simplifier difference without further compiler evidence.

## Weighted-readout equality

[NativeRadius.shrink_frame](https://github.com/gexahedron/unit-vector-flows-lean/blob/cbc481b33a981efcb8211eae61c99ce6c23ccf57/JainFirst/Unconditional/ContinuationBreakingIndex/NativeRadius.lean#L99-L106) explicitly supplies equality of the restricted and original frames as elements of E ≃L[ℝ] E. The existing hMap is equality of the complete compactified maps. The unchanged hResidual is its image under the actual continuation residual, explicitly valued in E.

The replacement applies congrArg₂ to the function

    (e : E ≃L[ℝ] E) (v : E) ↦ Real.exp (δ * |z.1|) • e v

using exactly shrink_frame and hResidual. It therefore constructs equality of the entire weighted physical readout, and hId.trans composes it with the actual section readout. The same C, map, frame, state, weight δ, parameter, section and original certified linearization are retained. No new transport, Fredholm, target-surjectivity or chart-compatibility premise is introduced.

The full explicit theorem statements, all hypotheses, definitions, imports, resource limits and required public names/kinds/owners remain unchanged. This is a direct constructive equality proof in the existing model fibre; actual elaboration still needs validation.

## Command-order correction

Pinned compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 Command.lean (Git blob 0bd0103e583ad5af4f761a6f0e194b847986855b) places doc comments in declModifiers, whose following declaration alternatives exclude omit. The omit command followed by in instead scopes over a complete subsequent command. Thus the existing omission blocks belong before the complete doc-comment/theorem command.

The two CertifiedMovingIdentity moves are separately exact: candidate SHA d4ef2df955e15d5b9368fd9ddf394301711cbfb2a06cdc1d3439f4e011f3cd4e / blob 9c8d101dc76b9f024919b39b5d51d309d7fc900a. Reversing those two adjacent-block moves reproduces every original byte, including include hContinuous hReadout and both proofs. This module was blocked in V9, so its correction is the independently verified parser-pattern application rather than a direct V9 error report.

No active source, helper, inventory, ref or status is changed by this review. Required scope remains 15 origins, 81 public heads, 11 expanded definitions and 16 strict roots. Fresh strict compilation and exhaustive actual Audit remain necessary.
