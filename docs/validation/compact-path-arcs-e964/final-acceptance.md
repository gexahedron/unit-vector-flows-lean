# Compact-path arcs: final original-contract acceptance

Action: `generic-topology--compact-path-arcs`.

Accepted contribution head: `da17d1ab922da4ea7aeef3fd003013a43df8fc7b`.
The implementation bytes are exactly those of `e726fc385c0c24426f346e257aae10098350458e`.

## Decision

The original action is accepted in full. In a Hausdorff space locally homeomorphic to open real subsets, any continuous map from a nondegenerate closed real interval with distinct endpoint values contains an injective continuous arc joining those values. The arc image is contained in the original image, in the original topology. The conclusion adds no premise, selected witness, assumed arc theorem, Floer theorem, or one-manifold classification result. Coincident endpoints are handled by the separate reflexive case.

Root independently reviewed all three implementation modules, the full original blueprint contract, every exported statement and both contract definitions. This review is separate from the implementation and audit authors. The final adapter accepts the existing local-real open-embedding hypothesis literally. The proof uses compactness and Hausdorffness for a last-intersection concatenation, the intermediate value theorem in real charts, and finite chart subdivision. The implementation and exhaustive audit contain no `sorry`, `admit`, new axiom, or target-shaped assumed existence.

## Executable evidence

The unchanged repository command `tools/lean/local_ci.py ... build --fresh --jobs 1 --memory-mib 2048` completed with exit code 0 in private standard run `1796901497855466864`. The exact manifest covers the three implementation roots and their exhaustive audit. Its source is the accepted head; its manifest-only plan has null `base` and `comparison_base`. This is a local standard fresh gate, not a hosted CI result.

Root inspected the actual invocation, plan, summary, all four strict compiler records, the inherited-input receipt, the complete independent verifier source, and the final verification receipt. All four fresh commands use warnings as errors, and all input-stability flags are true. `strict-inherited.json` records no borrowed nonowned project output. All 24 fresh output files and all 160 distinct directly recorded import paths were rehashed by the independent evidence reviewer. The full imported package closure was independently qualified against the authenticated donor: 1,462 recipe mappings and 10,234 output artifacts, totaling 1,290,774,740 bytes. The 60 native hash sidecars and 10 recipe traces are individually bound to those artifacts and current native admission; none is an unaccounted proof-bearing import.

The fresh exhaustive audit has SHA256 `1698a8df7b0e6353b2d209294f453fdb36cc48a41ed2a58659390d39b7185f96`, identical to the complete earlier diagnostic audit already reviewed by root. It covers all 21 declarations originating from the three implementation modules, 16 required public heads, and both expanded definition bodies. Only `propext`, `Classical.choice`, and `Quot.sound` occur recursively. The successful compiler receipt remains honestly labeled `strict-roots-passed-review-required`; this document supplies the separate mathematical acceptance decision rather than altering the compiler's boundary.

Independent executable reviewer: `build_cache`. Independent verifier and complete packet reviewer: `claim_audit`, who checked every retained file and archive member. Their conclusion and root's review agree.

Exact evidence bindings:

- Local verifier SHA256: `982cb63c68045ec2bed5ad8bbfefd065e975b376a763f0c2f2d86e7d9aa06d99`.
- Verification receipt SHA256: `fe38f3d56003b69d461e2c0b230228393a4e0ce604b94ad9f73ead2cfccd16d9`.
- Complete packet SHA256: `7fe830e6838363a90a201367594afbfc1e02a48a1cae7608e5ecfcda6fca9650` (10,722,522 bytes).
- Packet manifest SHA256: `3c00f87a6f007daa8a940b51995474ad39e1b12537c364cf2a74100bcfe1883d`.

## Paper correspondence and remaining work

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, blob `989aa144cb30cfc23a40119ad34f10212b403f1c`; it is unchanged at main `f37fedbbbe9adba7ea94f8600dd733dfc5bef659`. The compact arc result supports the blueprint's cofinal route toward the paper's collar conclusion. The paper does not spell out this entire auxiliary topology route, so the review does not attribute that route to an explicit manuscript argument. No paper repair is required for this step.

The proper-ray construction, its cofinal tail compatibility, and the remaining native collar and Floer analytic actions stay separate. This acceptance closes precisely the compact-path-arcs action; it does not assert that the full Jain conjecture formalization is complete.

## Integration boundary

The proof PR may be merged at the accepted exact head once these review and execution records are durably published. A separate metadata update must preserve the original statement, assumptions, dependencies, all peer records, source fingerprints, frozen layout and header policy, then rebuild the actual blueprint. The allowed target delta is Open to Formalized with its source and evidence citations. The intended contribution is one fewer Open action, with no new actions.
