# HALF18: bounded reader proof repair

This source-only candidate responds to the genuine failed HALF17 run `48734433186/1`, job `149811282467`, at proof `02635286710703b868a299cedbdf3ccde80f768f`. The only changed implementation is `NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean`. It is uncompiled and makes no successful-repair or fresh-acceptance claim.

The exact original is 22,403 bytes / SHA256 `825215e2c15a84b6b907d0fe4aec0b8373055adfd838e07250ad9d7521e125d3`. The candidate is 22,647 bytes / SHA256 `d1f2ec3c0cfaeb775f5d7f8bb6bc6858f5be2b1ce78642c6b2af6be77ab452c9`.

## Actual diagnostic repairs

The height-field equality now uses the production rewrite followed by congruence under the same typed inclusion differential, rather than broad simplification of the differential and vector-field abbreviations. The original Hamiltonian identity and the same tube point are retained. The original printed terms look identical; this packet does not infer an unobserved deeper instance or transparency cause.

The remaining changes make the zero source translations explicit, pin the existing maximum to `max (0 : ℝ) BD`, qualify the proof-local centre domain as `Floer.closedStrip`, supply the actual zero argument to `differentiableAt_const`, and expose the existing germ's literal pointwise equality before rewriting. They also remove the reported unused simplification argument and the final tactic executed after the goal was already closed.

## Contract scope

All seven written declaration headers are unchanged. The existing `include W in`, original W/A/F/full-brane telescope, and its caller are unchanged. No chart, recovered Q, preglue frame, weight, radius, phase, physical map or full jet is replaced. The stated equations, constants, quantifiers and quantitative estimates are retained.

A separate **prospective private-telescope generalization** removes only the unused decidable-equality instance from the private height-tube helper with `omit [DecidableEq E] in`. This was not an actual HALF17 warning. The checked production vector-field theorem and built residual analogue already omit that instance; the other referenced primary contracts require only the displayed finite/product/manifold data. No public declaration or warning gate is weakened. No equality of an earlier failed emitted type is asserted.

## Exact verification and evidence boundary

`DERIVATION.json` records ten single-occurrence substitutions and their inverse positions. Whole-source forward reconstruction, exact positional inverse, seven written headers, unchanged imports/options/`include W`, and patch replay all pass in V8. The unchanged actual-origin audit must still emit and verify every full contract and generated declaration after genuine compilation. The other eleven fresh roots, audit, parser, manifest, controls and donor are unchanged.

`SELECTED-DIAGNOSTICS.md` and `ORIGINAL-FAILURE-BINDING.json` reuse the exact already authorized bounded originals from checkpoint `b4f22e4d4763b8cff7755a3a77fe228f03de1b8b`. The full job, complete incremental record, original index, archives and raw audit payload remain internal.

Native execution and Lean compilation were unavailable and were not attempted. Production promotion and an inactive controller follow only after independent source review; root separately controls activation. The owned breaking sliced-inverse action remains Open.
