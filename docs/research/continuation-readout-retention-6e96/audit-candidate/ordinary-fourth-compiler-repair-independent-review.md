# Independent review of the fourth ordinary-splice compiler repair

**Result: PASS for the exact source repair. No successful compilation, fresh replay or audit acceptance is claimed.**

## Immutable source and original diagnostics

Reviewed research commit [1e6d03285cb678fd290bba422ed5393515c6679f](https://github.com/gexahedron/unit-vector-flows-lean/commit/1e6d03285cb678fd290bba422ed5393515c6679f), tree `1b850977d61d511d96607daa71a9201d3ffe3409`, directly parented by `2a420b3236e02d3cab674b3a53b48970b82c8aea`. Its exact comparison contains only three research additions.

The reviewed candidate is `docs/research/continuation-readout-retention-6e96/ordinary-fourth-compiler-repair-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceRecovery.lean`, Git blob `03e1d0717ef499c99bdf88d4dce72b9022dffada`, SHA256 `59bd86945dda19cc8a5d3d9954079433af71f887cc721e04a74cab090cc067c7`, 20,834 UTF-8 bytes and 358 LF-terminated lines. The original production owner has SHA256 `cf4cc518e2f63f6b2aa4a32a83c8e86c6b13252223ad299bf49311bc94049cdf`.

I independently retrieved and read the complete original decoded log for [run 48595970110, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48595970110), job 149328583598: 156,648 UTF-8 bytes, SHA256 `58105f1a3d9d5879a7641af11621ee106bea2afc114f5680189eae162c722286`. It reports exactly the relevant unused `DecidableEq E` warning for the private smoothness helper and two positive-case type mismatches, at the point and at a point in its neighborhood. The earlier E-dagger, strip-membership and feature-zero errors do not recur. The run stopped incrementally; no fresh or audit acceptance follows from it.

## Exact changes and API reasoning

The complete immutable candidate was compared to the failed source. The disclosed transformation reproduces every candidate byte, and its reversal reproduces every original byte:

- Add `e, positiveOrdinaryAmbientDifference` to precisely the two existing positive-case `simpa only` lists used for `ContDiffAt ... e z` and `ContDiffAt ... e q`.
- Add `omit [DecidableEq E] in` immediately before the private `ambient_translatedDifference_contDiffAt` theorem.

The helper already supplies smoothness of the actual positive preglue ambient map minus the ordinary ambient map evaluated at q + (-R, 0). The local e names exactly the original positive ordinary ambient difference, written using q - (R, 0). Explicitly unfolding that local e and the named difference exposes the same expression before the existing subtraction and product-negation normalization. It is the same unfolding already present in the adjacent physical difference proofs. The patch neither unfolds the sphere inclusion nor changes an import, function, shift or geometric premise.

The first repaired invocation proves smoothness at the original z. The second proves it at each q in the same previously constructed neighborhood; therefore the physical recovery germ still comes from the same canonical Q and the same original shifted tube. Neither correction assumes a desired recovery or frame identity.

The scoped omission removes only the private helper's class reported unused by the compiler. Its mathematical conclusion and proof body remain identical. This gives that private helper a stronger class telescope; no linter or warning-as-error gate is disabled. The public theorem statements and their original assumptions are unchanged.

## Preserved scope and remaining gate

All remaining source bytes are unchanged: the original C and Q, radius, model and branes, endpoint data, weight, positive and negative shift conventions, recovered state, full derivative estimates, rate and constant order, public theorem headers, definitions, proof options and imports. The companion coefficient owner, contribution manifest, actual-origin audit and controller are outside this repair.

This review establishes a precise source correction tied to the observed diagnostics. It does not replace the unchanged seven-root compiler/fresh gate or the actual public-contract and exhaustive-origin audit. Later owners were not certified by the failed run. The full breaking sliced-inverse action remains Open.
