# Supplemental compact coefficient elaboration probes

These bounded local diagnostics informed source repair `f257746ce7d2dbc191b1248b9b48835763ff4b3a`. They do not compile the production module or establish acceptance of the parameter-Fredholm action.

The baseline copies the exact finite feature/jet shapes and the existing canonical local instances into a Mathlib-only example. It reproduces the missing normed-space instance for the fibre inclusion operator and the failure to identify the product derivative with that literal inclusion. The two successful inputs add the standard `ContinuousLinearMap.toNormedSpace` instance and differentiate the literal inclusion, then add the original constant. The second successful input also requests the module structure using the explicit norm-derived additive monoid and the real-field projection seen in the hosted diagnostic.

Both successful commands returned exit code zero with `warningAsError=true`; their complete logs contain only the requested instance printouts. The production files' heartbeat limits, hypotheses, maps, norms and public theorem statements are unchanged. The supplementary process cap of 2200 MiB does not alter the hosted gate.

**Unresolved at this checkpoint:** the original `P.zeroth` module-inference failure in the actual imported production context has not been reproduced or proved fixed by these reduced examples. Its definitive check remains the exact hosted 43-root incremental and fresh gate. The complete negative production evidence is independently retained at commit `245b6fe4f7a9ea7b7481c59afe0968c12328744c`. Its raw target repeatedly names the imported `CompactReadoutJet._proof_1` auxiliary; the reduced example defines its own finite type and does not certify that imported context.

## Reproduction and limits

The `.lean.txt` files retain the exact tested bytes and are documentation, not contribution roots. Copy each successful input to its recorded `.lean` filename in an isolated directory and run the corresponding argv in `execution.json`. Use the pinned Lean executable and compatible compiled Mathlib imports from revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The actual executable was `/workspace/library-files/jain-6e96-recovery/runtime/lean-4.36.0-linux/bin/lean`. Its complete SHA256 and version are recorded. `LEAN_PATH` referenced existing package `.lake/build/lib/lean` directories read-only; no package restore, source modification, or output write occurred in a peer cache. No `-o` argument was used. The existing compiled import files were not independently rehashed for this supplementary diagnostic, so these results confer no native fresh-build acceptance.

`execution.json` binds every retained input and log by exact byte count and SHA256 and distinguishes the failing baseline from the two actual clean runs.
