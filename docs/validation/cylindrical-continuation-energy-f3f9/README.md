# Uniform cylindrical continuation energy

Claim [#228](https://github.com/gexahedron/unit-vector-flows-lean/issues/228), Astra session f3f9.

The original action is preserved verbatim in `original-action.json`. The target is a single nonnegative constant in the bound E ≤ 2πℓ + C for all actual solutions in the original prescribed bounded parameter family, independently of the nonnegative round-trip neck, the complete ordered endpoints and the solution.

The proof uses the actual full physical strip area, the same endpoint caps and collared class, original graph degree, the uniform physical collar estimate, and the original analytic correction. A reference is selected once per nonempty complete endpoint fibre across all parameters and necks; empty fibres are vacuous. Finitely many endpoint pairs permit one final constant. No finiteness of the solution carrier, area bound, or energy bound is assumed.

The complete first candidate was published at commit `07d3ba1ec220978535e96ead74558b5f1132b2bd`: seven implementation modules, seventeen required public theorem heads, and the exhaustive origin, axiom, type and definition audit. [Scoped run 48480073270](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48480073270) found two elaboration errors before fresh checking: the endpoint support projection needed its full namespace, and the physical-area proof used a simplification tactic on a goal where it made no progress. The original failed packet was authenticated and correctly rejected by the evidence verifier.

Both errors have narrow source repairs. `repair-source-review.json` records the independent review and all eight resulting source hashes: theorem contracts, original witnesses and imports are unchanged. The scoped workflow and verifier now use merged-main baseline `bb6957099011e07b7776e223e38c2c3403485c2c`, preserving exactly the eight owned roots after integration. Common controllers remain unchanged. A new hosted check is required for the repaired candidate.

Independent source review is recorded in `source-review.md`, with exact source hashes in `source-review-hashes.json`. The actual Hamiltonian and end-label dictionary is explained in `paper-alignment.md`; the paper now states that dictionary. The rebuilt PDF retains all 88 active manuscript reading locations, as checked in `manuscript-reference-review.json`.

`verify_evidence.py` is the fail-closed checker for the untouched scoped artifact. Its separate source review and twenty-five malformed-evidence checks are recorded in `verifier-source-review.md` and `verifier-targeted-checks.json`. These checks do not replace actual compiler evidence or independent review of the elaborated theorem types.

The action remains Open until all eight fresh compiler checks, the exhaustive actual-origin audit, artifact authentication, and independent original-contract/evidence review succeed. No compiler acceptance is inferred from source review or queued validation.
