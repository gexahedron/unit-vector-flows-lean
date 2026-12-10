# Composition preglue: construction and validation

Action: `continuation-homotopies--composition-preglue`.
Claim: https://github.com/gexahedron/unit-vector-flows-lean/issues/243
Contribution: https://github.com/gexahedron/unit-vector-flows-lean/pull/246

## Mathematical scope

The four implementation modules construct the literal physical splice of the two original moving continuation solutions. They retain the same selected cylindrical datum, opposite comparison families and member parameters, complete common and outer chord paths, and prescribed windows. The construction covers both directions and every proper stage, including the empty stage. It introduces no phase or independently translated continuation component.

`exists_uniformSelectedPreglues` chooses one neck threshold before every member of the full native index-zero composition carrier. Its remaining geometric input is finiteness of the two complete index-zero fibres, exactly the original `continuation-maps--finite-counts` prerequisite. Full middle and outer chord finiteness is derived from the existing retained-data results. `selectedSplice_exact_middle` identifies the same homotopy coefficients with the retained autonomous datum on the fixed splice interval for every relative parameter; `selectedPreglue_relative_residual` records where that parameter enters. No zero-residual or solution claim is made.

## Validation status at this source checkpoint

The Generic and Tracks modules passed bounded fresh warning-as-error diagnostic Lean checks. The first complete standard controller run (48518398269) also compiled Generic and Tracks, then reported parser/notation errors in Selected before the fresh-check phase. This checkpoint corrects the projection quotation and notation application syntax in Selected and Main. A second standard run (48522256109) resolved those parser errors but exposed same-file declaration resolution failures in notation quotations; this checkpoint expands those shorthand applications into ordinary terms. That failed run also emitted a `selectedCoordinates` uses-sorry error-recovery warning. It is not accepted: a clean warning-as-error build and the complete recursive axiom audit must resolve it. Main and Audit have not yet passed; standard fresh checks and independent complete emitted-type/evidence review remain pending. The Audit source enumerates all declarations originating in the four implementation modules, including generated and private declarations, and requires complete public types and only the standard three logical axioms.

Independent original-contract source review has found no paper mismatch. Compiler evidence, full emitted types, cache provenance, and final independent evidence acceptance remain separate requirements. The active blueprint action remains Open at this checkpoint.

This checkpoint includes main commit `61607d9d81dc6be81a988d753e797a2e6d5eaa59`. Its intervening cofinal-collar simplification changed metadata only; the original action, its four prerequisite arrows, all project Lean sources, locked toolchain, and build controllers were unchanged from the construction baseline.
