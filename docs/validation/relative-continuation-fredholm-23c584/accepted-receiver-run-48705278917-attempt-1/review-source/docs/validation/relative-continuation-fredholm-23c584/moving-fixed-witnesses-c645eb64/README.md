# Fixed-witness native-section conversion

Source candidate: [c645eb64a04387f99ca2f639b79847e13d3b78d9](https://github.com/gexahedron/unit-vector-flows-lean/commit/c645eb64a04387f99ca2f639b79847e13d3b78d9), a one-file child of proof `9f7639f55d98c13d410104d2132a4d393e0f3f4e`.

The completed e9 producer reported a deterministic `whnf` timeout at the declaration `retainedMovingNativeSection_of_fredholmConstruction` with its unchanged 17,000,000-heartbeat limit. The original proof inserted concrete spatial section and linearization terms directly into the nine-clause native existential. This source refactor performs that conversion in a private helper with abstract, fixed `C`, `Ψ`, `L` and `Bparam`, then invokes the helper on the same original coefficient construction.

The helper adds no witness selection. Its conclusion contains exactly the four input witnesses, and its premise is the full existing native contract. The public theorem retains its single existential elimination and names its original literal section and operator using explicit types. Direct comparison shows that the complete nine-conjunct body of `RetainedMovingNativeSectionFor` is byte-identical to the corresponding original native API body at blob `8cacd7bfdd2845d6564cc0552735e85ae3fd0f54`. The later positive-neck coefficient-packet adapter is byte-identical.

The complete source delta reverses to the original blob `d1219b0d9b019959763b84729719395807fa056a`; the new blob is `5e89a8386951895d48ba26cda76caa00bc91353c`. All public headers, assumptions, imports, options and budgets are unchanged. The existing exhaustive MovingAudit imports all of this module and therefore covers the new private declaration.

This packet records an author source review. Independent review is recorded separately. The local environment was offline: no local Lean process or new hosted producer was run for this candidate. Compiler acceptance and the intended elaboration improvement remain pending. The original failure attribution comes from the authenticated completed-job decoded log; it is not represented here as a rehash of the original incremental-log artifact bytes.
