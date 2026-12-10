# B376 explicit checkpoint recovery

The mathematical source remains commit `863f809080d7226119f55e3000227c1b39029333`; PR #182 remains draft and `capped-weights--continuation-moving-track-labels` remains Open. The original four ordered prerequisites and action contract are unchanged.

A separately reviewed temporary producer is published at controller `7bb4aecb9016d477abb8d6e92aa46e7f5560d845`, tree `e420cd02640a0d0697c95077cfa12ab66b86dfb4`, on `codex/jain-b376-explicit-cache-check`. Its complete comparison to proof `863f8090` contains exactly one added workflow and no source or control change.

- Workflow: `.github/workflows/lean-b376-explicit-cache-check.yml`
- Workflow Git blob: `6e9015657356f29f5839704738ec54e1f3bd89a5`
- Workflow SHA256: `b6265dc93fcecf06c008f1f80343eb14a385b027d84dda21adcd053baf39c696`
- Actual producer: [run 48449671876](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48449671876), attempt 1, job `148822337384`.
- Latest observed state for this checkpoint: queued; no successful bootstrap, compiler or artifact result has yet been observed.

The unchanged repository bootstrap helper authenticates official baseline run `48169698680`, artifact `16223281123`, through the unchanged standard restore. Its consumer is a separate checkout of the actual controller SHA. Only the validated cache directory is relocated to the empty proof cache; historical runs and raw helper provenance stay outside the current proof state. The exact proof checkout, compiler/source pins, four-root plan, four fresh checks, exhaustive Audit, and standard three-member artifact remain unchanged.

The existing producer [48429366222](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48429366222) remains a separate route and was still in its build step at the last check. Elapsed time does not establish its cache-hit status. No producer was cancelled.

The new producer requires its own reviewed receiver, downloader and report-reader identifiers. Their new variants are being prepared separately, with no artifact identifier invented and no receiver workflow launched. Original source variants remain available.

Independent producer source review: `explicit-cache-producer-source-review.json`. This establishes source clearance only. Successful current-source compilation, complete original-contract/type/body/axiom review and final integration remain required before status promotion.

The finite compatibility review through main `30dfdad5fc88cc08436c3f1e4a98f24134aad287` is saved in `finite-main-compatibility-11cef-to-30df-with-base-correction.json`. That forward delta adds one unrelated 93-line module and changes no existing file. The older base SHA advertised by PR #182 is an ancestor, not a fresh main tip. The authoritative main ref must be refreshed before integration.
