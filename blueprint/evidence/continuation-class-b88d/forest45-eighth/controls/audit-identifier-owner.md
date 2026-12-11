# Forest auditor — reserve alpha-rename candidate

**Source-only candidate. Reserve patch only; the executing forest branch and run are unchanged.**

The demonstrated geometry parser error is recorded in packet `fc14de319b8c5f346a7a7bd4105b65272a24de5c`: an ordinary local binding named `matches` is rejected as a reserved token. The exact two-auditor read-only scan is `1a4fc19c48c60144a913b82f34e33c2a54eebadd`. No separate forest emitted error is claimed.

## Exact isolated change

Old Git blob: `084b21b43e2e46aa9eec42567d56bfadff6f9bb2`.
Candidate Git blob: `349ef66b1c942441745506b3730151e09aaf21f1`.
Candidate SHA256: `19d5f7fe7f456c40748a0a3a575235676d917d1d967e7037fdbbbb28f440b370`.
Candidate size: **66,961 UTF-8 bytes / 682 split lines**.

Rename only the 8 exact code tokens `matches` to the previously absent ordinary identifier `resolvedNames`. The complete-file forward and inverse transformations are exact. The affected source lines are 556, 563, 565, 585, 594, 596, 598, with two tokens on line 594.

The named-private material lookup and mutable anonymous-instance candidate collection retain their original predicates, cardinality tests, array update order and selected declarations. The distinct `matchesClass` identifier is preserved exactly.

## Preserved audit boundary

Scope remains **45 owners / 138 public declarations / 34 material bodies / 20 generated structure members / 46 fresh roots**. All inventory arrays, imports, options, string literals and output statements are byte-identical. The complete actual-origin, recursive-axiom and summary tail is also byte-identical. All generated-state constructor/projection checks and five instance selectors are preserved.

Machine evidence: `c2a2e57996c6bd19c1414ab99230bf9324fa3dfb`. It records exact source hashes, all affected token lines, scope-array hashes, forward/inverse equality and preservation checks.

There is no implementation-source, selector, contract, output-schema, linter, heartbeat, manifest, validator or acceptance-gate change. No branch/ref/workflow/status mutation or test rerun was performed. This candidate is held in reserve and must not be represented as the source currently executing; the actual run outcome remains authoritative. Independent review and any later actual compilation remain separate.
