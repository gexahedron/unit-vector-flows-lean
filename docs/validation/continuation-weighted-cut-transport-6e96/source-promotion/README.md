# Prospective two-root GaugeTransport audit

This isolated package prepares the unchanged GaugeTransport source for a hosted contribution containing its one implementation owner and one full-origin audit. It does not activate a workflow or promote a production source.

## Exact source and intended scope

- Implementation: `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransport`, exactly the 9,508-byte source from `52d5347e90228b3eb47eaddcec78e61c4d61dbdc`, SHA256 `5dcd1368c9c342c6c821bd5047d325f41c2f9552a0fbbc3e39f3ad6c2e4a8cdd`.
- Audit: `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransportAudit`, SHA256 `66f861ce98d3216b51587cc5abbe7abe2a6edaa17e7075706ae544531d0b9622`.
- Parser: `verify_gauge_transport_audit_records.py`, SHA256 `7ba580fdab5b56abd19b20430db463068d6c53a8875035bee9c1510cf6267049`.
- Manifest: `ci/lean/contributions/continuation-weighted-cut-transport-20261210-6e96.json`, SHA256 `d7129bc8728ba8f5be8e38310dfd5371015c18f96eb61dd436d0af45371807b9`, with singular `action`, one implementation root and one audit root.
- Historical implementation base: `5cdc32f0f225d0a49e8c075f48a25482bbd55143`. All three direct primary source inputs are already present there and match the reviewed 52d inputs byte-for-byte; their full identities are in `PROVENANCE.json`.

The required public names are `component_cuts_gauge_transport`, `native_component_cut_gauge_norms`, and `native_component_cuts_smoothWeightGauge_transport`, in `JainFirst.Unconditional.ContinuationBreakingSlicedInverse`. The source writes no private helper, definition, structure or local instance command. This lexical inventory does not predict compiler-generated declarations. The full-origin checker examines every compiler declaration belonging to the implementation module.

## Preserved mechanism

The template is the independently reviewed original-component audit and parser at `875a3bbcc95bdcffddf80827fa4b7b04c6acc480`: audit SHA256 `1ca9feddc0c5b5ec7b53e8d3c83aaf9b909ac4f35f96fa2c7bb19462c3da5746`, parser SHA256 `30ff08e5f58c7db3c2a877a1d12661450b20f6aaec5fdd6d99635e4aa775ea3a`. The template files are copied in `inputs/` with the original Git blob identities. This is a reviewed mechanism reference, not a new claim of hosted acceptance for that template package.

From `let kindOf` to end-of-file the audit differs only by the five documented tag/diagnostic substitutions. Reversing those substitutions restores every original mechanism byte. It preserves the direct-import allowlist, exact actual module origin, required public-export status, declaration kind, full type rendering, recursive axiom allowlist, unsafe/partial rejection, type and stored-body closedness, availability of theorem/definition/opaque bodies, recursor-rule closedness, all-owner traversal and dynamic count checks. Empty private/body/structure inventories use the existing code paths; no safety branch is removed.

The complete parser reverses to the original bytes after five documented substitutions: package label, audit-source hash, tag prefix and the two inventory cardinalities. Its `def verify(log_text, inv):` through `main()` suffix is byte-identical. It remains a record-consistency checker, separate from compiler receipts and the mathematical review of rendered contracts.

## Reproducible static check

`PROVENANCE.json` is the unchanged early checkpoint record. `CHECK-PROVENANCE.json` supplies the local paths, exact original template copies and ordered inverse substitutions used by the read-only `check_candidate.py` script. Run the script from this directory when a native Python host is available:

```sh
python3 check_candidate.py
```

The script checks canonical UTF-8, byte counts, SHA256 and Git blob identities; reconstructs the original audit core and complete parser; compares the unchanged verifier suffix; parses both Python scripts; checks the exact manifest and source-written inventory; and requires rejection of an empty original log, changed audit source and unknown record marker. It starts no Lean/Lake process and performs no cache or network action.

Only the V8/JavaScript hash, complete-byte reversal, JSON and source-inventory checks in `STATIC-CHECKS.json` have actually run. The native host was offline. No Python AST run, Python negative-probe run or compiler execution is claimed by the presence of this script.

## Mathematical and acceptance limits

The unchanged full independent source/math/API review is copied under `reviews/weighted-cut-gauge-transport-independent-review.md`. It verifies both exact completed partitions, the different forward and reverse gauge identities, all four actual gauge norm bounds, and the same original coefficient/weight/plane specialization. The local forward defect gains the inverse target-gauge factor; the reverse defect gains the source-gauge factor. Final assembled inverse budgets also involve the transported cut and patch norms and are not discharged by these two factors alone.

Before acceptance, the exact two-root contribution still needs an independent checker review, successful fresh hosted compiler receipts, the complete original full-origin audit and independent review of its actual rendered three theorem types and generated origins. Direct primary-file identity is checked; no complete transitive source-closure acceptance is asserted here.

The full `continuation-maps--breaking-sliced-inverse` action remains **Open**. No original component, coefficient, weight, phase, plane or inverse is reselected by this package, and no production/controller action is performed.
