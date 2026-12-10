{
  "schema": "jain-first.equation-source-library.hosted-verification-review.v1",
  "decision": "No local re-reception prerequisite was found. The observed pinned hosted verification can support the scoped source-library artifact review; keep the full equation action Open and distinguish pending export/diagnostic work.",
  "scope": "PR236 source library at becda8b43795144d699175f50d55b5b11a4e3ca2; not full paper-action closure or a claim that every compiled type was semantically reread.",
  "policy": {
    "agents_blob": "e3eea0585ed8d7980872d63438d6e1a58bc98fac",
    "build_cache_blob": "062e929ef638f7601ca8d41121fd274e5a747a66",
    "requirements": [
      "Existing fresh owned-root and audit checks",
      "Imported-artifact provenance and independent original-contract/evidence review",
      "Independent artifact acceptance distinct from a seed/cache hit",
      "Durable source, run/attempt, artifact and review provenance"
    ],
    "not_required_by_these_rules": [
      "A particular review machine or platform",
      "A second local download after authenticated complete hosted verification",
      "A new universal per-import acceptance ledger"
    ],
    "policy_not_changed": true
  },
  "exact_inputs": {
    "original_consumer_log": {
      "git_blob": "ca9ed5145552af518b1bee30a2d215573bafd802",
      "bytes": 20189,
      "sha256": "e3579be127d88a101941dd006483c5f158b4e9393021afd0bdab163f2dc536f8"
    },
    "helper": {
      "git_blob": "10d4ffde45ffb7173161cfac04ecf8aba22aed97",
      "bytes": 18348,
      "sha256": "414560ee6693091e0a02329e7ad11e88c8fc6d5c8e3352ab2b588405349a16dc"
    },
    "receiver": {
      "git_blob": "4558461c149b15609297e9144af930476c33e9e0",
      "bytes": 39833,
      "sha256": "7971f3741dd2a537f6f1d7f30a14baaba00fad812227c1acbf60bf000d9bbb95"
    },
    "workflow_blob": "ade1b83438eb16b0494481e5a6749bd66181343a",
    "consumer_integration": "c7ed62a7c122dfceccccc9eae3420ae949a73774",
    "producer_pins_blob": "03e2e477ba41afd57b6c0c198a4b8af265c1f043",
    "producer_run": 48493067397,
    "producer_attempt": 1,
    "producer_head": "becda8b43795144d699175f50d55b5b11a4e3ca2",
    "producer_integration": "15d33825f5bc5e0bd9eb54e00e987b8b989b98c7",
    "independent_critical_contract_review": "97a8e78c05e231fa6c735eaae3a1f16a8baf0ae3"
  },
  "independently_observed_control_flow": [
    "The original log records successful helper/receiver source-hash checks and both protocol selftests, then the normal prepare invocation; its sole traceback reaches helper prepare line173.",
    "Helper line138 calls receiver.receive(..., mode='final'). That call cannot return through the receiver's finally cleanup after a failed validation: the successful return is after complete report_checks, report writing and atomic no-replace publication.",
    "Receiver requires authenticated original provider metadata, successful original producer run, exact artifact ID/head/size/SHA, exact expected workflow/source/compiler/configuration producer identity, and the complete outer ZIP hash.",
    "It streams every inner tar member, checks the complete checkpoint member inventory and all member hashes/sizes, complete gzip size/digest/footer/padding, safe paths and exact inventory equality.",
    "Its final report_checks requires the exact57 source roots and singleton audit; matching source/compiler hashes; strict warning-as-error and j1 flags; each original log digest; all342 successful output-facet hashes; all57 successful stable receipts; exact inherited owned-root set; no owned outputs borrowed; stable inherited inputs; and original strict-roots-passed-review-required status with exit0.",
    "After receive returns, helper lines140–152 independently require all57 logs, all342 facets and complete root coverage, then rehash every selected exported file and reject any output-set difference.",
    "Only after these checks and complete tar/gzip packaging does line173 compare the filtered archive size to16MiB. The actual ValueError occurs at precisely that comparison.",
    "Therefore the failure is positive code-bound evidence of successful preceding complete receiver validation. It does not prove later payload splitting, emission, remote log transport or the final packaging-time rehash at line187."
  ],
  "acceptance_boundary": [
    "The receiver deliberately reports proof acceptance not performed. The independently reviewed fresh producer/audit/source/critical-contract evidence is separately required; the receiver is not used as a replacement for that review.",
    "The root review mechanically reconciles365 required public heads and1599 actual-origin axiom rows, and explicitly reads12 dependency-critical actual compiled types plus pinned definition bodies. This review preserves that exact scope rather than claiming semantic rereading of all365 types.",
    "This conclusion relies on the existing reviewed producer/compiler/source/import-qualification chain. It neither treats arbitrary borrowed binary hashes as proof provenance nor resolves any specifically identified stale-input mismatch by fiat.",
    "The detailed original-receipt export/local inspection and optional source-derived import-facet diagnostic joins remain pending. Their locality is not an extra requirement in the inspected repository rules, and this review does not relabel them completed.",
    "The scoped library can be landed after the existing independent source/artifact acceptance is recorded with these limitations. The original full equation producer action remains Open, original peer branches and blocked artifacts are untouched, and no blueprint status is changed.",
    "Continue the already-prepared32MiB transport retry to make the original selected bytes durable. This does not require re-running Lean or weaken any receiver or proof gate."
  ],
  "mutations": "None; this record is a read-only independent review."
}
