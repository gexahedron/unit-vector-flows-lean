# Conditional coverage of primary phase evidence by the integration check

Date: 2026-12-09 UTC  
Reviewer: final_contract_review, independent non-author  
Scope: read-only comparison of actual acceptance requirements, manifests, audit sources and recipes. **This report grants no runtime or mathematical acceptance.**

## Conclusion

A genuinely successful strict integration run can supply the primary phase contribution's complete mathematical compiler/audit evidence, provided its 33 phase implementation sources and qualified dependency context match the reviewed primary and its actual fresh receipts, outputs and complete audit transcript are independently accepted. The reviewed requirements do not impose a second execution of primary `Audit.lean` solely to duplicate those covered checks.

That does **not** make the separate primary manifest or primary workflow pass. Its requested audit files differ, and their fresh receipts cannot be manufactured or translated from an integration run. The primary recipe remains unchanged and any actual separately required status check still applies. No branch-protection/status configuration has been assessed or waived here.

The examined c62 integration run failed. All coverage conclusions below are conditional on future successful execution and review at the exact then-current sources.

## Exact source and inventory comparison

I compared primary `885cf03c6183a023dc98319464acd1c5c72115b5` with integration `c62f1e9cf68904045fee8e9d299220da50dcf70f`. All 36 files in the primary phase namespace, including the 33 implementation files, both original audits and CONTRACT.md, have matching Git blobs at these two refs.

| Audit | Blob | Implementation owners | Required public heads | Expanded definitions |
| --- | --- | ---: | ---: | ---: |
| Primary Audit | `d55f28b55dc63b84199402ab719f28422d5b1d13` | 33 | 258 | 55 |
| NativeCoreAudit | `3521ed1c97e43b40a9fd45e72d15ade3ed9ea69f` | 12 | 49 | 7 |
| EquationIntegrationAudit | `38e006f9ea72a210ad29a00774e31a11a457f6d1` | 34 | 265 | 57 |

The complete primary owner list is an exact ordered restriction of the integration owner list. Restricting integration required rows by those owners gives the exact ordered primary 258 rows, including each name, actual module and declaration kind. Restricting its expanded-definition list gives the exact ordered 55 primary definitions. The NativeCore 49 rows and seven definitions are likewise exact ordered restrictions, with no missing row.

The complete checking tail, starting at `for contractName in contractDefinitions do`, is byte-identical across all three audits. Their command setup is the same; the public-head size guard changes only to the appropriate inventory size. The integration therefore retains the primary full-public-type/export/kind/origin checks, expanded definition rendering, and exhaustive actual-origin recursive Std3 checking, including private and generated declarations. Its seven extra public heads and two extra definitions belong to the unchanged EquationPredecessor adapter, blob `22858b72b688be4eac7aa305832b1b0740c0ab16`.

These source facts establish coverage of the proposed checks. They do not establish that the emitted types and bodies satisfy the original paper contract; actual transcript and source review remain necessary.

## What each executable recipe requests

The [primary manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/885cf03c6183a023dc98319464acd1c5c72115b5/ci/lean/contributions/continuation-physical-phase-20261209-0b33.json), blob `4ee29f3caf0fd1a74cafef05e968093a3c0f9d1b`, requests 33 implementation roots plus `Audit` and `NativeCoreAudit`: 35 fresh roots.

The [integration manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/c62f1e9cf68904045fee8e9d299220da50dcf70f/blueprint/evidence/continuation-physical-phase-20261209-0b33/integration-main-0909d32d-generic/contribution.json), blob `30022393c48d78513113ae08afbc717bb44a8075`, requests the same 33 implementation roots, EquationPredecessor and EquationIntegrationAudit: also 35 fresh roots. It does not request the two original audit modules.

The actual integration evidence helper, blob `933328559d65a81a6dbadcfe1ccdbb555d1f8d41`, explicitly preserves/protects the two original audit files through `ORIGINAL_AUDITS`, while binding the selected fresh plan to the 34 owners and integration audit. Its scope and packaging checks require the actual event commit and exact selected plan. Its manifest still records `full_action_acceptance: false`. The primary helper, blob `80cbddb1837e6760645a3dc88dd1b6e4510d75e9`, separately checks completion of its own plan. Neither helper relabels another plan's receipts.

Thus a successful integration packet can support: “all 33 phase implementation roots were freshly checked, and all 258/55 phase audit obligations were checked as the exact subset of the 265/57 integration audit.” It cannot support: “the separate primary workflow passed” or “primary Audit and NativeCoreAudit were freshly executed in that run.”

## Actual acceptance requirements

[AGENTS.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/885cf03c6183a023dc98319464acd1c5c72115b5/AGENTS.md), blob `e33ee367a5dbb13ec8ec204b929b24eaa7781808`, preserves fresh owned-root checks, exhaustive axiom audits and independent original-contract/evidence review. It does not mandate a particular audit filename.

[ci/lean/README.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/c62f1e9cf68904045fee8e9d299220da50dcf70f/ci/lean/README.md), blob `0ca2bfe35212d4e304a6d1e9c82843fc6f1e9afc`, distinguishes manifest build scope from mathematical certification. [docs/build-cache.md](https://github.com/gexahedron/unit-vector-flows-lean/blob/c62f1e9cf68904045fee8e9d299220da50dcf70f/docs/build-cache.md), blob `3c982045ad7d0e3011a62c7f452068072c9fd6e1`, requires fresh execution of every root actually requested by a plan and independent audit-transcript, original-contract and artifact acceptance. It preserves existing branch recipes and does not translate receipt schemas.

I inspected the actual unchanged common ci.py/gate and both recipes. Fresh mode requires declared audit roots and checks all selected roots. This creates a real requirement to run both original audits if claiming completion of the primary manifest. It does not impose all registered manifests on every independently declared integration scope.

The original blueprint action `continuation-maps--breaking-phase-slice` in milestones blob `d09e52b40ba3713879d012c8d8a6a6c693e77dd5` specifies the physical phase, whole-region pullback, nonzero functional, closed codimension-one kernel, dual-norm continuity through the same gauges and preservation of the retained family and original weight. It prescribes no audit filename. Current CONTRACT.md requires executable validation and complete compiler, public-type, original-contract and artifact reviews. Historical progress statements about pending primary/integration runs do not add a separate mathematical obligation after exact stronger coverage has actually been established.

## Remaining boundary

Before using a successful integration result for the primary mathematical evidence, re-establish the exact 33-source match for that result, qualified toolchain/configuration/dependency provenance, complete fresh producer links and output hashes, and the complete 265-head/57-body/34-origin transcript with recursive axioms. Then independently review the actual phase subset and adapter against the original contract and same selected witnesses. A green status, matching source text, compatible cache or this static coverage report alone is insufficient.

No implementation, audit, manifest, workflow, gate or active ref was changed for this assessment. No compiler was executed and no runtime/cache was mutated.
