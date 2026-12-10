# Independent review of the inactive expanded Audit

Reviewer: `/root/independent_referee`, 10 December 2026.

**Source-level review passes as an inactive, uncompiled candidate. This document grants no compiler or proof acceptance and does not activate another implementation origin.**

Reviewed candidate: `AuditRetainedCoefficientsCandidate.lean`, SHA-256 `b4f9ebd875c4a6b78156c5f9e51b80c61e2da36d2752ae41445da3682814538a`. I independently recomputed that identity for both the research copy and its temporary copy, then inspected the complete diff against active Audit SHA-256 `98410f21cfc45d395e4e03bd3e77f3f1539b25a08db25fa6b90610ef97952f75`.

The candidate preserves the existing twenty public heads and their declaration kinds. The actual-origin enumeration, direct public/import-all requirements, private/generated declaration coverage, owner/public-kind checks and recursive axiom loop are unchanged. It adds the proposed `RetainedCoefficients` origin with four public heads, correctly classifying the packet as an inductive declaration, `sectionMap` as a definition and both results as theorems. Guards require exactly seven origins and twenty-four required heads. The axiom whitelist remains only `propext`, `Classical.choice`, `Quot.sound`.

The two additional compiled payloads are mandatory:

- `RetainedMovingCoefficientPacket.mk`: its checked constructor type exposes the complete field contract omitted by the packet head's own type. The candidate requires public visibility, a nonprivate name, membership in the exact actual origin, the expected constructor kind and a closed kernel expression. It emits the full raw type and universe parameter names.
- `RetainedMovingCoefficientPacket.sectionMap`: the candidate requires an already checked public head in that same origin and matches its `ConstantInfo` as `defnInfo`. It rejects open expressions and emits the complete raw elaborated definition value, including universe parameters. This makes the literal connection to the retained reference/background/domain/coefficient tuple available for independent review.

Both payload loops reject duplicate names. The constructor is checked separately from required heads; the definition body must correspond to a required head. The candidate enforces exactly one supplemental type and one definition body both before processing and after emission, and reports both counts in its final summary. They use the existing raw-expression representation with indentation removal, not an abbreviated pretty-printed declaration. Their declarations also remain inside the unchanged exhaustive recursive-axiom scan.

No gate is weakened to accommodate the new source. The active Audit, manifest and frozen research source remain unchanged. If activated after core acceptance, the exact resulting source, expanded manifest, every fresh implementation and Audit, all twenty-four required raw types, this constructor type and this definition body still need fresh compiler/output qualification and independent original-contract review. In particular, source inspection here does not establish that the candidate elaborates or that its future emitted payloads are complete.
