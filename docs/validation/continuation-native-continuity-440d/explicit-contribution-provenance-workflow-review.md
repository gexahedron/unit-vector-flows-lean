# Independent source review: explicit contribution and producer identity

Status: source-only PASS. The proposed workflow has not been activated or executed. The current producer's failure and fresh-check scope remain separate evidence; this review grants no mathematical acceptance.

## Exact reviewed source

- Baseline workflow Git blob: `0b055382a61be8126778a9fcceb464c5e171977b`.
- Candidate Git blob: `182a95fab2ff2c5e3887a8557bc6140abc154b42`.
- Candidate size: 9,672 ASCII/UTF-8 bytes.
- Candidate SHA-256: `867ded2b9f615be3a3c188c263d1caf81ad34946ecd155aec310fd512922f760`.

The candidate was independently fetched and hashed. Its complete comparison with the baseline has exactly one existing-line replacement and eight inserted lines. Every other byte is unchanged.

## Contribution selection and full scope

The replacement makes the owned `ci/lean/contributions/continuation-native-continuity-440d.json` the default `INPUT_CONTRIBUTION`, while retaining an explicitly supplied workflow input. The unchanged Plan step consequently selects the contribution and emits `fresh=true`, instead of depending on exactly one newly added manifest.

I inspected the unchanged common planner at Git blob `e54aab6a61d786c96d0ea94301f92240e4296ae5`. It first appends contribution roots and audits, then independently appends every changed project Lean module, deduplicates the complete union, and preserves its existing whole-project escalation conditions. Supplying the owned manifest therefore does not drop other changed roots or hard-code a count.

The reason for the fix is concrete: the actual integration has multiple added contribution manifests relative to the older event baseline. A fresh comparison of `3743428f6731f92240cbec759b8eb67904d9543e` with integration `33b9368eb6b3f1cc8ac778eb505d2833f55a8ed9` reports ahead 31, behind 0, and merge base exactly `3743428f...`. If the event supplies that baseline, the original exactly-one-manifest auto-selection condition is not sufficient to request fresh checking. Actual runtime plan and receipts must still be read; this source review does not substitute for them.

## Producer identity marker

The eight inserted lines print one JSON record named `JAIN440D_PRODUCER_IDENTITY` at the start of planning. Its allowlist contains repository, run ID, attempt, checkout SHA/ref, workflow SHA/ref, raw BASE_SHA, contribution input and module input. It does not enumerate the environment or print an authentication token. JSON encoding preserves a single framed log record even if an input contains escaped characters.

The marker records the raw base before merge-base calculation; the actual plan remains the authority for the comparison base and selected root set. Its values must later be checked against independently retrieved provider and Git identities.

No common `ci.py` or `lean_gate.py`, compiler/resource flag, fresh-check implementation, source file, cache verifier, permissions, packaging, or upload format changes in this candidate. A future frozen validation-base strategy is outside this reviewed diff and must retain its own exact source/integration binding.
