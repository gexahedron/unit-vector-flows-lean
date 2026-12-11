# Accepted native-phase contribution: public evidence

The eight implementation modules and their exhaustive audit passed all **nine
fresh compiler checks** at source commit
`a2ae09d7d84d13c684900b2116b5cf7790c09717`, tree
`2e0a9295724aae837b06dacae0ecefef66e61429`. Independent executable verification
and mathematical/actual-contract review passed. This accepts 46 public heads
(42 theorems and four definitions). The full
`continuation-maps--breaking-sliced-inverse` action remains **Open**.

## Published mathematical evidence

- [Complete fresh audit transcript](public/PhaseAuditScan.log): original
  108,652-byte mathematical transcript, SHA-256
  `f391e177e0af08587609059af75b409da33a29d55d6441f86be025840d9e39f9`.
  It includes all 46 public types, all four actual definition bodies, and all
  109 actual-origin axiom checks.
- [Derived public validation summary](public/validation-summary.json):
  public source/compiler identity, exact per-root status and timing, audit
  counts, and all 54 owned output suffixes/digests.
- [Public executable acceptance review](public/review-final-executable-evidence.md)
  and [public fresh contract review](public/review-fresh-a2-contracts.md):
  derived copies retaining mathematical conclusions and source/log identities.
- [Derived public integration summary](public/integration-summary.json):
  immutable source/main Git identities and closure comparison results.
- [Existing verifier source](../verify-final-evidence.py) and
  [same-witness retention handoff](../regularity-witness-retention-handoff.md).

The audit covers 109 declarations (33 private, 76 exported) across eight
implementation origins. Every recursive axiom set is contained in `propext`,
`Classical.choice`, and `Quot.sound`. “Private” refers to Lean declaration
visibility.

## Publication limits

The full original compiler records, detailed import inventories and binary
outputs were verified locally. Automatic approval review blocked publication
of the binary archive and a detailed inventory. Those payloads are absent from
this publication; the complete originals remain intact locally. See
[publication-status.md](publication-status.md) for both reasons and the frozen
archive hash.

The public JSON files are explicitly **derived summaries**, not original
producer receipts. Their scope excludes internal paths and detailed input
inventories. The public review copies omit only local producer locators and add
publication qualifications; they identify the exact original review hashes.
The full mathematical audit transcript is unmodified.

The integration check applies to main
`b8a70fa9593ce6608692b0c32701b776537c02a9`; the merge owner must recheck any
subsequent main advancement. The retained research draft and handoff concern
remaining same-witness geometry and are outside this compiler acceptance.
