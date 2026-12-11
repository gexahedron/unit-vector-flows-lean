# Additive cache receipt review

Source review on 2026-12-09 by `/root/ownership_audit` of the receipt patch
authored by `/root/cache_audit`. This accepts the diagnostic addition at the
source level; final mathematical and compiler-evidence acceptance remain
separate.

## Reviewed bytes

| File | SHA-256 |
| --- | --- |
| `.github/workflows/disc-preglue-closeness-check-4b50.yml` | `674ff77831bfe16ff1acc93c9884106e4b904081d775b21577e80d5fd319634e` |
| `tools/lean/disc_preglue_closeness_evidence_4b50.py` | `6118d17008cf69cfee20a99ffe5ba3026bd2ec61fc6a2c734553a94b63d9b8dd` |
| `tools/lean/verify_disc_preglue_closeness_4b50.py` | `80fd1a55c4fd738f74600079c2593c56cd1a6a7ed65112ab1d86e5aab0aeadd4` |

The workflow adds one step after a successful cache-restore action. It records
the action's raw primary key, matched key and hit strings, ABI key, restore
outcome and producer identity. An empty matched key remains empty. The receipt
does not assert that a cache was saved. Values enter Python through environment
variables and are serialized as JSON.

The packager adds this optional receipt beside the existing optional donor
receipt under `provenance/`. It retains the existing authenticated artifact
inventory, hashes and size bounds. The verifier changes only the two reviewed
workflow/packager hash pins; its schema and acceptance gates are unchanged.

Independent text comparison confirmed that removing the added workflow step
recovers the previous complete workflow exactly, and reversing the two-name
provenance loop recovers the previous complete packager exactly. Python source
parsing passed. No common checker, gate, cache behavior or Lean source changed
as part of this receipt addition.

## Evidence boundary

A missing whole-job log or unavailable literal cache key does not replace or
weaken the required authenticated scoped compiler evidence. Final acceptance
still requires the complete successful Lake and fresh strict records for all
36 implementation roots and the audit, stable inherited inputs, exact owned
artifact/import bindings, the full origin/type/definition/axiom audit, and
independent review of the original mathematical contract and producer
provenance.

Borrowed binaries omitted from the scoped packet are validated at the producer
by the unchanged common checker and Lake; they are not rehashed locally by the
scoped verifier. Unknown historical cache keys remain unknown. This receipt is
diagnostic provenance, not a proof or a reconstructed complete cache-key chain.
