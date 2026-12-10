# Identity-face evidence review

This lane uses the existing common `tools/lean/local_ci.py` / `ci.py` build wrapper. It does not define another build or cache-qualification system.

The read-only `verify_identity_evidence.py` adapter checks the action-specific audit transcript and the common wrapper's existing receipts. It reuses `ci.digest` and typed JSON/count/rendering helpers from `tools/lean/continuation_limit_uniqueness_audit_268b.py`; that older action's complete verifier cannot be applied directly because its ownership list, markers and audit-row schema differ.

## Invocation after the actual run finishes

```sh
python3 docs/validation/relative-identity-aa86/verify_identity_evidence.py \
  --repo /absolute/path/to/owned-validation-worktree \
  --run /absolute/path/to/the/completed/common-wrapper-run \
  --source-commit FULL_COMPILED_COMMIT \
  --output /absolute/path/to/independent-review.json
```

The worktree must remain at the exact compiled source commit for this local check. The adapter does not invoke Lean or Lake and does not modify sources, caches, Git state or blueprint status. A relocated published archive needs the existing archive-preservation/transport verification separately; this adapter expects the actual local receipt paths.

## Required source and receipt checks

The manifest must name this one action, fifteen implementation roots, and its one Audit root. The current reviewed inventory has 89 public heads: 72 theorems, 13 definitions, two structures and their two constructors. All 13 definitions must have expanded bodies. The adapter compares every implementation source with both its committed bytes and its published SHA256, independently reads the source-declared names, and compares the audit's required name/module/kind array. The wrapper and verification helpers must also match the compiled commit.

A successful common run must have `summary.status = strict-roots-passed-review-required`, exit code zero, a matching source-bound plan, and a passed/stable fresh receipt for all sixteen requested roots. Each receipt must retain the exact warning-as-error, single-thread compiler invocation, original compiler hash, source hash, log hash, import fingerprints, and all six fresh compiler output facets.

`strict-inherited.json` must report stable borrowed inputs. The wrapper deliberately deletes temporary borrowed hard links after fresh compilation. The adapter resolves such recorded imports through the preserved `borrowed` mapping and checks the original artifact bytes. It does not mistake those deleted links for lost owned outputs. Every owned output remains required in the private strict directory.

## Required audit checks

The actual Audit log must contain exactly:

- 89 distinct `RELATIVE_IDENTITY_PUBLIC` rows, with exact reviewed names, owners and declaration kinds;
- 13 distinct `RELATIVE_IDENTITY_CONTRACT` rows, each with a complete expanded body;
- fifteen `RELATIVE_IDENTITY_ORIGIN` rows;
- one completed `RELATIVE_IDENTITY_TOTAL` row;
- a unique `RELATIVE_IDENTITY_AXIOMS` row for every enumerated actual-origin declaration, including private and generated declarations.

All public and origin fingerprints must agree. Each required head must be exported, nonprivate, and present in the origin enumeration. Every type and contract body must be nonempty and untruncated. Module and total counts must recompute from the actual declaration rows. Recursive axioms must be a subset of `propext`, `Classical.choice`, and `Quot.sound`, with exactly that declared allowlist and matching observed-axiom summaries. Missing, duplicate, malformed or contradictory rows are rejected.

## Acceptance boundary

A successful adapter result is evidence/transcript verification, not mathematical action acceptance. The actual selected local producer is now adopted in source, including the same packet's native properties and identity derivative. The reduced active route has not yet received its complete fresh compiler and audit acceptance. Authentic source/ABI cache admission and independent mathematical/evidence review remain required. No additional global-atlas or sixth compatibility premise is introduced. The original blueprint node stays Open pending these gates; its five original prerequisites are unchanged. See `local-section-contract-review.md` for the current witness contract.

Historical diagnostic: the earlier adapter was syntax-checked and its source-inventory preflight was exercised against `ed535494c1e1629ab87cd0b7efa5f45ae31a6639`. Supplying a nonexistent run directory correctly rejected the input after the source checks. No simulated successful compiler evidence was created, and no Lean build was run by this reviewer.
