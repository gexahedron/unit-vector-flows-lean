# Continuation equation continuity: partial build evidence

Action: `continuation-maps--breaking-equation-continuity`. Branch: `codex/continuation-equation-continuity-20261209-830f`. PR: #134. The action remains **Open** and the PR remains a draft.

## EquationOffset — fresh compilation and exhaustive audit passed

The exact source SHA-256 is `33355b790953b278b88cca973ab1d7cc7fdc700dc7a1fe977683c0d8f0589bc1`, identical to checkpoint `e0c909864834666524f96ac188cf159d39a6e75c`. The complete packet includes strict fresh-check receipts, compiler logs, all six compiled companion files, source/configuration bindings, hash-qualified dependency summary, and an independent exhaustive actual-origin audit. The audit checks all 55 declarations, including four private/generated declarations, and emits the complete closed types of all eight required public heads. The only recursive axioms observed are `propext`, `Classical.choice`, `Quot.sound`. The audit imported the exact freshly compiled artifact bytes.

## EquationCoefficientOffset — fresh compilation passed

The exact source SHA-256 is `29e72cf53f3a994b9b356efffdee7a8f1d2098d2fccaff0bee47d73a877a2e35`. This packet includes fresh-check receipts and all compiled companions for this root and three newly compiled prerequisites (`BoundedSmoothComposition`, `BoundedOpenComposition`, `FiberFeatureFields`). Its separate exhaustive actual-origin audit remains pending.

## Limits and reproduction

Both checks used Lean 4.36.0, warnings as errors, one compiler process and a 2048 MiB Lean cap. A private isolated namespace reused only independently hash-qualified dependencies. The unchanged repository strict-check implementation verified source, input, output and log hashes and rejected unstable inputs. Donor artifacts were read only. The packets include the recipes, receipts and their own complete hash inventories; `SHA256SUMS` binds the archive bytes.

Signal-9 resource failures of heavier local attempts are recorded in the packets and are not successes. These two source-bound checks do not certify other new roots, all nine paper breaking constructors, or the full action. The separate checkpoint2 contract review records its exact source hashes and still-open geometric obligations. Source-only drafts must not be interpreted as accepted proofs.
