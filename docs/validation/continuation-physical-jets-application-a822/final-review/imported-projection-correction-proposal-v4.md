# Imported dependency projection views: proposed reviewer correction

**Status: proposed correction awaiting independent review. The corrected artifact review has not run.** The original frozen reviewer and its rejection are preserved. No project source, common checker, kernel option, or application audit is modified.

## Why the original reviewer rejected the packet

The frozen helper assumed every one of twelve printed imported dependency fields had `ConstantInfo` kind `definition`. That assumption is false for ordinary Lean 4.36 proof projections. The actual fourth packet reports eleven imported proof fields as `axiomInfo` and the data projection `ContinuationStrip.map` as `defnInfo`.

The project source declares these fields within two existing structures. `RecoveredMap` is a proposition and all four fields are proofs. Seven of the eight `ContinuationStrip` fields are proofs; `map` contains the continuous map itself. The emitted types preserve exactly those domains and conclusions.

Installed primary Lean source explains the distinction:

- `Lean/Meta/Structure.lean`, lines 89–117, generates a `thmDecl` for a safe proposition-valued structure projection and a `defnDecl` for a data projection.
- `Lean/AddDecl.lean`, lines 123–138, represents non-exposed module theorem signatures as exported `axiomInfo`, while retaining the original theorem information internally. It separately handles genuine `axiomDecl` declarations.
- `Lean/Util/CollectAxioms.lean` first consults the imported persistent precomputed-axiom data before falling back to raw constant information. The persistent data is computed from underlying declarations at module serialization. This prevents a normal hidden theorem signature from being mistaken for a newly introduced foundational axiom.

Full primary-file hashes and relevant excerpts are bound in the JSON proposal. These rules identify the eleven rows as ordinary imported theorem views. **They are not eleven newly accepted axioms.**

## Exact twelve-field expectation

| Imported field | Generated declaration kind from source | Observed normal imported kind | Immutable defining source and line |
| --- | --- | --- | --- |
| `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.smooth` | theorem | `axiom` | `JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean:43` |
| `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.boundary` | theorem | `axiom` | `JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean:44` |
| `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.ends` | theorem | `axiom` | `JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean:45` |
| `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.limits` | theorem | `axiom` | `JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean:46` |
| `JainFirst.Floer.ContinuationStrip.map` | definition | `definition` | `JainFirst/Floer/ContinuationCore.lean:77` |
| `JainFirst.Floer.ContinuationStrip.atOutput` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:78` |
| `JainFirst.Floer.ContinuationStrip.atInput` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:79` |
| `JainFirst.Floer.ContinuationStrip.atLower` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:80` |
| `JainFirst.Floer.ContinuationStrip.atUpper` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:81` |
| `JainFirst.Floer.ContinuationStrip.smooth` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:82` |
| `JainFirst.Floer.ContinuationStrip.equation` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:83` |
| `JainFirst.Floer.ContinuationStrip.finiteEnergy` | theorem | `axiom` | `JainFirst/Floer/ContinuationCore.lean:87` |

Defining source hashes at proof `e5c73b8dd1ce617983554552d2610fa97e990345` are:

- `ContinuationSmoothRecovery/Interfaces.lean`: `0a39045d0061d40e3a1eb712d28db8bdcc6c62a30fe8a78a2213375ae41aa908`.
- `Floer/ContinuationCore.lean`: `c2294d791b65eaff5c7777537f5ffac9c66f037791c9866258ea1909648012a6`.

The exact emitted rows, including complete types, are preserved in `imported-projection-emitted-fields-v4.json`, SHA-256 `f8a88dee32848f2adb2cbd0d9d075032655dc533e5a5c8ba866c789715f78b36`. The audit log is bound to the original ZIP digest `f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02`.

## Narrow correction and unchanged gates

The proposed separate helper replaces the mistaken uniform `definition` predicate with the explicit twelve-entry kind map above. It retains exact field names, owning modules, nontruncated types, and complete coverage. It adds checks that the field inventory exactly matches that map and that the two original structure source hashes are unchanged. No general allowance for axioms is added.

Only `source_expectations`, `audit_output`, and a revision label in `main` differ. Every other function/class is AST-identical. In `audit_output`, the only existing predicate changed is the imported dependency-field kind check. The exhaustive application-origin gate still rejects every owned declaration of kind `axiom`, and the recursive-axiom gate still requires the subset `propext`, `Classical.choice`, `Quot.sound` for every actual owned declaration. Receipt, source, import, output, fingerprint, coverage, count, and actual-rendering requirements remain intact.

The actual emitted owned-origin inventory contains 217 declarations: 79 theorems and 138 definitions, with no owned axiom declarations. Its reported recursive union is exactly the three standard axioms. These observations support the proposed interpretation but do not replace completing the corrected review and the independent original-contract review.

## Frozen commitments

| File | SHA-256 |
| --- | --- |
| Original `review_hosted_evidence_a822_v4.py` | `79ec6fd7e6a0bb636a12f2afb723b211b87581aea512a6d10d021697bbfa8613` |
| Preserved `hosted-fourth-evidence-review-v4-initial.json` | `bae5128086169729d5c8c0b35b47f56faf552424d6c00c10d0e5d23a430e8d71` |
| Proposed `review_hosted_evidence_a822_v4_projection_view.py` | `956bbcc5466972cf7f6f750b6aebc06dddc8b28a63196bdac6cdb89e8324f9f2` |
| Exact `hosted-review-helper-v4-projection-view.diff` | `2a6e2f161817cf51e8149e421bca7d4a0144f19ffa12b4c62013b6bdd28176f5` |
| `imported-projection-correction-proposal-v4.json` | `5901dc7358c89f3c949581c807265054759dc395108a8a0f580be6726dc2ae36` |

This proposal does not claim compiler-evidence acceptance, mathematical acceptance, or publication authorization.
