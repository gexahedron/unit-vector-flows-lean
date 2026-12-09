# Independent hosted controls and receiver source review

Reviewer: /root/claims_review. Date: 2026-12-09.
Action: continuation-maps--breaking-physical-equation (issue #144, PR #146).

## Verdict

Accepted for source design and publication to obtain execution evidence. This does not accept a compiler run, original artifact, compiled mathematical contract, or the target node's closure. The previously published independent original-contract report remains the mathematical reference. No Lean source was edited for this review.

## Reviewed exact controls

- Producer workflow, commit 3da3623a294bfb1cf803ea1b26e23b958de56484, blob 4df5480c3acf310a46cc6bc4eec60b2742f8cf8f.
- Producer helper, same commit, blob 4694fdb6d1d3dcc4f6a3dec5af2fbbbb0acd5448.
- Corrected receiver, commit 569c97d2ac05150d0a125be61372c86c1c5e3848, blob 1d95b58dbe95e6c956564f3c085988e13d8e968c.
- Receiving workflow, commit f94619f9b56f4fd87f1637098aead2a10bafa781, blob c6b0c1e622f1889b15ac441dff472225c75a1ffa.

Paths are .github/workflows/continuation-physical-equation-check-4b60.yml, tools/lean/continuation_physical_equation_check_4b60.py, tools/lean/verify_continuation_physical_equation_4b60.py and .github/workflows/continuation-physical-equation-receive-4b60.yml.

## Producer review

The predecessor's archive, compiler, source/import/configuration, six-companion output, log, receipt and stable-input checks remain intact. All five owned roots are excluded from historical reuse and dependency-progress compilation. Final compilation uses unchanged ci.strict_check with a fresh strict namespace, warnings as errors and stable inputs.

The action, branch, manifest, four implementation roots and Audit root are exact. Diagnostic modes were removed. The foreign branch-guarded bootstrap was omitted rather than overridden; the lane uses stock Lake external hydration. The existing ceiling of 200 cold dependencies remains.

## Corrected receiver review

The receiver loads the existing nearby receiver at Git blob 333573a074a3929a0d473b0c01311efc5b330d8c and the existing full-DAG decoder at blob 5c7d4ce4b7e66f2b1afe402047ad7a5d03bb539c. Both files are checked against their original Git blob bytes before import.

The first candidate lacked an OLD_ROOT alias in its legacy-receipt branch. Root identified this; the reviewed correction adds OLD_ROOT = base.OLD_ROOT and an all-function lexical undefined-global self-test. No mathematical, archive, provider, receipt or DAG condition was weakened.

I checked the reused functions' dynamic globals. The new lane supplies its exact STATE, ROOTS, ACTION, SPEC, AUDIT and associated path constants. Compiler identity, historical artifact/provider pins, configuration identity and six companion suffixes remain those of the unchanged common receiver. The pinned DAG self-test reads the explicitly configured DAG_SCHEMA correctly.

The receiver checks independently fetched provider/run metadata against the expected repository, producer workflow, push branch, full source commit, run, attempt, successful conclusion and original ZIP digest/size. It hashes every original archived member and all 30 fresh owned companions. It checks exact source bytes against Git, exact original plan and common gate bytes, complete source/import closure, preserved original raw dependency receipts/logs and actual strict imported-artifact bindings.

Original receipts and logs are never rewritten. The inherited original_to_host function performs only an injective, fixed checkout-prefix mapping for comparing bindings with the current compiler-input namespace; it does not replace or translate a receipt.

The scope is exactly five fresh roots, 30 owned companions, four declaration origins, all 16 required complete public type DAGs, both complete literal predicate bodies, and every actual-origin declaration including private/generated declarations. Each decoded DAG preserves all expression/name/level constructors, binders and universes. The raw Lean audit certifies strict expression roundtrip. Public fingerprints are crosslinked to exported actual-origin declarations; recursive axioms are restricted to propext, Classical.choice and Quot.sound.

The output is correctly limited to original-byte/evidence and audit-consistency verification. It explicitly says borrowed dependency bodies are not rehashed by the receiver and still requires independent original-contract review. It does not claim a second Lean compilation.

## Receiving workflow review

The receiving workflow triggers only on the owned branch and receiver/workflow/binding paths. Permissions are contents: read and actions: read; checkout does not persist credentials.

Its optional producer binding has exactly six fields: artifact ID, run ID, attempt, full source commit, artifact byte count and artifact SHA256. Numeric identifiers/bytes must be positive integers, source/hash formats are fixed, and the original transfer is bounded below 384 MiB. Provider/run JSON and ZIP are downloaded directly and left unchanged. The reviewed receiver performs the full check.

If the binding file is absent, only the receiver self-test executes. A green run in that state is not original-artifact acceptance. Always-upload preserves partial or failing evidence as well, so future acceptance requires an actual successful verification step and its complete verification.json.

## Original-contract preservation

At main 0ea8642b7b2bdcd33f2ec9ebf7f48945019c7567, all three original node objects (coherent corrections, smooth recovery, and physical equation) remain identical to the earlier parsed snapshot, including status open, statement, assumptions and needs.

PR #142 was still open and merged: false, with head b1e8256157e20a63b79d0bff1c806dcec3a2c157 at this check. Artifact success is not a substitute for integration status.

After actual source-bound evidence and full compiled-contract review succeed, the minimal publication is the owned target node alone becoming conditional with precise evidence/files. Preserve its original statement, assumptions and both needs; preserve every unrelated node, manuscript and frozen layout. Reconcile against current main before publication.

## Execution evidence boundary

The build-cache reviewer reports the corrected receiver's local py_compile and self-test pass after workspace reconnection: all function globals checked, 26 audit/provider negative cases, six positive DAG cases and 54 DAG rejections. These are diagnostic tests. No successful full original artifact or full compiled mathematical contract has yet been independently accepted here.

