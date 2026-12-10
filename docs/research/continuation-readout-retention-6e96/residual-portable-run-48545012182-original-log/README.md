# Original failed residual portable run: 48545012182 / attempt 1

This preserves the original full terminal job log and the exact terminal run, jobs and artifacts API texts. It is failed-run diagnostic history, not compiler acceptance.

The original job was 149146726004, orchestrator eecf37fa07d6aae7489bfe2a2cd9237cc741f62c, exact proof source 2321bd20c5d10aebd82d392cdb5025e122598e4d, reviewed portable workflow SHA256 61ef3c3f1779e46863cce19ee97d2e60d89035b011d17bda3a116610e780c8d6. All portable producer authentication, restore and consumer admission steps passed. Step 14 failed on the actual unused-section-variable warning in exists_uniform_preglueOutputReader_fibre_deriv_bound at source line 70. Its implementation and incremental audit elaborated, but no fresh scoped replay was reached.

The terminal API records show readable collection/upload, incremental-progress preservation, portable packing and checkpoint upload succeeded. Those outputs preserve progress; they do not convert the failed gate into acceptance. The later proof-only repair and next run have separate identities.

## Exact raw bytes

The full original log is **182,628 bytes**, SHA256 **d6f4b79877bebf39f5898bf2f8d4e7de9319679dd902abf6073850595b052ef2**. It is stored as 6 literal UTF-8 text parts, each at most 32,768 bytes. The parts concatenate without adding or deleting any separator or newline. They are not summaries and have not had timestamps or runner paths normalized.

The three files under `raw/` are the exact original terminal API response texts, including their original whitespace and final-newline state. `manifest.json` records individual byte counts and SHA256 hashes, all part hashes, the ordered reconstruction, and the observed run/source/artifact identities.

Run `python reconstruct.py` to verify every raw API record and the exact concatenated original log. To write the reconstructed log to a new path, run `python reconstruct.py --output reconstructed-job-149146726004.log`. The output mode refuses to overwrite an existing file. This utility does not run Lean, restore caches or qualify proof evidence.

## Artifact boundary

The original small readable artifact 16404809517 is 22,342 bytes, SHA256 ce0c0cc02f19e64f6403be16a0ebce9b5a59ad772ad01f391844ca1f3cfcb9d5. Its eleven exact members are preserved separately with the next proof checkpoint 9542f87ad69dbb6f0f20b6dd91942af416216b9c.

The terminal artifacts API also records the portable checkpoint 16407325187: 3,252,866,619 bytes, outer ZIP SHA256 202570e38417487bb6f748905e37ca884c7a28ccfd5d5d53c6cc72ee8e21728f. The actual job log records the inner archive size 3,252,866,261 bytes, SHA256 311bbb30b9f47b543d5b281f139fdef43477b7aac5fba6994f5733a5b343bec7 and inventory count 91,612. This preservation task did not download that large archive or inspect its contents.

This README and the manifest are derived descriptions. The literal log parts and raw API files are the originals.
