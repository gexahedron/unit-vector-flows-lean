# Independent Equation Audit original-log recovery helper review

Decision: PASS for the bounded byte-recovery design at the inspected source. Actual fresh-producer framing remains untested; this is not mathematical acceptance or producer-provenance verification.

Helper Git blob: 5a70b95b669bdf709310566d0b069a786d0c8630.
Independently recomputed: 9180 UTF-8 bytes; SHA-256 f75a2a5f8d5bf14b00f19905e8cc6c53788f476a457b742035b5828b09e84fd9.
Author review inspected: ab9d53533d14c57894fc4ee07a3f9cdc5731fd77; 8559 bytes; SHA-256 688f78f0952bb28fb5745062eb263b107dd29f063599295f49cb420a88dd0059.

I independently fetched and hashed pinned tools/lean/ci.py, Git blob e54aab6a61d786c96d0ea94301f92240e4296ae5, 29604 bytes, SHA-256 8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be. Its run_logged prints the command header before invocation, then writes and forwards the same text lines. Its strict loop records invocations sequentially and leaves blocked records without command fields. The helper correctly uses record.command (the actual gate invocation), not compiler_command, and chooses the next later invoked record as its closing boundary.

The helper joins the original strict-results bytes to exactly one checkpoint inventory member, selects exactly one Equation Audit record, requires passed/stable/exit-zero, and requires agreement between that record's log hash and the corresponding original checkpoint log inventory entry. Duplicate metadata keys, invalid numeric constants, invalid command arrays, ambiguous printed headers and absent later boundaries are rejected.

The binary scan removes at most one precisely specified timestamp prefix per physical line and otherwise preserves every byte. It does not decode, normalize, select markers from, reformat, or parse Lean audit output. Every candidate body is compared with the original agreed SHA-256; exactly one matching complete block is required. Duplicate matches, missing boundaries, altered bodies and unsupported framing cannot become approximate accepted transcripts. The scan also records the complete job-file digest/size and line-level boundary evidence.

These properties support recovery of the original module-log bytes, including integer fingerprint spelling, rather than a reconstructed semantic summary. Python JSON integers in metadata remain exact. The original numeric fingerprints inside recovered Lean output are not parsed at all.

The output file is opened exclusively only after the entire scan and unique-match checks succeed. There is no network operation, artifact download, compiler invocation, restore, receiver edit, workflow edit, or branch mutation in the helper. Explicit metadata/job/line/module byte limits are local transport bounds. The final-command case and other unobserved framing are deliberately unsupported.

Two provenance limits are material: the helper records, but does not compare against an externally supplied expected digest for, the whole input job log; and its pinned ci.py identity is a recorded source contract, not a fresh observation of the producer's controller. The caller must bind all input files and that controller to the accepted run/artifact/source and retain the existing receiver checks. The emitted proof_acceptance field remains not-assessed. Exact log recovery alone does not establish that all fresh roots passed or that either audit is semantically sufficient.

I reviewed the author's recorded synthetic results without rerunning tests or treating those fixtures as actual fresh evidence. No original Equation Audit log has yet been recovered by this review. The current native 110-root validation and its acceptance gates remain separate.
