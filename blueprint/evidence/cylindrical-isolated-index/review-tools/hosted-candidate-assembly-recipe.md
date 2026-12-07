# Hosted candidate assembly recipe

This outside-repository recipe prepares evidence for independent review. It does not grant acceptance, change blueprint metadata, start a compiler, or import compiled artifacts from the local lane.

## Reviewed identities

- Actual hosted proof checkout: `11248a73024068183c228d8436dbe1ff88c0328b`.
- Reviewed helper/provider head: `92c6f57ff72e9e412c42a6cfaafd4f860cc817ab`.
- Corrected Aligned source: `12c76c07591a86d3fb37dccf22461c78ee1e429d8cd60b24c91abd4954fb89ed`; the final two retained heads still derive energy-index for the same original selection. Four local expected-type annotations preserve the universal chord-pair predicates while fixing elaboration.
- `GITHUB_SHA` and `GITHUB_WORKFLOW_SHA` are separately recorded event/workflow identities. They are read from the actual candidate, preparation and receipt records; they are not replaced with the helper head.
- Owned receipt format: `cylindrical-native-zero-hosted/v1`.

The recipe is restricted to these immutable source/helper pins and the eleven reviewed helper-file hashes in its source. A future changed helper or proof pin requires a newly reviewed recipe.

The preceding helper00f/proofefd assembler and usage note remain byte-for-byte preserved in `review-snapshots/assemble_hosted_review_candidate-8118e3c2.py.txt` and `review-snapshots/hosted-candidate-assembly-recipe-be986a9b.md`. The original helper345/proof336 snapshots also remain preserved at their existing paths. Each source review remains attached to its own epoch. This annotation-correction recipe changes only the two immutable pins and three reviewed helper-file hashes; the exact inherited-profile count remains 643. Source/receipt/replay/artifact/audit predicates are unchanged; actual closure and audit counts remain observed values.

## Required actual inputs

Supply the provider artifact metadata response, its downloaded ZIP, provider jobs metadata, and the actual job log for one run and attempt. The artifact ID, run ID and attempt are explicit arguments. The provider ZIP digest and byte size authenticate the entire archive; every member is additionally checked against its raw manifest. Duplicate, unsafe and unmanifested file members are rejected.

The provider's validation, evidence-preservation and upload steps must have succeeded. The ZIP must contain a real completed candidate, thirteen strict current-run receipts, all six actual packaged artifacts for each owned root, and the successful actual audit log. A progress ZIP or `candidate_complete` flag alone is insufficient. Use only a completed source11248 run on helper92c6. Earlier source336 runs and the sourceefd run `47655102145` cannot certify the corrected source; the latter is only this helper's exact inherited-cache restore checkpoint. No completion or checkpoint availability is assumed by this recipe.

The coordinator must already have the immutable helper, proof and replay-baseline Git objects locally available. The recipe performs read-only Git operations and verifies every project source in the authenticated hosted closure against the actual proof commit and current files. It does not fetch, change checkouts or rewrite source files.

## Invocation after completion

Replace `FINAL_RUN_ID` and the provider artifact ID below with the actual values from a completed source11248/helper92c6 run's metadata. Use a new outside output directory. The placeholders do not claim a run has completed.

```bash
python /workspace/scratch/8cfeab54e326/build/assemble_hosted_review_candidate.py \
  --zip /workspace/scratch/8cfeab54e326/build/hosted-evidence-FINAL_RUN_ID.zip \
  --provider-metadata /workspace/scratch/8cfeab54e326/build/hosted-evidence-FINAL_RUN_ID-provider-metadata.json \
  --jobs-metadata /workspace/scratch/8cfeab54e326/build/hosted-run-FINAL_RUN_ID-jobs.json \
  --job-log /workspace/scratch/8cfeab54e326/build/hosted-job-FINAL_RUN_ID.log \
  --run-id FINAL_RUN_ID --run-attempt 1 \
  --artifact-id PROVIDER_ARTIFACT_ID \
  --output-dir /workspace/scratch/8cfeab54e326/build/hosted-candidate-FINAL_RUN_ID
```

The dedicated hosted-assembly lock does not wait on the active local Lean pipeline. All input files are checked for changes during assembly. A failure prevents writing `candidate.json`; any partial output directory must be treated as incomplete and a later attempt must use a new directory.

## Output and provenance

The bundle retains the authenticated original ZIP, exact owned receipt/log and principal provenance bytes, the original provider responses/job log, and the immutable reviewed helper files. Inherited project receipts and logs remain in the original ZIP; their direct input/command/artifact graph is checked within the hosted evidence. External caches remain an explicitly inherited foundation.

The candidate retains the actual recursive source certificates and final replay validation, and independently compares those certificates with the authenticated recursive source graph. It does not manufacture local `before`/`after` fields or per-target local full-artifact inventories. Its separate axiom inventory contains only actual hosted audit rows and totals, including the actual private-name count and recursive-axiom union.

`candidate.json` remains `pending-independent-acceptance`. Its `source.proofCommit` remains the actual hosted checkout above. Final integrated-main reconciliation, source/paper referee, durable publication locations and acceptance remain coordinator bindings.

## Integration boundary

The outside integration script recognizes the explicitly declared hosted format and reads original `source_and_imports_before`/`source_and_imports_after` maps directly. It requires unchanged raw receipt files, current-run identities, strict source replay and exact six-part original artifact paths. The original local-receipt path remains unchanged. Its common reviewed-Aligned-hash gate additionally binds the stronger energy-index-discharge prose; it preserves the actual latest-main Formalized rigid-finiteness record.

The integration script still rejects a pending candidate. Only the coordinator may produce and independently approve a final accepted certificate and supply its exact hash through the existing `--accept-final` gate. Before publication, keep all relative receipt/archive/inventory references resolvable in the final durable bundle and bind any changed certificate bytes by a new explicit final hash.

A complete independently accepted hosted packet may discharge the proof-validation task without a mandatory second local recipe. No local/hosted artifact inventories or audit results are combined to manufacture a complete packet.
