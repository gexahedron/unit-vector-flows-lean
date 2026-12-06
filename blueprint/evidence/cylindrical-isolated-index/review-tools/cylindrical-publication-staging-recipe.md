# Scoped cylindrical evidence publication staging

`stage_cylindrical_publication.py` is an outside-repository preparation helper. Its source is prepared for independent review; it has not been run against a candidate. It starts no compiler, invokes no assembler or integration recipe, changes no tracked file, and supplies no missing machine result.

## Explicit approval boundary

Run only after the actual hosted assembler has produced a complete candidate and the coordinator has independently accepted that exact candidate and final source/paper referee. The root must provide its own JSON approval record, supply that record's exact SHA-256 on the command line, and supply the final referee hash and latest integrated-main commit separately. The helper does not create an approval record or decide that proof evidence is sufficient.

The record schema is shown below. This is documentation with invalid placeholder hashes, not an actual approval:

```json
{
  "schema": "gexahedron.cylindrical-publication-root-acceptance/v1",
  "status": "approved",
  "reviewer": "/root",
  "date": "YYYY-MM-DD",
  "candidateSha256": "EXACT_COMPLETED_PENDING_CANDIDATE_SHA256",
  "sourceRefereeSha256": "EXACT_FINAL_REFEREE_SHA256",
  "proofCommit": "ACTUAL_HOSTED_PROOF_COMMIT",
  "integratedMain": "LATEST_UPSTREAM_MAIN_COMMIT",
  "integrationCommit": "CURRENT_COMMIT_CONTAINING_PROOF_AND_INTEGRATED_MAIN",
  "integrationTree": "TREE_OF_THAT_CURRENT_INTEGRATION_COMMIT"
}
```

The root record may carry further review references; its raw bytes are copied unchanged. Its `reviewer` value is an explicit coordinator declaration, not a cryptographic signature. The command-line record hash binds the particular approval the root supplies.

The actual hosted proof commit remains distinct from the newer integrated-main commit and the integration commit/tree. Both the proof and integrated-main commits must be ancestors of the current immutable integration commit. The helper consumes the completed candidate's actual project/configuration inventory; it rejects any intervening Git diff affecting those paths or the paper and rehashes the corresponding current source files. It does not substitute a static planned closure or an earlier run for that actual inventory.

## Staging command after acceptance

Use a new outside directory whose parent exists. The entire `--stage` path must be absent. Paths below are placeholders; the command is not an instruction to run before acceptance.

```bash
python /workspace/scratch/8cfeab54e326/build/stage_cylindrical_publication.py \
  --repo /workspace/scratch/8cfeab54e326/unit-vector-flows-lean \
  --bundle /absolute/path/to/completed-hosted-candidate \
  --root-acceptance /absolute/path/to/root-acceptance.json \
  --root-acceptance-sha256 EXACT_ROOT_APPROVAL_SHA256 \
  --referee /absolute/path/to/final-referee.md \
  --referee-sha256 EXACT_FINAL_REFEREE_SHA256 \
  --integrated-main LATEST_UPSTREAM_MAIN_COMMIT \
  --stage /workspace/scratch/8cfeab54e326/build/new-publication-stage
```

The helper rejects symlinks, existing destinations, unsafe relative locators and changed inputs. Preflight checks are read-only. If a later copy fails, any partial staging directory is incomplete and must not be used; the accepted outer certificate is written last. A retry requires a new staging directory.

## Produced layout and references

The staged `blueprint/evidence/cylindrical-isolated-index/` directory contains the complete assembler output byte-for-byte, including `candidate.json` with its original pending status, original raw receipts/logs/provenance, the exact provider ZIP, provider records and reviewed helper files. It additionally contains the unchanged supplied approval record at `coordinator/root-acceptance.json` and the generated `publication-files.json`.

The scoped inventory hashes every support file and records its byte size. It excludes itself, the outer accepted certificate and the outer integration record; those exclusions avoid circular hashes. The helper does not create the integration record. The original pending candidate and raw root approval are included in the support inventory.

The two outer files are:

- `blueprint/evidence/cylindrical-isolated-index.json`: the accepted wrapper derived from the exact supplied approval.
- `blueprint/evidence/cylindrical-isolated-index-referee.md`: unchanged final referee bytes.

The accepted wrapper prefixes exactly 24 pre-existing locators with `cylindrical-isolated-index/`: thirteen strict receipt paths, eight hosted support paths, two external-foundation paths and the audit inventory path. Their hashes remain unchanged. The helper checks each original and rebound reference, checks the reviewed helper files and owned logs, and checks all copied support bytes. The wrapper also binds the original pending candidate hash, scoped inventory hash, raw approval hash and final referee hash.

An inverse-rebinding guard verifies that removing only the declared coordinator fields and restoring the original schema/status/date exactly recovers the parsed original candidate. Raw producer records and all original absolute paths, receipt commands, input maps, replay paths, compiler locations, ZIP member names, helper/event identities and proof commit remain untouched. No local artifact inventory or synthetic compiler result is introduced.

## Final integration remains a separate action

The helper prints the exact accepted wrapper and referee hashes. The root may then pass those staged files to the unchanged integration recipe and its explicit `--accept-final` gate. The complete support tree must be published alongside that recipe's metadata/certificate/referee outputs in the same commit. This staging helper performs neither repository copying nor Git publication.

If the actual completed candidate schema differs from the reviewed schema, stop and adapt the helper through source review. Do not bypass a failed locator, source binding or approval check. The original pending bundle remains unchanged and is the provenance record for the accepted wrapper.
