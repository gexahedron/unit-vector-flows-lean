# Actual pin format (no runnable pin supplied)

All values must come from real provider objects and separately reviewed immutable Git objects. This document contains no accepted example or placeholder-ready configuration. The driver accepts JSON at the fixed workflow path `preview-pin.json` or `stage-pin.json`; neither file is supplied in this draft.

## Top-level fields

| Field | Required value |
|---|---|
| `schema` | `coherent-broken-collar-hosted-integration-pin/v1` |
| `mode` | Exactly `preview` or `stage`, matching the fixed workflow command |
| `proof_commit` | Full 40-character accepted proof commit |
| `latest_main_commit` | Full latest-main commit independently inspected before preview |
| `source_base_commit` | Existing clean source-integration commit with that exact main as its sole parent |
| `driver_sha256` | Exact independently reviewed driver bytes |
| `source_manifest_sha256` | Raw proof `blueprint/evidence/native-coherent-broken-collars.sources.json` hash |
| `checker_artifact` | Actual successful checker artifact binding described below |
| `preview_artifact` | Stage only: actual successful preview artifact binding described below |
| `action_review` | Stage only: independent action-review Git object binding described below |

The current source-base plan is additions only. The driver verifies all 52 contribution source identities, requires already-present main sources to be identical, verifies all four document bytes against the proof, and forbids changes to any existing main path. It additionally passes the entire accepted project-source inventory to unchanged ad16; matching only the contribution manifest is insufficient.

## Artifact binding fields

Both artifact objects require all of:

| Field | Meaning |
|---|---|
| `run_id`, `run_attempt`, `job_id`, `pr_number` | Positive integer IDs for the actual artifact-producing checker or preview job |
| `head_sha` | Exact provider run/job head and inspected workflow source ref |
| `workflow_sha256` | Exact workflow file bytes at that head |
| `artifact_id`, `artifact_name` | Exact provider artifact identity and code-enforced run/attempt name |
| `artifact_sha256`, `artifact_bytes` | Provider ZIP SHA-256 and exact compressed byte count |
| `job_log_sha256` | Raw log of the artifact-uploading job, containing the exact upload ID/name/digest |

For `checker_artifact`, also require:

- `acceptance_sha256`: raw `acceptance-result.json`.
- `inventory_sha256`: raw `authenticated-project-closure.json`.
- `review_pin_sha256`: actual checker `pin.json` at `head_sha`.

The checker workflow is fixed to `.github/workflows/coherent-broken-collar-independent-review.yml`, with the source hash published in this driver. Its branch is `codex/coherent-broken-collar-review-20261206-6f8b`, job `independent-review`, upload step `Preserve independently accepted reports`, and artifact name
`coherent-broken-collar-independent-review-<run_id>-<run_attempt>`.
A changed checker/workflow implementation requires new independent source review, not a permissive pin update.

For `preview_artifact`, also require:

- `preview_report_sha256`: raw `preview-report.json`.
- `proposal_sha256`: complete raw `proposal.json`, including all large baseline maps.

Its branch is `codex/coherent-broken-collar-hosted-preview-6f8b`, job `preview`, workflow `.github/workflows/coherent-broken-collar-hosted-preview.yml`, upload step `Preserve authenticated preview`, and artifact name
`coherent-broken-collar-integration-preview-<run_id>-<run_attempt>`.
The checker-artifact binding in stage must equal the one embedded in the accepted preview report.

## Independent action-review binding

`action_review` contains `commit` (full immutable Git commit), `path` (canonical repository-relative regular JSON file), and `sha256` (raw bytes). The file must have been authored by a separate reviewer after examining the actual preview.

The existing preparer requires schema `coherent-broken-collar-action-acceptance/v2`, decision `accept`, the sole action ID, substantive `reviewedBy` / `reviewReference`, exact base/proof/preparer/accepted-result/source-manifest/project-inventory/action/proposal identities, and true preservation/scope flags. These requirements are documented for interoperability; this draft does not supply or generate such a file.

The acceptance report's `run_id`, `job_id`, `artifact_id`, `helper_commit` and `workflow_commit` describe the **proof producer**. They must never be copied into the checker artifact binding merely because they occur in `acceptance-result.json`.

## No activation yet

Only the draft driver, this format description, README, inactive workflow templates and source inventory are published. Before a workflow is installed or triggered, the parent must obtain actual successful checker identities, create/review the exact source base, supply an actual pin, and independently review all write-capable code. Stage additionally waits for the real preview and separately accepted full proposal.
