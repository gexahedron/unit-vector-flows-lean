# Optional fallback to owned failed-build progress

Status: source-only proposal for a later retry if an actual need arises. No active branch or workflow was changed and no run was triggered. This proposal does not affect the running corrected validation.

## Exact source delta

- Base workflow blob: `0b055382a61be8126778a9fcceb464c5e171977b`; 9,164 UTF-8 bytes; SHA-256 `4ab226d0c55857bf010107334f6d35fdd463a244e18da3638bf9bfc9be4cd0f6`.
- Proposed workflow blob: `27c6495727a9ac32daf722f83989fa822e599d8e`; 9,182 UTF-8 bytes; SHA-256 `eb11570461036795e61c626a562fe022b32f1a12017568bd802ea75c6decbddc`.
- Exactly eight lines change: the owned cache prefix at its three existing occurrences, the donor artifact ID/ZIP size/ZIP SHA-256, and the two donor-provenance comments. All other bytes are unchanged.
- The prefix becomes `continuation-native-440d-progress-48433059255-1-` within the existing compatible-key format.

The automatic planner still determines the actual roots and contribution manifest. No root count is hard-coded. Build and fresh-check conditions, compiler/resource flags, common `ci.py` and gate use, read-only Actions/contents permissions, concurrency policy, cache path, packaging, and upload format are unchanged.

## Verified donor provenance

| Field | Value |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Producer run / attempt | `48433059255/1` |
| Producer result | `completed`, `failure` |
| Provider head | `78b21a389840ad4d3e9432e2c457326308dbb451` |
| Actual integration, confirmed in complete job log | `9e637780683e2703976fe577693334f62679276a` |
| Artifact | `16351122644`, `lean-checkpoint-1`, unexpired when checked |
| Outer ZIP bytes | `3630425301` |
| Outer ZIP SHA-256 | `3ce10c5b37080decb58e209720f53ca4c8abd4bbe7502850eb8b6074b0af6170` |
| Diagnostic job | `148764521428` |
| Complete decoded job-log UTF-8 bytes | `1788538` |
| Complete job-log SHA-256 | `e12e2a0d1309e3b9a148f6340a08ac6155cc2e199ae04cd993631babea0f7b3c` |
| Log chunk manifest | Git blob `6122e58bf72f989f0ff718a36646c4e6d54518dd` |
| Durable complete log checkpoint | Commit `90739e525f13fcfb41213e99868de706f59fb497` |

The current provider run and artifact-list metadata were read independently. Artifact ID, producer run/head, name, byte length, expiration state, and digest match the pinned values. The exact complete job log was rehashed and agrees with the artifact finalization lines. Its sole source diagnostic is the original EquationAdapter whnf heartbeat timeout; the incremental build failed before the fresh gate began.

The producer's pack output reports inner `checkpoint.tar.gz` SHA-256 `e1531824d95fd8779952f8653fe268bda86534932620d3f1709f092ef7127e66`, 3,630,424,943 bytes, and 101,988 inventoried files. These are log observations, not a new archive inspection. No archive was downloaded during this source preparation.

## Unchanged verification and acceptance boundary

The fallback authenticates the entire outer ZIP by exact size and SHA-256, requires the original two-member ZIP inventory and rejects directory, symlink, or encrypted entries, validates the authenticated inner checksum, removes the outer ZIP before cache staging, and invokes the unchanged common restorer with that checksum. Existing inner archive inventory/hash and compatibility checks remain in force.

A failed checkpoint supplies cached progress only. It does not certify the corrected EquationAdapter or any current root. The normal configured build and fresh-check path must still succeed, and proof/type/axiom acceptance remains separate. Any future integration must retain the actual source/run/plan provenance.

Independent review of this proposed YAML and the pinned donor remains required before any active use. The proposal has not been executed.
