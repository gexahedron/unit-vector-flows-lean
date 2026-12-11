{
  "schema": "independent-b88d-forest45-launcher-source-review-v1",
  "status": "PASS source/provenance review; not deployed or executed by reviewer",
  "reviewer": "build_environment",
  "repository": "gexahedron/unit-vector-flows-lean",
  "baseline_git_blob": "2308beb11197712d522e1dbf460b2751b5c614d1",
  "candidate_git_blob": "8946940e7ccc1515c17b959698b828cd318cc282",
  "intended_path": ".github/workflows/continuation-class-forest-b88d.yml",
  "replacements": [
    [
      "# Temporary root-junction launcher; remove before merging this contribution.",
      "# Temporary forest-class launcher; remove before merging this contribution."
    ],
    [
      "Continuation original root junction b88d",
      "Continuation original forest classes b88d"
    ],
    [
      "codex/continuation-level-root-b88d",
      "codex/continuation-level-forest-b88d"
    ],
    [
      "continuation-class-root-junction-b88d.yml",
      "continuation-class-forest-b88d.yml"
    ],
    [
      "ci/lean/contributions/continuation-class-root-junction-b88d.json",
      "ci/lean/contributions/continuation-class-forest-b88d.json"
    ],
    [
      "# Successful accepted-15/31 producer; the current 26/44 root-junction scope still runs fresh.",
      "# Successful accepted-24/33 producer; the current 45/138 forest-class scope still runs fresh."
    ],
    [
      "48626726831",
      "48661574187"
    ],
    [
      "da516d9b12f07add38fc0b40fcd60908fddf5b1a",
      "d8347a99b316ba28743dcffa0cdb74a1311b5b6e"
    ],
    [
      "16448350220",
      "16464584617"
    ],
    [
      "3920952525",
      "3979093119"
    ],
    [
      "26cbf68b32dfd9dd896f4cde609e4fbb9a02d360ed0029386678ea21bcc7ccfd",
      "37feb81874c817453a37cffef75c7c6cbf2ff169ffa89030a828d75ccfe9da03"
    ],
    [
      "3920952167",
      "3979092761"
    ],
    [
      "36c8fed21dd49bd553fb7e0794bdc21dd4431bd4d9fd67fc4d4a7a9de48ac274",
      "a96d122e2d71dc825495c136a20e29c0a1615e511409d9ed70a93d754e769c12"
    ],
    [
      "producer[\"path\"] != \".github/workflows/continuation-class-junction-b88d.yml\"",
      "producer[\"path\"] != \".github/workflows/continuation-class-parent-junction-b88d.yml\""
    ]
  ],
  "exact_whole_source_equality_after_only_these_replacements": true,
  "line_delta": [
    {
      "line": 1,
      "old": "# Temporary root-junction launcher; remove before merging this contribution.",
      "new": "# Temporary forest-class launcher; remove before merging this contribution."
    },
    {
      "line": 3,
      "old": "name: Continuation original root junction b88d",
      "new": "name: Continuation original forest classes b88d"
    },
    {
      "line": 7,
      "old": "    branches: [codex/continuation-level-root-b88d]",
      "new": "    branches: [codex/continuation-level-forest-b88d]"
    },
    {
      "line": 16,
      "old": "      - '.github/workflows/continuation-class-root-junction-b88d.yml'",
      "new": "      - '.github/workflows/continuation-class-forest-b88d.yml'"
    },
    {
      "line": 30,
      "old": "    if: github.repository == 'gexahedron/unit-vector-flows-lean' && github.event_name == 'push' && github.ref == 'refs/heads/codex/continuation-level-root-b88d'",
      "new": "    if: github.repository == 'gexahedron/unit-vector-flows-lean' && github.event_name == 'push' && github.ref == 'refs/heads/codex/continuation-level-forest-b88d'"
    },
    {
      "line": 36,
      "old": "      INPUT_CONTRIBUTION: ci/lean/contributions/continuation-class-root-junction-b88d.json",
      "new": "      INPUT_CONTRIBUTION: ci/lean/contributions/continuation-class-forest-b88d.json"
    },
    {
      "line": 158,
      "old": "        if: github.event_name == 'push' && github.ref == 'refs/heads/codex/continuation-level-root-b88d' && env.INPUT_CONTRIBUTION == 'ci/lean/contributions/continuation-class-root-junction-b88d.json' && steps.plan.outputs.has-roots == 'true' && steps.incremental-cache.outputs.cache-matched-key == ''",
      "new": "        if: github.event_name == 'push' && github.ref == 'refs/heads/codex/continuation-level-forest-b88d' && env.INPUT_CONTRIBUTION == 'ci/lean/contributions/continuation-class-forest-b88d.json' && steps.plan.outputs.has-roots == 'true' && steps.incremental-cache.outputs.cache-matched-key == ''"
    },
    {
      "line": 171,
      "old": "          # Successful accepted-15/31 producer; the current 26/44 root-junction scope still runs fresh.",
      "new": "          # Successful accepted-24/33 producer; the current 45/138 forest-class scope still runs fresh."
    },
    {
      "line": 173,
      "old": "          producer_run = 48626726831",
      "new": "          producer_run = 48661574187"
    },
    {
      "line": 174,
      "old": "          producer_head = \"da516d9b12f07add38fc0b40fcd60908fddf5b1a\"",
      "new": "          producer_head = \"d8347a99b316ba28743dcffa0cdb74a1311b5b6e\""
    },
    {
      "line": 175,
      "old": "          artifact_id = 16448350220",
      "new": "          artifact_id = 16464584617"
    },
    {
      "line": 176,
      "old": "          zip_bytes = 3920952525",
      "new": "          zip_bytes = 3979093119"
    },
    {
      "line": 177,
      "old": "          zip_sha = \"26cbf68b32dfd9dd896f4cde609e4fbb9a02d360ed0029386678ea21bcc7ccfd\"",
      "new": "          zip_sha = \"37feb81874c817453a37cffef75c7c6cbf2ff169ffa89030a828d75ccfe9da03\""
    },
    {
      "line": 178,
      "old": "          checkpoint_bytes = 3920952167",
      "new": "          checkpoint_bytes = 3979092761"
    },
    {
      "line": 179,
      "old": "          checkpoint_sha = \"36c8fed21dd49bd553fb7e0794bdc21dd4431bd4d9fd67fc4d4a7a9de48ac274\"",
      "new": "          checkpoint_sha = \"a96d122e2d71dc825495c136a20e29c0a1615e511409d9ed70a93d754e769c12\""
    },
    {
      "line": 188,
      "old": "              or producer[\"path\"] != \".github/workflows/continuation-class-junction-b88d.yml\"",
      "new": "              or producer[\"path\"] != \".github/workflows/continuation-class-parent-junction-b88d.yml\""
    }
  ],
  "producer": {
    "id": 48661574187,
    "run_attempt": 1,
    "event": "push",
    "path": ".github/workflows/continuation-class-parent-junction-b88d.yml",
    "head_sha": "d8347a99b316ba28743dcffa0cdb74a1311b5b6e",
    "head_branch": "codex/continuation-level-class-b88d",
    "status": "completed",
    "conclusion": "success",
    "accepted_execution_receipt": "adec9c82e3ab99d5d4d801d0ce54ff0402cb9bb8",
    "independent_root_acceptance": "c02619f8f9ed9525216b3f0b95bbcf1fa1130b72",
    "semantic_acceptance": "7f57ba42123506e4756fdd894f7b6fed7492bd35"
  },
  "artifact": {
    "id": 16464584617,
    "name": "lean-checkpoint-1",
    "size_in_bytes": 3979093119,
    "url": "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/16464584617",
    "archive_download_url": "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/artifacts/16464584617/zip",
    "expired": false,
    "created_at": "2026-12-10T22:42:14Z",
    "expires_at": "2026-12-24T22:41:42Z",
    "updated_at": "2026-12-10T22:42:14Z",
    "digest": "sha256:37feb81874c817453a37cffef75c7c6cbf2ff169ffa89030a828d75ccfe9da03",
    "workflow_run": {
      "id": 48661574187,
      "repository_id": 1477884363,
      "head_repository_id": 1477884363,
      "head_branch": "codex/continuation-level-class-b88d",
      "head_sha": "d8347a99b316ba28743dcffa0cdb74a1311b5b6e"
    }
  },
  "inner_checkpoint": {
    "raw_line": 3175,
    "archive": "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/.lean-ci/checkpoint.tar.gz",
    "sha256": "a96d122e2d71dc825495c136a20e29c0a1615e511409d9ed70a93d754e769c12",
    "bytes": 3979092761,
    "files": 108361,
    "source_raw_manifest": "27d085c1c6e01020fa575830cd2f181081788739"
  },
  "gates_preserved": [
    "Exact owned repository/branch/event/path and fixed contribution scope",
    "Read-only contents and actions permissions",
    "Native cache lookup, same ABI/cache key scheme; fallback only on absent cache match and nonempty roots",
    "Producer identity, successful attempt1, commit, branch, event and workflow path",
    "Outer metadata and downloaded size/SHA256; two ZIP members, link/encryption checks; inner size/checksum and common ci.py restore",
    "Locked packages, immutable config checks, normal plan, incremental build and warning-as-error fresh driver",
    "Failed-progress cache save and full checkpoint/log upload",
    "No cancellation permission or cancellation behavior introduced"
  ],
  "limits": [
    "Outer digest and size were independently fetched as GitHub metadata; inner digest/size were independently bound to the complete accepted producer raw. Archive bytes were not downloaded or independently hashed in this review.",
    "This source-only review does not claim the45-origin/138-public forest compilation or any fresh proof acceptance.",
    "The branch should be created at the exact nonzero reviewed base before advancing, preserving the normal push comparison base.",
    "Remove the temporary launcher before eventual contribution merge. Protected lean-ci.yml/ci.py/lean_gate.py remain untouched."
  ]
}
