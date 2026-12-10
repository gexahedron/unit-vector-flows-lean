# Independent final v7 helper and source binding review

**Verdict: the reviewed helper is correctly bound to the published repaired source and is suitable for the authorized diagnostic launch. This is infrastructure/source-binding review, not compiler or mathematical acceptance.**

Proof source: [926aef7c6c9e6d21f839f3ea452992e6cf49e163](https://github.com/gexahedron/unit-vector-flows-lean/commit/926aef7c6c9e6d21f839f3ea452992e6cf49e163).

Published helper: [1bafec5712a6074fa3ae9e6a49c12112fb463d0b](https://github.com/gexahedron/unit-vector-flows-lean/commit/1bafec5712a6074fa3ae9e6a49c12112fb463d0b), tree `38f4975f7bac1cc668206a03a82f86f74825f071`. The cache owner published it only after this review approved the final source/control bindings, retaining the expected-parent lease on helper `676a443ffa956315c089ea9ee7aa2ce52ee5dba7`. This reviewer did not update a helper ref.

The five published files were independently re-fetched at the helper commit. Their bytes match the reviewed unreferenced blobs:

| File | Git blob | SHA256 |
| --- | --- | --- |
| `.github/scripts/identity-cache-check-aa863.py` | `462481180221139680000896e8a7f62218bf3e94` | `04035c5d69f1cb444ae3322ef6df5a579402af7aa2a55ab1bdc15436b85abf57` |
| `.github/scripts/identity-cache-export-aa863.py` | `0d3ee01af76ba7f889d95c7dcff507d3fe255ada` | `edd1d42dd85ee4ee5cbe43bdc60f3020225a78bcde4d744cfd8df833911ac5f4` |
| `.github/workflows/identity-cache-export-aa863.yml` | `d7ce5a19f9b29a14005865d64eca295ffa4207a2` | `749dd1759ca276113eec668a873af51bb54325723e4dc9473b076e3f823dfa66` |
| `ci/cache-transport/identity-aa863.json` | `47d22b0b06cbed7511462c344099f7559c7e667a` | `0552e041e719c7d02fe05b6f3b23d018d0afd1ab00167ad358faeb29ebdaa391` |
| `docs/cache-transport-identity-aa863.md` | `3d01e3ff8bc0b5614e6e44cf98c1a3e5caff7d04` | `cb6801f0b31858cde2f110f53085858ed0c2c44e8f59c4879586d8c347621c4a` |

## Exact proof and control binding

The reviewer independently fetched all sixty allowed Lean source files directly from the immutable proof commit, rather than inferring their contents from a local working tree. Every source Git blob and parsed direct-import list agrees with the final control. All fifteen active implementation SHA256 values agree with the published public inventory.

The contribution blob is `06ba44ff062aabec7db22563447712e26e6e7fc7`. Its exact scope is fifteen implementation roots and one Audit root. The inventory contains fifteen origins, 89 required public heads and thirteen expanded definition bodies. Its updated blob is `8929c9a28a0c43c08345da52c5738f22275f7f09`, SHA256 `c90c62ac90ca7cbcc33df18ec0bb54b2b9f48a62687371bbba813ed784558b2e`.

All five pinned configuration/controller hashes agree with the proof commit. All four pinned runtime-verification inputs agree in both Git blob and SHA256: the lane verifier, updated inventory, unchanged compiler gate and existing audit parser. The checker, exporter and workflow point to the same proof commit. The checker itself remains byte-identical to the reviewed `04035c5d...` version.

The 60-file allowlist is exactly:

- 44 explicitly allowed dependency roots;
- fifteen owned implementation roots;
- one exhaustive Audit.

The dependency stages are `[5,16,8,1,1,1,1,1,1,9]`. The six single-root stages are the exact reviewed external parents, with no import edges between those six. The stage lists are disjoint from the owned contribution. Their source-pinned import graphs and the owned graph are acyclic.

These checks establish source identity and a bounded compilation plan. File existence, source reachability and a cached donor do not establish readiness of an import boundary.

## Dual donor review

The reviewer independently re-fetched live metadata for both immutable donors.

| Property | Earlier diagnostic donor | Main donor |
| --- | --- | --- |
| Run / attempt | `48464064591 / 1` | `48461501755 / 1` |
| Artifact | `16364940064` | `16364568147` |
| Producer head | `676a443ffa956315c089ea9ee7aa2ce52ee5dba7` | `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` |
| Checkpoint source | `193c60d08219743fc2ba860c5f354a3ea880b15f` | `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` |
| Branch | `codex/identity-cache-transport-20261210-aa863` | `main` |
| Workflow | `.github/workflows/identity-cache-export-aa863.yml` | `.github/workflows/lean-ci.yml` |
| Completed conclusion | failure | success |
| Outer ZIP bytes | 3,607,579,943 | 2,990,459,294 |
| Inner checkpoint bytes | 3,607,579,585 | 2,990,458,936 |

The exact digest pins are:

| Archive | SHA256 |
| --- | --- |
| Diagnostic outer ZIP | `ad3eb1cb812755e7649541979d64c5239bae600a32b7092849ccebedd3ee7bb3` |
| Diagnostic inner checkpoint | `1a76ea1f1d73b6a5bfbc4da70dd49f69fe4c9ba6a0c5ed038fe8c7bd3aff0251` |
| Main outer ZIP | `13cc76862c53c0d40a496fa538ef4d797175e30855e54d64f3aa1d1675723d16` |
| Main inner checkpoint | `4711ab7d43ebb82bf406e270dee6729a45a6c09bb47c69f66840088556a28951` |

The full native archives were not downloaded or admitted by this reviewer. Their complete archive and marker checks must succeed on the runner. The reviewed receiver independently checks each donor's repository, run, attempt, event, completed conclusion, head, branch, workflow, artifact metadata, outer and inner digest/size, exact two-file ZIP inventory, marker source and producer.

Both markers must match the current official compiler/configuration identity and ABI `46bc52e7df9951794fac271d46a5013a`. Compiler SHA256 remains `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

The restores are sequential calls to the unchanged common restorer. The reviewer read that restorer at the proof pin: it authenticates every allowed member and rejects a differing existing destination before modifying the cache. Distinct `donor` and `main-donor` markers and receipts preserve both provenance chains. Neither the earlier failure nor the main success is converted into acceptance of this contribution.

The dual-donor addition changes only the fixed second profile, sequential restore call and its provenance. The workflow adds two narrow provenance-file paths and updates the step title. The bounded checker and its acceptance gates are unchanged.

## Build and evidence gates preserved

Every dependency stage first qualifies all imports outside its exact allowlist with native `--no-build`. Every owned root similarly qualifies all direct imports before a one-root common plan/build. A blocked boundary is reported and skipped; no missing ancestor is silently added to the cold-build scope.

Only all fifteen successful owned incremental checks together with the complete non-owned import boundary allow the unchanged common fresh run for exactly sixteen roots. Fresh success then invokes the source-pinned read-only verifier while original compiler, import and output paths exist. It checks the actual receipts, all six owned output facets and the exhaustive audit transcript.

The upload patterns preserve plans, common receipts, raw logs, the exact owned strict-output stems, runtime-verifier output and both donor provenance chains. They exclude the large toolchain overlay and borrowed dependency output families. Optional native checkpoint packing remains separate and uses the unchanged common writer.

Partial diagnostics, cache restoration, a green helper job or a successful runtime consistency check do not change the blueprint action. Independent provenance, all actual-origin declarations including generated/private declarations, all 89 public types, all thirteen definition bodies, standard-three recursive axioms and the original mathematical contract still require acceptance review.

## First-run metadata

The reviewer independently queried the exact run-attempt endpoint and its attempt-specific job list:

| Field | Verified value |
| --- | --- |
| Run | [48471044711](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48471044711) |
| Attempt / run number | `1 / 7` |
| Event | `push` |
| Helper head | `1bafec5712a6074fa3ae9e6a49c12112fb463d0b` |
| Branch | `codex/identity-cache-transport-20261210-aa863` |
| Workflow | `.github/workflows/identity-cache-export-aa863.yml` |
| Repository and head repository | `gexahedron/unit-vector-flows-lean` |
| Job | [148895032918 — bounded-check](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48471044711/job/148895032918) |
| Run created | `2026-12-10T04:19:08Z` |
| Job started | `2026-12-10T04:20:42Z` |

At this metadata observation, the run and job were `in_progress`, their conclusions were null, and the job was authenticating/restoring the two native checkpoints. The exact helper checkout, proof-source checkout and pinned-compiler setup steps had completed successfully. The job list contained exactly this one attempt-1 job, bound to the same helper head. No owned compiler result, fresh result, audit transcript or acceptance is asserted by this initial run binding.

Endpoints: `/actions/runs/48471044711/attempts/1` and `/actions/runs/48471044711/attempts/1/jobs`. The proof source remains fixed by the independently verified workflow and control, rather than inferred from the helper's own head SHA.

## Review boundary

This review used read-only GitHub source and metadata retrieval. The reviewer created three unreferenced reviewed script/workflow blobs during workspace recovery, then independently re-fetched the final five published files. No Lean execution, cache admission or helper ref update was performed by this reviewer. The original action remains Open.
