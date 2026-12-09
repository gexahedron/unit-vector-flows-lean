# Local review of the finite-energy scoped compiler packet

The receiver is inert review code. It invokes no Lean process, restores no cache,
makes no network request and writes no repository ref. It consumes the original
small artifact plus independently fetched GitHub provider records and source
snapshots. The provider JSON is trusted input from authenticated connector reads;
local JSON has no independent signature. Every supplied record is retained and
hashed in the output.

The included `scoped-receiver-spec-first-run.json` pins the first accelerated
producer, run **48320518023/1**, head
`1b436c02471b3acb4c5b5292decfac2cf61e72c1`. That run exposed source diagnostics and
failed. This spec is an example of a fixed identity, **not acceptance evidence**.
Before reviewing a corrected producer, make a separately reviewed spec that pins
its exact run, head/tree, all seven current Lean source hashes and current
source-checker/workflow hashes. Keep the original proof head/tree as the ancestry
and source-review reference. No expected source hash is hardcoded in the receiver.

## Inputs

Supply an existing ZIP downloaded for the exact provider artifact, a provider
directory, and a snapshot directory containing the sixteen pinned source/control
paths. Fetch snapshots at the actual checked integration commit, with the
executed workflow also bound to its own recorded workflow commit. The provider
directory uses these filenames:

| File | Immutable GitHub API source |
| --- | --- |
| `run.json` | `/actions/runs/RUN/attempts/ATTEMPT` |
| `jobs.json` | `/actions/runs/RUN/attempts/ATTEMPT/jobs?per_page=100` |
| `artifacts.json` | `/actions/runs/RUN/artifacts?per_page=100` |
| `producer-job.log` | Full original `/actions/jobs/JOB/logs` |
| `checked-commit.json` | `/git/commits/SOURCE_COMMIT` |
| `checked-tree.json` | `/git/trees/SOURCE_TREE?recursive=1` |
| `producer-head-commit.json` | `/git/commits/REVIEWED_PRODUCER_HEAD` |
| `reviewed-proof-commit.json` | `/git/commits/a85dae74dca74188be2acc09288f8dc205b528cc` |
| `workflow-commit.json` | `/git/commits/GITHUB_WORKFLOW_SHA` |
| `workflow-tree.json` | `/git/trees/WORKFLOW_TREE?recursive=1` |
| `base-ancestry.json` | Required if event BASE_SHA differs from CHECKED_BASE_SHA: `/compare/BASE_SHA...CHECKED_BASE_SHA` |
| `donor-run.json` | Required on a donor restore: `/actions/runs/48169698680/attempts/1` |
| `donor-artifact.json` | Required on a donor restore: `/actions/artifacts/16223281123` |

All endpoints are under
`https://api.github.com/repos/gexahedron/unit-vector-flows-lean`.
Use the original provider responses without modifying their fields. Complete
trees must be untruncated. If source and workflow commits are identical, the
same immutable commit/tree response can supply both recorded filenames.

The provider ZIP digest and size authenticate exactly three ZIP members. The
inner checksum authenticates the tar; its first manifest must be byte-identical
to the outer manifest. The receiver rejects traversal, aliases, links, duplicate
or missing members and unexpected namespaces, and rehashes every retained body.
Each exported source/control must match both its independent snapshot and the
actual checked commit's Git blob. The checked merge has ordered parents
`CHECKED_BASE_SHA` and the reviewed PR head. A distinct event BASE_SHA must be a
verified ancestor of that actual checked base.

## Run

Use new task-owned work and output directories:

```sh
python3 tools/lean/continuation_finite_energy_receive_scoped_4210.py \
  --spec /absolute/reviewed-current-spec.json \
  --provider /absolute/provider-records \
  --snapshot /absolute/checked-source-snapshot \
  --zip /absolute/original-artifact.zip \
  --work /absolute/new-transport-work \
  --output /absolute/new-independent-review
```

The success report requires the unchanged common checker to have freshly checked
all seven roots with the original strict flags, complete six-facet output hashes,
stable imports, earlier fresh owned imports, and the full raw audit transcript.
The exhaustive audit covers the exact 24 public names/kinds/owners, six origins,
all private/generated declarations, three complete contract bodies and only
`propext`, `Classical.choice`, and `Quot.sound`. The complete audit function is
AST-identical to the independently reviewed receiver at commit
`6dce5598d795e60d6b53ec1b1f1c1d301cf83f4a`.

Cache provenance is checked separately. A cold run must retain the authenticated
standard donor receipt and unchanged common-restorer transcript. A subsequent
run may show its compatible task-owned Actions cache key. Neither route confers
acceptance on owned proofs. Borrowed dependency bodies are intentionally absent
from the small packet; their recorded digests and stable namespace are retained.
Optional raw-body availability is informational, never an added acceptance gate.

`independent-review.json` is the verifier's verdict. `packet-inventory.json`
hashes all retained raw files and records the verifier source hash. A compiler
evidence success still requires the separate mathematical review of the complete
public types and contract bodies against the paper. This script changes no
blueprint status.

## Local preparation checks

The recorded local checks are syntax and bounded synthetic-envelope tests only.
They accept a well-formed transport fixture and reject mismatched manifests,
duplicate/missing/unlisted members, traversal, nonregular members and body
corruption. They also compare the complete audit function's AST with the previous
reviewed implementation. These checks do not claim a successful producer packet
or any Lean proof result.

## Complete tree inventories when the connector response is too large

The complete checked/workflow tree inputs may be derived from Git tree objects
when a single recursive GitHub API response exceeds the connector limit. Use
`tools/lean/continuation_finite_energy_git_tree_inventory_4210.py` with the
isolated repository object store and the exact authenticated **nonrecursive**
root response at the tree SHA named by the provider's immutable commit record.
The deriver rehashes every referenced tree body to its Git object ID, compares
all immediate root entries with the API response, and walks the complete tree.
It records the raw API response text and its SHA256, every tree object's Git SHA1
and body SHA256, entry counts, and its own source hash inside an explicit
`derived_inventory` field. It does not reset or modify the worktree or refs;
Git may fetch missing promised source objects from the preconfigured remote.

```sh
python3 tools/lean/continuation_finite_energy_git_tree_inventory_4210.py \\
  --repo /absolute/isolated-source-repository \\
  --api-root /absolute/exact-nonrecursive-api-root.json \\
  --output /absolute/provider-records/checked-tree.json
```

Perform this for the actual checked merge tree after it is known. The workflow
tree can reuse that complete derived input when its root SHA is identical. The
frozen receiver remains unchanged: it checks the actual commit/root linkage and
all sixteen exported file blob identities against the complete inventory.
The preparation at head51e49d24 recovered17,601 entries from756 rehashed trees;
this is source identity evidence, not proof acceptance.
