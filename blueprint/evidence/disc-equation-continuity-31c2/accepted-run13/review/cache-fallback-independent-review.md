# Independent review of the pinned full-checkpoint fallback

Reviewer: `/root/trine_equation`. This reviewer did not author the proposed
workflow change and made no change to the common controls, workflow, running
jobs, proof sources, blueprint status or claims.

**Finding: the proposed fallback is suitable for cache reuse under the existing
gates. It does not grant mathematical acceptance.** The exact reviewed proposed
workflow SHA-256 is
`316272209d501b129f9340dfea2357032a735438f05b7149708efc10121f125c`.
It was compared with
`.github/workflows/disc-equation-continuity-check-31c2.yml` at mathematical head
`0d4a9043bdf9d80f03633203c182c5278475a565`.

## Independently authenticated candidate

I independently fetched the standard run, its attempt-1 job list, its artifact
list and the complete official job log through the GitHub connector. Exact
returned snapshots are saved under
[cache-fallback-independent](cache-fallback-independent/), with hashes in the
[preflight record](cache-fallback-independent/preflight.json).

| Identity | Independently observed value |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Standard workflow | `.github/workflows/lean-ci.yml`, workflow ID `444060126` |
| Run / attempt | `48183448529` / `1` |
| Source head | `2817737b05e53ce329d1b6d0672c6894d84675dd` |
| Actually checked integration | `e0a9e64e9b51d26398713809eabf28aa8b0c04b7` |
| Job | `147892191572` |
| Artifact | `16228592514`, `lean-checkpoint-1` |
| ZIP size | `3633708325` bytes |
| ZIP SHA-256 | `a769808f54c219e13ffb7ae9afae19e630db863d615d01f6e83aa42ac3240fde` |
| Inner checkpoint size | `3633707967` bytes |
| Inner checkpoint SHA-256 | `d439b88928f61dc73d6a05bfceb666dcf78c4688c3db8fcf75df3a3ee575df70` |
| Checkpoint inventory count reported by the producer | `101964` files |
| Official job-log SHA-256 | `7e67eb9175ad2efc666cb38c9c28f2dbccceaa690e950d48ce91d7f60b6aaf26` |

The run and job are completed with conclusion **failure**. Infrastructure tests,
cache preservation, checkpoint packaging and artifact upload succeeded. The
artifact is reusable dependency progress from that failed mathematical check;
it is not a successful theorem or audit receipt. The proposal states this
distinction explicitly.

The source identity comes from the immutable run and artifact metadata. The
run API's nested `pull_requests` entry now reports a later live PR head, so that
mutable nested entry was not used to identify the producer. The executed
integration, both checksums, sizes and file count are independently corroborated
by the official log. The artifact API independently supplies the ZIP digest and
reported that this sole `lean-checkpoint-1` artifact was unexpired.

Official references:

- [Producer run API](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/runs/48183448529)
- [Attempt-1 jobs API](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/runs/48183448529/attempts/1/jobs?per_page=100)
- [Artifacts API](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/actions/runs/48183448529/artifacts?per_page=100)
- [Official producer job](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48183448529/job/147892191572)

## Cache-miss guard and authentication

The restore step gains an ID and uses a contribution-specific full-checkpoint
cache namespace. The key retains the native ABI identity and the pinned
producer run/attempt. Its save step uses the matching namespace, allowing later
attempts to reuse the complete baseline and subsequent incremental progress.
The full-baseline namespace sits under the common `lean-v1-ABI-` prefix, so
standard CI may also reuse these full caches. Our restore matches only the
more specific full-baseline subprefix and does not fall back to older partial
cache keys. I checked the final interoperability adjustment mechanically:
only these three key-prefix strings differ from the previously reviewed
`e819e121…` proposal; authentication, extraction and fresh-check logic are
byte-for-byte unchanged.

The fallback runs only when `cache-matched-key` is empty. This preserves prefix
hits. I independently checked the official
[actions/cache v4 restore definition](https://github.com/actions/cache/blob/v4/restore/action.yml)
and [documentation](https://github.com/actions/cache/blob/v4/restore/README.md):
`cache-hit` distinguishes exact primary-key matches, while a prefix match can
restore data despite a false `cache-hit`. The fetched Git blob identities are
recorded in
[actions-cache-v4-restore-docs.json](cache-fallback-independent/actions-cache-v4-restore-docs.json).

The fallback downloads one immutable artifact ID through `gh api --method GET`
using the existing read-only token permissions. The bytes are streamed to a
new exclusive temporary file. The proposed code checks the full outer ZIP size
and pinned digest before interpreting it. It then requires exactly the two
expected distinct member names, rejects directories, links and encryption, and
checks the exact inner size and checksum-file contents.

Only `checkpoint.tar.gz` is copied into a hard-coded file in the generated
temporary directory. No ZIP member path is extracted into the repository or
cache. The outer ZIP is removed before the common restorer stages its output,
reducing the simultaneous storage requirement. The official GitHub CLI source
for `gh api` was also inspected: its non-JSON response path copies the response
body to the output writer (`cli/cli`, `pkg/cmd/api/api.go`, fetched Git blob
`9a81109b8beff3d015b48f1a8e0fd02172427355`).

## Unchanged admission and proof gates

The inner archive is passed to the existing `tools/lean/ci.py restore` with the
explicit pinned `--sha256`. That unchanged implementation checks the complete
toolchain/platform/configuration identity, rejects duplicate or unlisted
members, restricts destinations to the current ABI cache and run records,
rejects traversal and links, authenticates every staged member, and refuses a
conflicting existing destination. It authenticates the full archive before
admitting new cache files and does not overwrite differing existing files.
The fallback does not unpack project sources, hooks or workflow files.

I compared the following current files against both the producer source and
the run-8 mathematical source. Their bytes agree; exact hashes are in the
preflight record:

- `tools/lean/ci.py`, `tools/lean/lean_gate.py`, `tools/lean/test_ci.py`;
- the standard `lean-ci.yml`, toolchain, Lake configuration and package lock;
- the contribution manifest and the exhaustive `DiscEquationContinuity/Audit.lean`.

Normalizing only the three declared cache changes makes the proposed workflow
identical to its prior version. The original source/integration verification,
root planning, common infrastructure tests, locked package restoration,
`build --fresh --jobs 1 --memory-mib 10000`, evidence packaging and upload remain
unchanged. So do the nine implementation roots, Audit root, 44 required public
heads, read-only `contents`/`actions` permissions, concurrency group and
`cancel-in-progress: false`.

## Bounded control validation and limits

The independent [checker](cache-fallback-independent/check_workflow.py) parses
the proposed YAML and embedded Python, checks the exact cache keys, miss guard,
token scope, unchanged prior steps and pinned constants, and exercises eight
small admission cases. The valid case reaches the unchanged-restorer invocation;
wrong ZIP size, wrong ZIP hash, a foreign member, duplicate member names, a
symlink, wrong inner size and wrong checksum are rejected before restore.
Every case preserves a sentinel project source and cleans its temporary files.
Results are in [control-tests.json](cache-fallback-independent/control-tests.json).

Those fixtures replace only the artifact constants inside the test process and
mock network/restorer calls. They do not execute Lean, restore a real cache,
emulate proof acceptance, or alter the production proposal. The large real
checkpoint was not downloaded locally by this reviewer. Its actual body and
compatibility must still pass the pinned workflow checks and unchanged common
restorer on the runner. Fresh owned-root compilation, exhaustive origin audit
and independent original-contract/evidence acceptance remain mandatory.
