# Bounded receiver for the hosted integration checkpoint

`receive-hosted-checkpoint.py` verifies the **complete standard CI artifact**
while retaining only the evidence needed for this contribution. It does not
modify `tools/lean/ci.py`, the shared compiler gate, or the local eight-root
exporter.

The hosted automatic PR gate has **65 roots**: the 57 upstream
`ContinuationEquationContinuity` modules and our eight
`ContinuationNativeContinuity` modules. Its complete plan, control summary,
strict compiler records, and inherited-input metadata remain unchanged in the
filtered output. Only our eight compiler logs and 48 strict output facets are
retained as bodies. A filtered eight-module export is never described as an
eight-root hosted compiler run.

## Required pins

Supply three ordinary JSON files. The expected-pin file is reviewed separately;
it is not inferred from the archive being verified.

| Expected-pin field | Required value or source |
| --- | --- |
| `schema` | `jain-440d-hosted-receiver-pins/v1` |
| `repository` | `gexahedron/unit-vector-flows-lean` |
| `run_id`, `run_attempt` | `48425469848`, `1` for the initial hosted attempt |
| `head_sha` | Provider's validation-branch head `81813f3ac8e508a9a56ffdab97237cec4ae86643` |
| `integration_commit` | Actual PR integration checkout `f83ecb3e493711f5cbf6183faeff06ae2ea67124` |
| `workflow_sha` | Independently pinned `GITHUB_WORKFLOW_SHA`; expected to be the integration checkout for this run |
| `owned_source_commit` | The source checkpoint `d66911d240fa17ae910f449fdb7a54b0c1396c82` |
| `validation_tree`, `integration_tree` | The separately reviewed Git tree pins; these are recorded, not reconstructed from an artifact |
| `artifact_id` | Exact GitHub artifact identifier |
| `outer_zip_sha256`, `outer_zip_bytes` | Provider artifact digest and byte count |
| `artifact_metadata_sha256`, `run_metadata_sha256` | SHA256 of the exact raw JSON files passed to the receiver |
| `identity` | Complete reviewed `ci.py identity` value, including compiler and configuration hashes |
| `source_sha256` | Exact source-hash map for all 65 expected roots, derived from the reviewed Git blobs |

The other two files contain the provider artifact object and workflow-run
object, respectively. Their raw bytes are hash-bound, then their artifact name,
repository, run, attempt, workflow path, event, head commit, digest, size, and
expiration status are checked. The provider head and actual integration
checkout have distinct fields. The archive marker and plan must name the
integration commit; they are never normalized to the provider head or the older
local validation commit `400b278e…`.

The current provider JSON response and archive layout must be inspected before
the first real use. The receiver expects the ordinary GitHub Actions artifact
object with `digest`, `size_in_bytes`, and `workflow_run`, and the standard
`ci.py pack` format. If a tool wraps either provider object in an envelope,
prepare and pin the object bytes explicitly. An absent digest, a changed
provider schema, a different workflow SHA, or a layout mismatch causes rejection;
it does not silently lower the checks.

## Remote or local input

For a remote artifact, place the tool-returned signed HTTPS URL in a temporary
file with restricted permissions. Pass only that file's path on the command
line. The URL stays in process memory; it is omitted from metadata, receipts,
exceptions, and printed results. The helper does not create or refresh signed
URLs. The caller remains responsible for removing the temporary URL file.

```sh
python receive-hosted-checkpoint.py \
  --pins hosted-pins.json \
  --artifact-json artifact-provider.json \
  --run-json workflow-run.json \
  --url-file /path/to/ephemeral-url-file \
  --output /path/to/new-owned-evidence-directory
```

Use `--zip /path/to/checkpoint-artifact.zip` instead of `--url-file` for an
already available local artifact. The complete outer digest is verified for
both inputs. The output parent must already exist without symlink ancestors;
the output itself must not exist. Linux `renameat2(RENAME_NOREPLACE)` publishes
the verified private staging directory atomically and refuses to replace even
an existing empty directory. On failure, the helper removes only its own staging
directory and leaves the requested output absent.

## Integrity and resource bounds

The first remote pass reads the outer ZIP sequentially and checks its complete
provider SHA256 and byte count. At the same time it retains one SHA256 per
aligned 4 MiB block. Every later range block supplied to `zipfile` must match that
first-pass hash. This binds the bytes subsequently parsed to the complete
verified ZIP even if the remote object changes between requests. HTTP 206,
exact `Content-Range`, exact `Content-Length`, identity encoding, and consistent
ETag values are additional checks. No full ZIP or full decompressed checkpoint
is written locally. The usual network cost is approximately two complete ZIP
reads, plus small repeated boundary blocks.

Before `zipfile` can allocate its central directory, the receiver bounds the
ordinary or ZIP64 end records. The outer archive must contain exactly the two
regular files `checkpoint.tar.gz` and `checkpoint.sha256`. The inner marker must
be the first tar member. Its exact file inventory is validated, and **every tar
member**, including omitted cache/dependency bodies, is streamed through SHA256
verification. Duplicate JSON keys, duplicate archive members, unsafe paths,
links, special files, sparse entries, inventory omissions, incomplete streams,
nonzero trailing tar data, and checksum mismatches are rejected. The complete
gzip payload digest, footer, and CRC are consumed as well.

| Bound | Limit |
| --- | --- |
| Complete outer ZIP | 8 GiB |
| ZIP central directory | 1 MiB and exactly two entries |
| Range cache | One 4 MiB block, plus hashes for all blocks |
| Individual JSON metadata | 64 MiB |
| Tar extended header | 1 MiB |
| Individual regular tar member | 4 GiB |
| Total decompressed tar stream/member bodies | 64 GiB |
| Tar inventory | Fewer than 300,000 inventoried files |
| Retained output, including the final receiver report | 256 MiB by default |

The retained-output budget may be set explicitly with `--max-selected-mib`
(1–2048). A bound failure requires review of the real artifact and available
capacity. It is not a reason to skip inventory verification or retain peer
binary bodies. Metadata is bounded but ordinary JSON parsing still needs memory
for its decoded objects; this helper does not claim constant-memory parsing of
the inventory itself.

## Final versus progress evidence

The default `--mode final` requires provider-reported workflow success and the
complete reported 65-root strict pass. It checks the original plan, source
hashes, compiler identity, flags, all declared output/log bindings, stable
inherited-input status, and absence of planned roots from inherited output
paths. It does not independently establish all import/source provenance or
interpret the mathematical audit transcript.

`--mode progress` can preserve a failed or partial run's useful diagnostics. It
retains the complete original plan and whatever strict metadata and owned
bodies are present. Its receiver report records the actual status and record
count. It cannot produce mathematical acceptance or claim missing roots passed.

Every result states `proof_acceptance: not-performed-independent-review-required`.
Independent source, full actual-gate, audit, axiom, and original-contract review
remain necessary. The complete checkpoint's integrity and a successful compiler
receipt are evidence for that review, not a replacement for it.

## Offline checks

```sh
python -m unittest test_receive_hosted_checkpoint.py -v
```

The suite creates only small temporary synthetic ZIP/tar files and mocked HTTP
responses. It covers the owned subset with the original complete 65-root
records, ordinary and ZIP64 directory records, outer and inner digest failures,
unselected-member corruption, truncation, missing tar end padding, unsafe paths,
duplicate ZIP/tar/JSON entries, tar links, scope shrinkage, no-overwrite behavior,
failed-run progress mode, nonsequential ranges, changed second-pass bytes,
changed ETags, invalid range responses, and signed-URL error redaction. It makes
no network request and compiles no Lean module.
