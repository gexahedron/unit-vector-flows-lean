# Independent review of the hosted checkpoint receiver

## Decision and exact inputs

**PASS for the receiver's source, ownership scope and offline transport tests.**
This accepts the reviewed preparation mechanism at source level; its real
provider inputs still need to be pinned and checked. It is not review of an actual
download, compiler run, audit transcript, mathematical result or integration.
No hosted artifact was fetched or exported in this review.

| Reviewed file | SHA-256 |
| --- | --- |
| `receive-hosted-checkpoint.py` | `6650a7173ae8ba6602030ad5fb9b0eb9a03d5d9060805749783ca1ab8a444572` |
| `test_receive_hosted_checkpoint.py` | `7ce967cbeccbecb09aa53bfc8022714cf8a77f2f10a61c5c99d3274bc9743b30` |
| `hosted-receiver.md` | `35cd05c8f6a97df49576f003e1ff333cca100c9cd5ccee38c62f4ab076edb83e` |

The reviewer read the implementation and tests, compared the expected archive
and control schemas with the unchanged repository `ci.py`, and independently
executed the nine offline test methods. All passed in 1.249 seconds. These tests
use small synthetic files and mocked HTTP responses; they compile no Lean and
make no network request.

## Binding repeated reads to the verified ZIP

The receiver first reads the entire declared ZIP range sequentially, checks its
provider-supplied size and SHA-256, and records a SHA-256 for each aligned 4 MiB
block. Before a later random-access block can supply any byte to the ZIP parser,
the receiver reads that entire block, checks its exact length, and compares its
SHA-256 with the corresponding first-pass digest. Thus matching length and
`Content-Range` alone cannot admit altered second-pass content. The mocked test
changes those later bytes while leaving the ETag unchanged and is rejected.

HTTP 206, exact range and length headers, identity encoding, and consistent
ETag/If-Match behavior add checks. They do not replace the block-hash binding.
The signed URL is read from a separate input file and is not written to the
receipt. Request, stream and malformed-URL errors are redacted.

## Complete archive verification and limited export

The source bounds the central-directory allocation before opening the ZIP,
including ZIP64 handling. It requires the two standard regular members and
rejects ZIP filename normalization involving NUL. The inner gzip digest and
footer are consumed completely. Every tar member, including every omitted
dependency/cache body, is checked against the archive's complete inventory.
Paths, duplicates, links, sparse/special entries, missing members, member size,
total size and tar end padding are checked.

The review requested and verified post-PAX checks on the effective entry size
and link name, since an extended header can change values after an ordinary
header has been processed. Separate malformed PAX size and link-path fixtures
now exercise those checks.

The expected hosted plan is preserved as **65 roots**. The complete original
plan, summary, strict result file and inherited-input metadata are copied
unchanged. The retained compiler bodies are limited to the eight owned module
logs and 48 owned output facets. Neither a dependency namespace nor a peer raw
archive is copied. A new private staging directory is renamed with Linux's
atomic no-replace operation, so even an existing empty destination cannot be
overwritten. Failed verification removes only that staging directory.

The metadata parser has a 64 MiB input limit and still uses ordinary JSON
decoding. The review does not describe it as constant-memory or guarantee that
any artifact up to every upper bound will fit under current shared memory
pressure. Actual artifact sizes and available capacity must be assessed before
use, with no relaxation of verification checks.

## Scope, failure and progress reporting

Final mode requires the provider to report workflow success and the standard
gate to report all 65 roots passed with stable inputs and complete expected
output/log bindings. It keeps the provider head and actual checked integration
commit distinct. The expected source map and identity come from a separately
reviewed pin file, not from the archive being accepted.

Progress mode can retain an incomplete run, but does not assert a final pass.
The reviewer requested and verified separate counters for the intended
eight-module ownership scope, actually exported module evidence, complete
module evidence, logs and facets. The partial fixture has intended scope eight
and actual exported count zero; it is not reported as eight completed roots.

The offline suite covers 15 malformed archive cases, five mocked transport
failure modes, ordinary/ZIP64 valid inputs, complete 65-root metadata
preservation, owned-only bodies, nonsequential range reads, no replacement of
existing output, JSON duplicate keys, unsafe names and URL redaction.

Every successful receiver result still states that proof acceptance has not
been performed. The receiver does not establish the entire import/source
provenance chain, interpret the actual elaborated types or recursive-axiom
audit, establish the original same-family mathematical contract, authorize
upstream integration, or promote the blueprint status. Those remain separate
review steps on the real source-bound compiler evidence.

## Independent check of the static source/identity candidate

The later `static-inputs.json` candidate has SHA-256
`bdb9c1adadb88adcb688e6b16e8e3b6eac3dcb3e633b676030b0ac689284f5de`.
The reviewer independently rehashed the actual local bytes of all 65 sources
(eight owned and 57 upstream) as both SHA-256 and Git blobs. Each matches the
candidate, the previously reviewed source inventory and the immutable
validation Git tree. There were no mismatches.

The reviewer also independently obtained the actual Lean and Lake version
strings, rehashed the official Lean executable and all three repository
configuration files, and compared the complete standard `ci.py identity`
value. It matches the candidate and yields ABI key
`46bc52e7df9951794fac271d46a5013a`.

The candidate deliberately has no receiver schema, artifact ID, ZIP digest or
size, final provider-metadata hashes, or workflow SHA. It therefore cannot be
used as a runnable final receiver pin set. Those fields still require the
actual provider artifact/run and independently checked execution identity.
This static verification does not assert that the queued hosted run passed.
