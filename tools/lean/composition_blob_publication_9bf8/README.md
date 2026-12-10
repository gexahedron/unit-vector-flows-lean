# Bounded creation of unreferenced artifact blobs

This separate workflow addresses the stalled large connector request. It only
transports reviewed repository artifacts into immutable Git blobs. Root remains
the sole creator of trees, commits and branch updates. The helper does not grant
Lean, audit, mathematical, merge or blueprint-status acceptance.

The initial configuration is disabled. The checked-in manifest is deliberately
an empty placeholder and cannot pass payload validation. Do not launch it as a
publication job until root supplies and reviews the complete real manifest.

## Exact scope

The producer must be a push to
`codex/composition-publication-9bf8` in
`gexahedron/unit-vector-flows-lean`, using this exact workflow and checkout.
The helper checks its own source/test/workflow hashes, the committed configuration
and manifest bytes, and the pinned existing CI/gate/workflow controls. The latter
pins presently describe source 63059797; review any base change before updating
them. The read-only evidence collector is a separate, unchanged component.

The only GitHub HTTP operations permitted are GET of a 40-hex Git blob and POST
to the fixed same-repository Git-blob endpoint. Redirects are rejected. The token
is passed only to api.github.com and is never logged. No ref, tree or commit
endpoint is available. The workflow has contents:write for these blob creations;
checkout uses persist-credentials:false.

Payload paths are limited to:

- blueprint/milestones.json
- blueprint/atomic/catalogue.json
- blueprint/evidence/complete-source-audit.json
- blueprint/dependency_graph.svg
- blueprint/index.html
- blueprint/atomic/history/homotopy-composition-preglue-9bf8-before.json
- Files under docs/validation/homotopy-composition-preglue-9bf8/

Paths must be ASCII, at most 240 characters, relative and canonical, without
empty, dot, dot-dot or .git components. Lean source suffixes are rejected even
under the documentation prefix. The allowlist excludes functional Lean, tools
and workflow inputs; archived controller text inside the owned documentation
prefix remains ordinary evidence.

## Bundle and manifest recipe

After reviewing the exact final files and their complete byte identities:

1. Construct one USTAR tar archive with Python's tarfile.USTAR_FORMAT.
   Add only regular files, using their exact repository-relative names. Directory,
   link, GNU/PAX extension and other special entries are rejected. Do not use
   tarfile.add recursively; construct TarInfo entries and pass exact file bytes.
   Use zero padding and the ordinary two zero end blocks.
2. Gzip that one tar stream. Record the full compressed byte count and SHA-256.
   Concatenated gzip streams and nonzero data after the tar end marker are rejected.
3. Split the compressed bytes into ordered nonempty pieces of at most 256 KiB.
   Store each piece as a Git blob in this repository. For each piece, record
   index, byte count, SHA-256 and actual Git-blob identity. Verify returned blob
   IDs independently before adding them to the manifest. Smaller pieces are
   permitted within the count/total limits.
4. Fill the manifest's exact file inventory with each path, byte count, SHA-256
   and Git-blob ID. A Git-blob identity is SHA-1 over
   b"blob " + decimal_byte_count + b"\0" + exact_file_bytes.
5. Review the complete manifest, update its SHA-256 in the configuration, confirm
   all source/control pins, and change enabled to true only for the reviewed
   publication operation. Root alone decides when to create the branch/ref that
   triggers this workflow. Actual proof/evidence acceptance stays a separate gate.

Hard limits are 256 chunks; 64 MiB compressed; 128 files; 64 MiB per file;
128 MiB total file bytes; and a 256 KiB manifest. The decompressed tar allowance
adds only bounded header/padding overhead. JSON duplicate keys, duplicate chunk
IDs, duplicate file paths, traversal, links, unlisted/missing members, hash or
size mismatches and budget overruns fail before any POST.

The helper stages files under generated private names, never under archive
paths. It validates every chunk, the complete compressed bundle and every
payload before the first blob creation. It rechecks each staged file before
posting it. A failure during posting can leave verified unreferenced blobs; the
INCOMPLETE/progress receipt retains their exact identities without granting
publication acceptance.

## Output and tests

The workflow uploads only the small receipt directory. result.json contains the
exact path-to-blob map, SHA-256/size identities, reviewed manifest and publisher
pins, and producer identity. Partial results keep INCOMPLETE. The payload bundle,
temporary files and token are never included in the receipt artifact.

The offline tests use tiny synthetic archives, a fake blob client and a mocked
network boundary. They exercise success, corruption at all integrity layers,
path/type/duplicate/membership restrictions, trailing archive data, staged-byte
changes, disabled configuration and forbidden API operations. They do not call
GitHub, compile Lean, copy caches or mutate repository references.
