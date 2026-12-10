# Independent source review of the hosted geometry evidence verifier

**Result: PASS for the bounded verifier design and immutable pin checks.**
This is not a passing review of the initial hosted build and is not a
mathematical audit of any fresh transcript.

The reviewed verifier is
`verify-hosted-readout-geometry-readable-2eef.py`, 16,001 UTF-8 bytes,
SHA-256 `4afd521295b2e4be28fe78dfb2e1bb9739c0a476c8cc7b7bb9968150a406744b`.
It targets proof source `2eef71941f43a71bb70310dc7609e95ff9e8cac7`,
orchestration `cd27057b6e64ab7b632ed7057a612cb6a896adb6`,
and [run 48519516565, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48519516565).

## Independent checks performed

I read the full verifier and independently checked all eleven source pins and
all seven controller/configuration pins against immutable Git objects at
`2eef7194`. They match. The reviewed workflow bytes match SHA-256
`3e00e4e405dcc61aec5bca3c7fd616c4837b45c4ef74ea00d5899ce33551718f`.
The separately reviewed audit-record parser matches SHA-256
`66737ede0560f75bf3aa87b2f230e43a2616322293bce1d634dadf1099094da2`.
The original `run-api.json` filename required by the verifier exists in the
collected producer metadata.

The verifier binds the original readable ZIP and every copied text member to
their recorded digest and size, rejects duplicate/noncanonical or symlink ZIP
members, and checks the exact producer, repository, event, attempt, workflow,
source and contribution scope. Immutable source/control pins are checked
separately from the original copied-file hashes.

Acceptance requires exactly eleven passing fresh-root records, stable inputs,
the pinned official compiler identity, the exact fresh compiler command and
memory budget, required native output receipts, and each complete fresh log.
The inherited namespace cannot contain an owned root. Canonical paths bind
inherited files to the original parent-output namespace. Imported hashes must
agree across roots and with inherited or freshly produced output receipts.
The audit must import the fresh `.olean` of all ten owned implementation
modules. The fixed audit parser then reconciles the actual full contract
records, origin scan, fingerprints, counts and standard-three-axiom results.

I found no concrete source-scope or path-binding flaw in this specialization.
The verifier accurately limits its conclusion to readable receipt and
audit-record consistency: it does not independently rehash or replay the
hosted compiled binaries. A separate mathematical reading of the actual
rendered theorem types and definition bodies remains required.

## Actual status of the initial targeted run

The initial `48519516565/1` run failed incrementally. I independently read
its original collected summary: status `failed`, exit code `1`, proof
source `2eef7194`. No `strict-results.json` and no fresh package-audit log
were present.

The original incremental log has SHA-256
`978fa3e2a54abdf74c58e831bc41f7cdf611acf8470e3ac1490fa4b306716713`.
It reports the relative-state zero simplification mismatch and the geometry
module's unknown `HilbertParameters` name, followed by downstream elaboration
errors. This failed run therefore provides no fresh-root or mathematical
audit acceptance. The verifier-design PASS above must not be read as a PASS
for that build.

Any later verifier revision with different proof-source, producer or workflow
pins must be bound to its own exact bytes and receipts. No Lean/Lake process,
cache mutation, proof edit, workflow change or artifact replay was performed
for this review.
