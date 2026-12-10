# Prospective residual-reader receipt review

**DRAFT: independent design review pending. No actual hosted audit or receipt has been accepted by these scripts.**

This checkpoint preserves two read-only Python reviewers for the three-root residual-reader gate. Python syntax and extraction of the exact audit-source inventory have been checked. Neither script launches Lean, Lake, a compiler, or a cache operation.

The intended run is [48524213011, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48524213011), job 149074551824. Its immutable proof source is `2a7ff96c61da7a23836c93b6dba507154f5fedbf`; its orchestration commit is `3571ea2d62fa0b1fb2a0f9850890101c785cc851`. These identities are fixed in the readable reviewer. At this checkpoint the build is still in progress. No run outcome is inferred from the existence of these files.

## Scope

The audit-record reviewer pins the exact `76ca01da...` audit source and derives its inventory: two implementation owners, seven public theorem types, and two public definition types plus their bodies. Every actual-origin declaration emitted by the audit, including private and generated declarations, remains subject to the unchanged consistency checks. There are no explicit private or structure contracts in this audit. Its `verify(log_text, inv)` implementation is byte-identical to the reviewed ten-owner parser with SHA256 `66737ede0560f75bf3aa87b2f230e43a2616322293bce1d634dadf1099094da2`; only the source-bound inventory extraction and marker prefix are specialized.

The readable reviewer specializes the geometry reviewer with SHA256 `05235aaf51f32abc0d54ecc2ce871942c80c4c601728d375d8c0f512b09af926`. It retains original ZIP rehashing, exact copied-text inventory, canonical paths, source/control pins, compiler/configuration identity, contribution scope, fresh-root flags and output receipts, inherited dependency mappings, stable-input/import receipts, and the requirement that the fresh audit import both freshly compiled owners. It pins the local audit-record reviewer by its full SHA256.

The reviewer needs the original small `residual-reader-readable-1` ZIP, its original artifact API metadata, the original run API metadata, the exact workflow text, and the unmodified extracted text files. It also requires read-only access to a Git repository containing the immutable proof commit. All paths can be supplied explicitly through command-line arguments.

The prospective invocation is:

```bash
python verify-hosted-residual-reader-readable-2a7ff96.py \
  --packet PATH_TO_ORIGINAL_PACKET \
  --git-repo PATH_TO_READ_ONLY_REPOSITORY
```

The full checkpoint archive is unnecessary for this review. The scripts expressly do not claim independent download, rehash, or replay of compiled output/import binaries. Their emitted record-consistency status does not replace independent mathematical review of the actual full rendered theorem types and definition bodies. A successful hosted run, its fresh compiler receipts, independent record review, and mathematical contract review remain separate evidence requirements.

The six frozen covariance implementation sources at parent `5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95` are unchanged.
