# Identity regularity cache transport (aa863)

This draft helper PR must never be merged. It changes no mathematical sources,
blueprint records, common build drivers, peer branches, or existing workflows.
Its sole purpose is to transfer already compiled dependencies to the isolated
identity-regularity workspace while direct multi-gigabyte artifact download is
unavailable through the connected artifact API.

The exporter authenticates successful main run `48301018681`, its exact artifact
`16283546905`, the outer ZIP and inner checkpoint, the original checkpoint
producer, official Lean 4.36.0 compiler, Linux x86-64 ABI, and configuration hashes.
The unchanged common `local_ci.py restore` checks the complete checkpoint before
native Lake uses it. No token is stored in the repository or exported artifacts.

At source `99ae00ecf6872b896f9d9d12d65937608ecb4f66`, native Lake probes the
existing HamiltonianImageContinuationWeightedChain dependency root with `--no-build`. A missing cache entry is
reported; project source is never compiled by this helper. Only exact donor
mappings and complete output tuples identified by the resulting native traces
are transported. Every selected byte is rechecked against the donor inventory.

Output chunks are bounded below 50 MiB, and total native bytes below 6.5 GiB.
When space is exhausted, complete project/TauCeti mappings take priority and
omitted mappings are recorded. Native compiler recipe validation still governs
whether a later consumer can use an entry. Current source, inherited input
lineage, fresh implementation/audit compilation, and independent mathematical
review remain mandatory. A successful transport job makes no proof-acceptance
or blueprint-status claim.

The metadata artifact preserves the original donor marker, authenticated donor
receipt, current source hashes, admitted and omitted mappings, native probe log,
and every part checksum. Consumers must authenticate the helper run and artifact
metadata, verify the exported checksums and safe member paths, and restore the
result through the common build/cache tooling. Partial transport must not be
reported as a complete dependency baseline.

Revision 2 narrows transport to the 449-project-module smallest dependency.
The unique aa863 concurrency group may cancel its own superseded helper run;
it never selects or cancels another agent's workflow run. Direct public transport
of this donor has independently matched its recorded GitHub ZIP SHA256.

## Guarded exact-source compiler fallback

Revision 4 checks out proof PR #205 at the exact immutable commit `99ae00ecf6872b896f9d9d12d65937608ecb4f66`. A separate helper verifies all twenty owned source Git blobs, the nineteen-root contribution manifest plus exhaustive Audit, and their explicit import boundary. It uses native Lake `--no-build --wfail` to restore and verify every non-owned imported parent before invoking the unchanged `tools/lean/local_ci.py` driver. If the full boundary is available, the common driver performs `build --fresh` for all nineteen implementation roots and Audit. If only the three IdentityNative parents are cache-satisfied, it permits only IdentityNative incremental compiler feedback. If neither cache guard succeeds, no owned source compilation starts. It does not cold-build an absent project dependency.

The distinct proof-evidence artifact records the exact source, configuration, commands, cache probes, compiler receipts and complete logs. Partial incremental feedback is never full-action acceptance. A complete fresh compiler result still requires independent audit and mathematical review. Cache artifacts upload even if a guarded compiler check fails, and a final workflow step exposes that compiler failure. This helper remains verification-only and must never merge.
