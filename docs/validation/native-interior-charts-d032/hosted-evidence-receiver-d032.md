# D032 hosted evidence receiver

This receiver verifies and transports compiler evidence for the native interior
chart contribution. Its successful result remains
`evidence-verified-review-required`: it does not change the action's
mathematical status or claim a proof of the whole conjecture.

## Exact producer and integration

The request fixes producer run **48373133683**, attempt **1**, and PR head
**e0c40ba3bd9495f53750c074550e77c5d20307a0** in
`gexahedron/unit-vector-flows-lean`. This is a pull-request producer.
The GitHub run's head is distinct from the integration commit that the compiler
checked. After authenticating the complete provider ZIP digest, the receiver
reads its bounded manifest and verifies the integration commit's actual two
parents. The second parent must be the fixed PR head; the first parent must be
the recorded checked base. The independent checker then verifies the complete
packet, source and control bytes, all nineteen fresh roots and 114 output
companions, original input bindings, and the complete actual-origin audit.

The donor run and artifact metadata are retained independently. A donor remains
dependency acceleration; it cannot substitute for a fresh owned-root receipt.
This receiver does not combine the distinct local old and newer cache contexts.

## Publication and storage

Only after complete verification does the receiver create content-addressed,
unreferenced Git blobs. It creates no trees, commits, refs, pull requests,
blueprint changes or acceptance-status updates. The authorized repository owner
can subsequently review and commit selected exact bytes.

The durable selection includes the original provider ZIP, provider authority
JSON, producer manifest, checker report and command, and the checker's fixed
readable inventory. Complete Audit and scoped compiler/inventory text is kept
as deterministic lossless gzip with original and compressed byte hashes and
verified round trips. No provider job-log endpoint is read or published.

Every selected file has a whole-file hash and an ordered part inventory.
Each blob is at most 8 MiB. The original ZIP is bounded by 136 MiB; total selected
bytes are bounded by 512 MiB and 128 parts. The receiver verifies all selected
bytes and storage limits before the first publication request, checks each
returned Git blob identity, and records partial progress separately from the
final complete receipt.

## Pending and failed runs

If the exact producer is still pending, running, cancelled, or failed, the
receiver saves an availability record containing the provider's actual status
and conclusion, then exits without downloading its proof ZIP and with zero
evidence blobs created. It does not poll. The receiver job can be rerun after
the required successful artifact exists.

Consequently, this success-path receiver does **not** durably archive a failed
producer's compiler packet. A failed producer must be handled separately using
its exact packet and a narrow, authenticated diagnostic, as with the earlier
audit-kind correction.

If the producer succeeded but the independent checker rejects the downloaded
packet, no evidence blobs are published and no acceptance is claimed. The
workflow's diagnostic upload may preserve the downloaded data and partial
checker output, clearly separate from a complete verification receipt.

The availability record, any partial publication progress, and the final
verification receipt have different meanings. Only the complete final receipt
asserts that the selected bytes were verified and all requested unreferenced
blobs were created. Even that receipt retains the requirement for independent
original-contract and mathematical review.

## Local source validation

The transport has a bounded local probe covering duplicate/non-finite JSON,
wrong hosted context, symlinks, output limits, multipart ordering, empty files,
changed bytes, returned blob identities, unsafe ZIP members and actual PR
parentage. These checks use no network and invoke no Lean compiler. They are
source/transport validation, not a result for the hosted proof packet.
