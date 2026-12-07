# Independent compatibility of the final main refresh

## Verdict

**Compatible.** Incoming main `bfaa32ec6f260007168c25459c249ce1e0c5a4cf` preserves the accepted proof at
`ef9e339665dee67d3ce70daf437f0691c383873d`. This is a separate, bounded compatibility record. The immutable
executable acceptance index and certificate are unchanged. No Lean compilation
or repeated packet verification was performed.

## Source and input compatibility

The diff from previous graph baseline `b9b96bdc63f64dcdb6f74a7b007403a07d609c1c` contains exactly **43
blueprint/evidence/documentation paths** and **zero Lean, compiler/package
configuration, common-driver, or contribution-manifest changes**. All **2,880
inherited project source blobs** agree with the accepted proof and both main
baselines. All **13 owned source hashes**, both contribution manifests, and
the actual current configuration/driver bytes match the accepted proof.

The current working-tree Lean diff from the proof consists only of the same
nine additions already accepted during the preceding main integration. All
nine are outside the compiled closure; no existing Lean source changed.

## Original contracts and upstream status

Both endpoint action statements and their ordered `needs` arrays match the
original action snapshot exactly in the proof publication, previous main,
incoming main, and refreshed working catalogue. The two current endpoint
statuses are Conditional, as authorized by their separate accepted reviews.

The upstream `cylindrical-continuation-energy--fixed-boundary-collar` remains
**Open**, with unchanged statement and ordered needs. Its entire current
catalogue record exactly equals incoming main, retaining the new source and
evidence references. Every other catalogue node outside the two endpoint
actions also equals incoming main exactly.

All incoming catalogue source-evidence records are retained. The
**38 collar evidence paths** changed by this main advance have the exact
incoming Git blobs in the integration index and no working-tree diff. All
nonempty added coordination lines, including the peer claim, remain present.
The detailed JSON preserves their paths, blob identifiers, and added lines.

## Preserved acceptance

The accepted executable index still has SHA256
`b1b7826cce49a03e92c4dc3abac34192d4e62a042e1ed76e0c9aded55b68c08c`
and is byte-identical to the independently accepted original copy. The packet
is carried forward under its already verified index and payload hashes; this
refresh does not modify or re-accept its bytes.

The observed integration HEAD was `6a62d5878b0f3bb535b51187d32263180453870f`; the
refreshed catalogue and coordination checks concern the current working tree.
This record does not invent a final publication commit. It establishes that
the accepted proof and unchanged original contracts remain valid when the
latest main evidence and peer coordination records are retained.
