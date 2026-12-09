# Original continuation breaking limit uniqueness

Action: `continuation-maps--breaking-limit-uniqueness`  
Claim: https://github.com/gexahedron/unit-vector-flows-lean/issues/184  
Pull request: https://github.com/gexahedron/unit-vector-flows-lean/pull/186

## Current validation status

All seven implementation modules compile in preserved serialized progress checks.
These checks are provisional: the final fresh common gate and actual exhaustive
Audit have not yet been accepted. The blueprint action remains **Open**, and the
pull request remains draft.

The immutable mathematical source is `2cd931f3f5cf256e56f3fa093a56f978fc2cfd40`.
The reviewed hosted validation runs at controller
`622ffe1a0541f0d5fb7c3465ed889aee8a64e176`, whose tree equals its first parent,
that exact proof commit:

https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48425471339

Later proof-branch commits preserve readable progress and integrate peer main
`85955ce94fe9b1d76f637cc34a1f1a47f97a4cd2`. Independent comparison establishes
that this integration changes none of the 182 project source files in the
owned/import closure or the nine protected build inputs. The integration is
`4446683ecd8aa231577fd2b5d234477322258374`.

## Mathematical statement

For one supplied continuation datum and both complete outer chords, a sequence
has at most one limit in the disjoint union of the native continuation fibre and
the two allowed broken carriers. The proof covers all nine ordered cases.

The central continuation component is kept literally equal, with its complete
middle chord. It may be stationary and have zero energy. Only the autonomous,
nonstationary end is identified in the original translation quotient.
Interior convergence uses convergence of the native compactified maps, with no
extra interior energy-convergence assumption. Broken convergence uses the
original closed-strip smooth readings and convergence of the full physical
energy to the sum of the two limiting energies.

`native_limit_unique` proves this statement for all native strips. Its
`native_indexOne_limit_unique` restriction retains the caller's original index.
`admissibleFamily_native_limit_unique` and
`admissibleFamily_indexOne_limit_unique` use the exact end collars of the same
supplied admissible family at the same parameter, with the original boundary
tracks and supports. The nine required paper-family instances were independently
read back against their stored family fields. No new family, datum, index,
representative or subsequence is selected by these consumers.

The proof does not construct convergent subsequences or establish compactness,
regularity, gluing or a finite count. The original two prerequisites remain:

- `continuation-maps--index-one-broken-convergence`
- `continuation-maps--unbroken-limit-convergence`

Both prerequisites are currently Open. After the final proof and audit are
accepted, the unchanged blueprint validator requires **Conditional** publication
with those original dependencies retained. A Formalized status would also
assert completion of those incoming construction obligations.

## Validation and provenance

The implementation roots are Convergence, Central, EndAccounting,
EndComparison, Density, Native and Paper. The Audit requires all seven actual
implementation origins, including every private/generated declaration, 44
required public heads, complete public types and ten definition bodies.
Recursive axiom dependencies must lie among `propext`, `Classical.choice` and
`Quot.sound`; new axioms, unsafe declarations and partial declarations are
rejected.

The first hosted run, 48414911369/1, recorded ordinary compiler errors in the
original Convergence and EndAccounting sources. The errors were repaired, and
those modules plus all remaining implementation roots now have successful
progress checks. The local Audit attempt was killed by signal 9 after 258.73
seconds, with an empty log and no output facets. That is a failed attempt with
no mathematical acceptance; the cause was not established by the diagnostic.

The complete readable recovery selection is
`restart-text-1796856737622873427/`, with independent review in
`restart-reviews/text-progress-review.json`. Its manifest is SHA256
`023ed9a34d5d2df5eba4d3a3d50c3b7b0facd1e88c3e9b66417bb7618078d52d`.
It preserves sources, original logs/receipts, method snapshots, inventories and
reviews without compiled binaries, compressed archives or encoded payloads.
An automatic approval review stopped an earlier opaque binary upload; no
partial archive tree was committed. Original hosted artifacts are recorded
separately by their provider run/artifact IDs and digests.

The earlier unpublished local diagnostic packet was lost in the workspace
restart. It has not been reconstructed or treated as verified evidence. The
current recovery records are new original runs and retain their actual source
and input hashes, independently of the older checkout HEAD.

No peer proof or manuscript change is required by the current mathematical
review. Final executable-evidence acceptance and the target-only blueprint
publication are still pending.
