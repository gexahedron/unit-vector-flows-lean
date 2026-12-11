# Public validation summaries

This directory publishes source hashes, observed compiler outcomes, the selected exhaustive-audit result and limits of acceptance. It intentionally excludes runner environment, absolute runtime paths, workflow setup and authentication-permission metadata. Automatic publication review rejected a raw GitHub Actions log upload; the complete original evidence remains in the workspace and at the original linked CI runs. No raw log is embedded in an archive in this public packet.

- [Eight-root hosted result](hosted-eight-roots.json) and [selected audit output](hosted-eight-audit-excerpt.txt): [run 48352296043](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48352296043), actual checked merge `93b58d22d318874db2b5f31f0f68dcb401e8adef`, source `bb021c49785c5666027b1675ad60deb9ff882394`. All eight source roots and the strengthened audit passed.
- [Native diagonal local outcome](native-one-diagonal-local.json): implementation failed without a Lean diagnostic; audit blocked. [Hosted run 48396894754](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48396894754) is separate.
- [Compact weight local outcome](compact-weight-local.json): the first existing dependency did not complete; the parent attempt was interrupted after approximately twenty minutes without progress. Neither owned root was reached. [Hosted run 48398325962](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48398325962) is separate.

A source review or a qualified dependency is not a successful fresh check of a new root. The full 2.17 GB hosted binary checkpoint was not downloaded and independently rehashed. The summary records its advertised hashes without claiming reconstructed receipt acceptance.
