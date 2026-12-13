# Measured index one on the isolated compact quotient

This extends [Quadradot’s original argument](https://github.com/gexahedron/unit-vector-flows-lean/pull/490). The initial elaboration failed in the converse direction at the projection of the product homeomorphism and at the topology of the nonstationary subtype. The correction takes the first projection before applying product extensionality and identifies the induced topology of the actual subtype directly. It preserves the three public signatures and the original exhaustive auditor.

At the identity end of a chosen compact round trip the equation is autonomous. The fixed-parameter chart reads the nearby solutions in the original fibre at time zero. Surjectivity and measured index one give a one-dimensional chart. The nonconstant translation orbit occupies an open neighborhood there, which gives openness of the singleton in the quotient. Conversely, openness of that singleton forces all sufficiently close nonstationary solutions to be translates. The two distinct probes of the given strip keep nearby solutions nonstationary. The resulting local embedding of the kernel chart into the translation line bounds its dimension by one. Translation supplies the lower bound. The measured index is read back on the same square class and full chords.

The equivalence retains the quotient point itself. A representative is an existential witness, so the count still runs over quotient points exactly once. The result uses the supplied end and identity regularity at this base. Application to the other endpoints, finiteness of the counts and the boundary count require additional arguments.

## Verification

[Checked source](https://github.com/gexahedron/unit-vector-flows-lean/commit/11e34d27fcdb01a51e16e3efa4d82c7e291dc7d7) · [contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/11e34d27fcdb01a51e16e3efa4d82c7e291dc7d7/ci/lean/contributions/original-compact-measured-orbit-support.json) · [compiler receipts](checked.json) · [all declarations](audit.txt)

Fresh Mac run `1797191890377202000` checked 3 roots with warnings treated as errors. I verified the owned sources at this commit, direct dependencies, fresh outputs, controller and compiler hashes and 100973 inherited digests. The recursive axiom audit includes 23 declarations, 17 of them private. It found only `propext`, `Quot.sound` and `Classical.choice`. The inputs to this result were reviewed against the original geometric statement above.

The [separate Linux run, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49156576543/attempts/1) is pending at review. There is no failed owned root or checkpoint to report from that run. This supporting proof leaves `compact-comparisons--based-homotopy-identities` open.
