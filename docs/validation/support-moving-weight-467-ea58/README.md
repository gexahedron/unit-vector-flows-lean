# Local constancy of the installed moving character

This is Quadradot’s argument in [#467](https://github.com/gexahedron/unit-vector-flows-lean/pull/467), with the actual dependent types of the two families and chord paths written out. In the first local build, the guarded axiom query could not resolve the public theorem. The corrected file exposes the original theorem and its private proof of the four boundary conditions to the independent auditor.

The fixed parameter is the ordered pair in the two Hilbert spaces. Time remains free. The argument works on the full native subspace, so restriction to the positive, index-zero locus uses continuous inclusion. The signed class is formed from the native square itself. Both complete paths and both side constraints are read from its stored strip. The moving lower support and fixed upper support admit the compact-image homotopy used in the proof. Thus nearby squares represent the same class relative to the two paths. Evaluation gives the original installed character, with the exact coefficient view at every time. This does not identify a gluing weight or imply exhaustion of the ends.

## Verification

[Checked source](https://github.com/gexahedron/unit-vector-flows-lean/commit/0ba43116a4ef6c3ac44f561b8a20ce957913f188) · [contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/0ba43116a4ef6c3ac44f561b8a20ce957913f188/ci/lean/contributions/moving-fixed-c-carrier-weight-support-ea58.json) · [compiler receipts](checked.json) · [all declarations](audit.txt)

Fresh Mac run `1797173000323441000` checked 2 roots with warnings treated as errors. I verified the owned sources at this commit, direct dependencies, fresh outputs, controller and compiler hashes and 93379 inherited digests. The recursive axiom audit includes 53 declarations, 49 of them private. It found only `propext`, `Quot.sound` and `Classical.choice`. The inputs to this result were reviewed against the original geometric statement above.

The [separate Linux run, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49123215406/attempts/1) was pending at review. No failing owned root or checkpoint was available from that run. Only the local fresh check is asserted here. This supporting proof leaves `continuation-homotopies` open.
