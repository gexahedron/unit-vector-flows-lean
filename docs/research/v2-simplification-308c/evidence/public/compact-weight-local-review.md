# Review of the normalized compact-weight local outcome

## Decision

The public [compact-weight-local.json](compact-weight-local.json) accurately reports the interrupted local attempt and does not claim compiler acceptance. The reviewed JSON SHA256 is:

`08a4cf7011da0181627039ac07126da788bf375a9eba7ab22b7c8705bd24574c`

All fourteen fields retained from the underlying interruption summary were compared exactly, including their nested module lists and raw receipt observation. No retained field differed. The public file contains no internal runtime paths, process environment, session identifier, or full operational log. This review does not publish the private raw archive.

## Outcome preserved

Only the existing dependency `JainFirst.Pairwise.HamiltonianImageContinuationWeights` was reached. Its raw receipt records exit code `247`, elapsed time `1206.866208076477` seconds, stable inputs, an empty-log hash, and no outputs. The parent attempt was deliberately interrupted and ended with exit code `130`.

The raw receipt's `failed` status is preserved as an observation of that process. The accompanying interpretation correctly avoids converting it into a Lean source diagnostic or assigning a definite operating-system kill cause.

The six other existing dependencies were not reached. Neither owned root was reached, including the exhaustive audit. All nine fresh output modules were absent. All 10642 bound files matched after interruption. Input stability establishes that the prepared inputs did not change; it does not establish that the unchecked source compiled.

## Publication metadata

The added record kind, publication scope, packet digest and hosted-run reference are clearly separate from the retained local outcome. The `source_commit` field identifies [publication commit c99fab0c7ac2a21653b6554b9134e0090fd8e96f](https://github.com/gexahedron/unit-vector-flows-lean/commit/c99fab0c7ac2a21653b6554b9134e0090fd8e96f). Both owned files at that commit were compared byte for byte with the reviewed implementation and audit:

| Artifact | SHA256 |
| --- | --- |
| Implementation | `8977920b55602c2d97de16f4b59f68dca6ea20da6b842e2905989423a402faf9` |
| Audit | `f8f444c175c28bd825060a54286c6b685818a78ae200566500aeefd9e7265c34` |

The local preparation baseline was main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`, with those exact additional source contents. Therefore the publication commit is a content reference, not a claim that the local attempt's checkout had that commit as its HEAD.

The packet digest matches the retained archive checksum. It identifies the underlying packet without exposing its contents. [Hosted run 48398325962](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48398325962) is a separate validation attempt. This review does not assess or certify its result.

The faithful acceptance state for this local artifact remains **none: no owned module or audit checked**.
