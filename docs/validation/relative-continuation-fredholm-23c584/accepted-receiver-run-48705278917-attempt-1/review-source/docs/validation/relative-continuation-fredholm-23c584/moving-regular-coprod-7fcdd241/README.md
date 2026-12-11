# Selected moving derivative coproduct repair

Source commit: [7fcdd2419e3d3191b25feb76667b518388556a95](https://github.com/gexahedron/unit-vector-flows-lean/commit/7fcdd2419e3d3191b25feb76667b518388556a95).

This is a one-line compiler repair in `MovingRegularAttachment.lean`, based on frozen proof `1c566db1343f5259ceed9ced0279dd3fc16955f5`. The completed producer `48675933871`, attempt 1, left the pointwise identity relating the real-neck restriction and the derivative coproduct unsolved after `simp [ι]`.

The repair replaces that tactic with `rfl` after the existing extensionality step. The pinned continuous-linear-map definitions reduce both sides to the same expression:
`P.stateDerivative q.1 + P.parameterDerivative (inl q.2)`.
The derivative fields themselves remain unchanged. The actual selected reference, section, state and parameter derivatives, fixed Hilbert parameter, and Fredholm evidence are the original values.

The pinned Mathlib constructors and their underlying linear-map definitions are in explicitly exposed public sections; the exact revision, Git blobs, and source locations are recorded in `author-review.json`. No extra import or visibility adjustment is introduced. The complete remote file was re-read and reversing the single line recovers the original file byte for byte. Every public statement and every other proof line is preserved, as are all options and budgets.

**Compilation and fresh/audit acceptance are pending.** The execution host is unavailable, so no local compiler or test was run. The diagnostic attribution comes from the completed decoded GitHub job; original diagnostic ZIP/incremental-file checksum equality remains separately pending. This document does not accept the failed run, change the blueprint, or activate any producer. The separate audit resource failures remain open.
