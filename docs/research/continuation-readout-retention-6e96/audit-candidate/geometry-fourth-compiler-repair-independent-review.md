# Independent review of the fourth geometry compiler repair

**Result: PASS for the exact bounded source repair and its intended contracts. No successful compiler or fresh-audit result is claimed for the repaired source.**

## Immutable source and actual diagnostic

Reviewed [54391f0cd10e49da654ccb85985288fc22d0f092](https://github.com/gexahedron/unit-vector-flows-lean/commit/54391f0cd10e49da654ccb85985288fc22d0f092), tree `1bc406f9b1cf54caf2c29cdfcad20b1d1ab8d6c0`, direct parent `c38d73c2da31348b3e3bc2646d3972d9ec6c4ca7`. The checkpoint adds only five research files beneath `docs/research/continuation-readout-retention-6e96/geometry-fourth-compiler-repair-candidate/`; it does not itself activate production or a workflow.

| Logical owner suffix | SHA256 | UTF-8 bytes | LF lines |
| --- | --- | ---: | ---: |
| NativeSelectedContinuationReadoutGeometry | `301171a15a4c4636a5de6a2a760f764d7594961ad03bc12730ac7cf5785e420a` | 13,287 | 256 |
| NativeSelectedContinuationRegularityReadoutCompact | `9df543c3dd2ca3e4bad4eef71ec4c26c2584df18fdff9067a5d629bb4b30dede` | 11,096 | 208 |
| NativeSelectedContinuationReadoutFrameChange | `e28e5f4ade9a9c9485124ee2fd66dd9d98f9ef7c97b562a5d969fa6e6535b826` | 10,972 | 213 |

I fetched every candidate byte and compared it to the corresponding immutable c38 production source. I also independently fetched the complete original log for [run 48599480677, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48599480677), job 149341383249: 174,534 UTF-8 bytes, SHA256 `2baf9bdb47ce857a073663dbe71258572c1f5a283b8e292230e7a76a28177456`. That run used source c38 and orchestration `728f319b6164411f895ce01a11cf1d2fb402cb87`. It failed incrementally before fresh replay or an audit acceptance.

## Exact changes and contract effects

Geometry adds exactly six scoped `omit [FiniteDimensional ℝ A] in` commands. Five match the original compiler warnings for feature_smooth, coordinate_smooth, feature_firstJet_bound, exists_compact_domain and readout_of_state.

The sixth applies to readout_firstJet_bound. This is a direct static dependency repair, not an observed warning in the failed run. Its unchanged body takes the retained physical first-jet bound, rewrites the derivative with readout_of_state, and returns that bound. After the latter's unused class is removed, there is no remaining finite-dimensional-A dependency in this proof.

The omits are limited to their own declarations and precede each declaration's documentation where present. They strengthen those class telescopes; they do not disable a linter or alter a proposition, structure field, proof body, original C/x, physical map, tube radius or weight.

Compact replaces exactly `simpa only [fiberDerivative] using hQ.unique hT` with `exact hQ.unique hT`. The actual diagnostic rejected the attempted simplifier unfolding of fiberDerivative's unexposed body. The pinned `hasFDerivAt_fiberDerivative` API already supplies that exact fibreDerivative as the derivative in its conclusion, so derivative uniqueness gives the required equality directly. I read that API in `CompactFiberDerivative.lean`, blob `6d8ea24eef4b77515581e48c875278e8e5e57630`. The original common chart witness, all original constructor inputs, the original radius and the injectivity argument remain unchanged.

FrameChange qualifies exactly six bare closedStrip occurrences as Floer.closedStrip: four theorem-domain annotations and the two local boundary membership facts. The original diagnostics demanded this precise domain in the readout/frame helper applications, the completed value subtype and the two boundary facts. The existing frame identities, inverse calculation, same represented-map hypothesis and lower/upper tangent-plane conclusions remain unchanged. This is an explicit correction of domain resolution, not a claim that every textual theorem header is identical.

## Mechanical preservation and limits

Removing precisely those six new omit lines reproduces every original Geometry byte. Restoring the single Compact line reproduces every original Compact byte. Reversing the six explicit domain qualifications reproduces every original FrameChange byte. No other source differences occur.

Imports, declaration bodies other than the one Compact proof line, compiler budgets, retained structures, the other eight roots, manifest, audit and build controllers are untouched by this repair checkpoint. There is no new assumption of a norm bound, frame identity, trace compatibility or inverse conclusion.

The original run compiled RelativeStateDerivative and RegularityReadoutMoving, but those are incremental observations only. This review does not infer fresh acceptance for any root, assert that no later elaboration errors remain, or replace the eventual full actual-origin audit and rendered-contract review. The full breaking sliced-inverse action remains Open.
