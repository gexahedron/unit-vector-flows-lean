# Independent original-contract source review

Reviewer: independent subagent `/root/claims_audit`, which authored none of the six mathematical implementation modules in this snapshot. Action: `continuation-maps--breaking-local-fullness`, claim #202.

## Decision and limits

**PASS at mathematical source level for the six exact source hashes below.** The implementation proves the original local-fullness deduction from its unchanged five prerequisites. It constructs the actual real coordinates from the retained native zero atlas and the same represented state derivative; it does not assume a real chart, local fullness, or local constancy of an unrelated index.

This review is not compiler or artifact acceptance. Fresh strict owned-root compilation, exhaustive actual-origin/type/recursive-axiom audit, independent executable-evidence review, and final source/integration comparison remain separate gates. The companion JSON preserves the exact original action and its prerequisites. Source changes after these hashes require review of their diff.

After all gates pass, the appropriate action status is **Conditional**, retaining the original five prerequisites. In particular this contribution does not close the coherent-correction, continuity, injectivity, or recovered-index producer. The existing recovered-index work must still attach index one to the original retained native witness, rather than only to an unrelated recentered coefficient chart.

## Original mathematical requirement

For the same supplied coherent correction family and every allowed breaking, retain its continuation datum, selected parameter, positive weight, full endpoint paths, moving tracks, frames, phase and literal recovered maps. Beyond the injectivity threshold, every open interval around a neck must have image containing a neighbourhood in the native index-one fibre. Thresholds may increase; the selected maps and states cannot change.

The five unchanged predecessors are:

- `continuation-maps--breaking-injectivity`;
- `continuation-maps--breaking-native-continuity`;
- `continuation-maps--breaking-recovered-index-one`;
- `continuation-analysis--native-local-zeros`;
- `continuation-regularity`.

The manuscript explains that continuation chain-map identities use index-one strips, and that breaking/gluing supplies their finite boundary identities. The relevant text is in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, in the Floer-theory and fixed-index-energy discussion and the moving-boundary comparison conclusion. This contribution supplies a local interior step of that argument. It does not assert compactness, boundary convergence, collar coverage, finite counts, or the final chain-map identity. No manuscript amendment is required for this deduction.

## Proof and preservation checks

`FixedParameter.lean` restricts the existing parameter-preserving joint zero homeomorphism to a caller-supplied fixed parameter. The source is the corresponding open part of the actual fixed-section zero set. The target is the corresponding open part of the full native solution-map carrier. The forward readout remains the original tube map. There is no translation quotient and no restriction to a selected compact collection of solutions.

`RealCoordinate.lean` works at an arbitrary represented state `x` of the same retained chart `C`. Fredholmness, surjectivity and index one all concern the identical operator `fderiv` of `C.sectionMap` in its state argument at `(x,a)`. The kernel dimension is derived from surjectivity and index one. The accepted complemented-kernel implicit-function theorem constructs a real coordinate on that actual zero set. Composition with the fixed-parameter native chart gives a real coordinate on the full native solution carrier. A topological homeomorphism is not used to identify independent linearized operators.

`Curve.lean` retains all clauses of the accepted `ContinuationClassLocalConstancy.Consumer.HasRetainedIndexOneWitness`. Its `HasRetainedIndexOneMap` is the same formula after the literal substitution of the native map for `u.map`: the chart, represented state, original domain/core, zero, literal map, Fredholm derivative, comparison with the same centre derivative, surjectivity, and index-one equation are all present. This expanded-definition comparison is source review; it makes no claim that an optional legacy-consumer adapter has compiled. The ray is first shown open in the full native carrier, then restricted to its original index-one subspace. This restriction needs only that the same curve lies in the subspace, and introduces no global index constancy hypothesis.

`NativeTopology.lean` supplies the exact topology bridge: native strips are determined by their full compactified maps, their original topology is induced by this map, and their map readout is a homeomorphism onto the full native map carrier. It restricts to any predicate on that same carrier, including the retained index-one predicate. The topology formula is identical to the accepted `ContinuationClassLocalConstancy.Topology.nativeTopology`.

`Recovery.lean` fixes the original framed family `T`, the supplied state function `x`, and the native recovery `u` together with their literal map identity before proving the result. A later threshold only restricts the existing functions. The concluding neighbourhood is explicitly the set of original `T.frames` tube maps of the same `x`. The proof does not choose another correction family or require the original correction norm to be smaller. The interval conclusion is valid at every interior neck; no claim is made at the finite ray endpoint.

`Paper.lean` instantiates the universal full-fibre deduction on the existing nine `PaperContinuation` constructors. Their data agree with the corresponding definitions of `PaperFamilyRegular`:

| Constructor | Retained endpoints and boundary data |
| --- | --- |
| `ordinary` | Supplied ordinary families, arbitrary stage including the empty stage, graph vertex brane and original stage brane. |
| `compactPhysical` | Original physical datum and full original trace-end chords. |
| `compactFinal` | Original final datum and its Hamiltonian-moved lower brane. |
| `ordinaryToIncoming` | Original ordinary output and physical incoming input; same fixed upper support. |
| `incomingToOrdinary` | Reverse direction with the same complete endpoint paths. |
| `selectedCompact` | Independent original `pminus` and `pplus` are retained; they are not identified. |
| `ordinaryToSelectedIncoming` | Original ordinary output and the supplied selected incoming compact member. |
| `selectedIncomingToOrdinary` | Reverse direction with that same selected incoming member. |
| `selectedMoving` | Supplied retained cylindrical datum, original lower moving track, original upper brane, full chords at the appropriate ends, and arbitrary `forward : Bool`. |

The universal ray result is stronger than a single chosen coherent-family application. Together with the literal-map specialization in `Recovery.lean`, it proves the original same-family implication without constructing an upstream family. A chart or an arbitrary different native curve is not substituted for the supplied recoveries.

## Exact reviewed implementation snapshot

| Source | SHA256 |
| --- | --- |
| `Curve.lean` | `193491b089d0d996b8f41487a74b4bd5a87eb0dc7c460c2ecd89b8f6c8ae94dd` |
| `FixedParameter.lean` | `a7c6fd1ed4f4bbe94f51eb858fd4baa2a96dfcf7b5341eaf2b8980c42b818a82` |
| `NativeTopology.lean` | `2294639724b39f7b7b25e37c9515fdd7ce0511ae67a48e5959075bf603cad16f` |
| `Paper.lean` | `abbecc2728e43763bcf878e1d025069d523fb7417fe17c8708706e7a0ff5d6c4` |
| `RealCoordinate.lean` | `16e0785c8b4ecfd0d7a832becb377bb8430a4499ff333bc0ab6f3f30b7ba4a32` |
| `Recovery.lean` | `44719c4c61d26bed863138721f0d2a97c6257d1bcbe646ecbe5ea60250010b82` |

Reference hashes and the complete original action record are preserved in `independent-contract-review.json`. No mathematical implementation source, paper, blueprint statement, prerequisite, status or frozen layout was modified by this reviewer.
