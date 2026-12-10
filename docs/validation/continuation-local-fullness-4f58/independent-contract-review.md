# Independent original-contract source review

Reviewer: independent subagent `/root/claims_audit`, which authored none of the seven mathematical implementation modules in this snapshot. Action: `continuation-maps--breaking-local-fullness`, claim #202.

## Decision and limits

**PASS at mathematical source level for the seven exact source hashes below.** The implementation proves the original local-fullness deduction from its unchanged five prerequisites. It constructs the actual real coordinates from the retained native zero atlas and the same represented state derivative; it does not assume a real chart, local fullness, or local constancy of an unrelated index.

This review is not compiler or artifact acceptance. Fresh strict owned-root compilation, exhaustive actual-origin/type/recursive-axiom audit, independent executable-evidence review, and final source/integration comparison remain separate gates. The companion JSON preserves the exact original action and its prerequisites. Source changes after these hashes require review of their diff.

After all gates pass, the appropriate action status is **Conditional**, retaining the original five prerequisites. In particular this contribution does not close the coherent-correction, continuity, injectivity, or recovered-index producer. The existing recovered-index work must still attach index one to the original retained native witness, rather than only to an unrelated recentered coefficient chart.

## Original mathematical requirement

For the same supplied coherent correction family and every allowed breaking, retain its continuation datum, selected parameter, positive weight, full endpoint paths, moving tracks, frames, phase and literal recovered maps. Beyond the injectivity threshold, every open interval around a neck must have image containing a neighbourhood in the native index-one fibre. Thresholds may increase; the selected maps and states cannot change.

The unchanged `needs` list contains five predecessors. Exactly its first three remain unresolved and belong in `conditionalOn`; the native-local-zeros and regularity predecessors are already proved. The five unchanged predecessors are:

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

`NativeRecovery.lean` transports the open-embedding and open-interval conclusions through the proven subfibre homeomorphism to the actual native continuation-strip type. Its image points are the literal supplied strips, not newly chosen representatives. The retained index-one predicate and the original compact-map induced topology are unchanged.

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
| `Curve.lean` | `bf2ddb15f86b7ce9076c168bbd8697b2dee78618ce515cb21a6872bf69f26954` |
| `FixedParameter.lean` | `a7c6fd1ed4f4bbe94f51eb858fd4baa2a96dfcf7b5341eaf2b8980c42b818a82` |
| `NativeRecovery.lean` | `965e2c5d8916abc39642cc69f4249c8b6b599e6cc7ad2f71b4d70fca98a3f443` |
| `NativeTopology.lean` | `e99baa5bd122d666538329ea2845158da98c1b8f29b09d2cab9507577fae0b6a` |
| `Paper.lean` | `6655e5d4f1323b91497e3fa8c3e3f30e6473c4f861cd4ec10744c55b4a67a252` |
| `RealCoordinate.lean` | `16e0785c8b4ecfd0d7a832becb377bb8430a4499ff333bc0ab6f3f30b7ba4a32` |
| `Recovery.lean` | `a29f45064aa48ebbe38f537e06f83571434b3404b91f3d80b4c5071dfdd83fa4` |

Reference hashes and the complete original action record are preserved in `independent-contract-review.json`. No mathematical implementation source, paper, blueprint statement, prerequisite, status or frozen layout was modified by this reviewer.

## Audit source and contribution manifest

The eight-root contribution contains seven mathematical implementations and their exhaustive audit. Independent source review reconciles all **34 required public heads: 18 theorems and 16 definitions/abbreviations**, with no duplicate or omitted public mathematical declaration. The audit requires each implementation as a direct public import and a direct import-all, enumerates every actual originating declaration (including private/generated declarations), checks required heads' exported visibility, exact origin and kernel kind, and rejects unexpected recursive axioms. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The audit emits the actual closed types of all 34 public heads and the complete bodies of all 16 definitions, retaining their identities and fingerprints. It increases pretty-printer limits and rejects omission glyphs instead of accepting a truncated contract. This is a source review of the audit procedure; its successful execution and the resulting transcript still require separate verification.

The contribution manifest names exactly the seven implementation roots and one audit root for this one original action. Audit and manifest hashes are bound in the companion JSON. No root may be accepted merely through an inherited cache hit.

The NativeTopology elaboration repair is independently reviewed: the unused `ProperSpace E` instance is omitted only on the elementary map-injectivity theorem, and `codRestrict` receives the explicit original native-map range predicate. The scoped `omit` precedes its documentation comment. The topology, original carrier, maps, endpoint data and proof argument are unchanged. The repaired exact hash is recorded above.

The later readout/instance-syntax repairs were reviewed by reversing each precise edit and recovering the previous source hash: unused `ProperSpace E` is omitted only on `nativeStripMapHomeomorph_apply` and `retainedRecoveryRay_readout`; `NativeRecovery` uses anonymous instance lets for the identical native topology. No other source edit occurred in those revisions. These repairs leave the original local-fullness mathematical contract unchanged.

The sole Paper qualification repair is independently reviewed: the `compactFinal` branch names `JainFirst.Unconditional.ContinuationWeight.chordFinalLowerBrane` explicitly, exactly as defined for the original final-time boundary. Reversing this prefix and its line wrap recovers the previous source hash. The same lower brane, endpoint paths, family, parameter and weight remain unchanged.

The Curve documentation now states the actual expanded-definition source comparison, replacing its earlier inaccurate reference to a companion adapter. The declarations and proofs are unchanged. The audit printing budgets were raised from 1,000,000 to 10,000,000 after the complete PaperLocalFullness body conservatively failed omission rejection. The omission rejection and every semantic audit check remain unchanged. Both precise repairs reverse to the prior reviewed source hashes. The earlier failed audit remains nonaccepting evidence.
