# Independent I16 source and actual HAdd review

PASS for the bounded intended-contract repair; compiler acceptance remains pending.

Candidate 70f8f655cbe1759c9d83c4085255a0d39d9a1183 replaces actual executed source 3db4b48add7bb2b522efbe2537edb8dddf0453de in OriginalCylindricalForestClassConservation. The exact difference is one 15-byte insertion, `(high := Uret)`, in the public statement's coefficientNodeClass application. All other source bytes are exact; the full inverse reconstructs the executed source. Source owner29cc7606e72e534ba60f8175e3bfffbf2f19ecb1 and machine1bad5405e7e5a08afaa59aa6b46da6028a6a5ca9 were read and bound independently.

## Actual diagnostic

The complete local terminal raw hashes to 54ec3be7fcde280bc2f1e6a5ce0c21642da5f1cf53915ff55147aa2727916fb2 (683820 UTF-8 bytes), matching manifest6ca050a5049d1fdb6582bc511ff2d4bdaedbdca3 and complete packet3106430467a989b1827a2015dd16665e5d07d2c0. At source110:12, the raw type-class request is HAdd between two ModuleCat carriers, with an unresolved result type. The operand expressions have 74868 and197927 characters. This is not evidence that an Add instance should be introduced.

Both raw PolygonClass operands have exactly the same underlying ambient carrier. Their lower-label terms are byte-identical (820 characters). The first upper label is BraneData.support of the actual upperBrane; the second is Set.ofPred of the existential range of that same brane's embedding. The structural comparison accounted for the different parameter order of support versus the structure projections and erased only TopCat.carrier (TopCat.of Target). After this, every model, type, class, brane, carrier and embedding argument matches exactly. No mathematical label discrepancy was found.

The product versus metric-induced topology expressions differ textually. This alone is not evidence of a different topology: pinned Mathlib UniformSpace.Basic explicitly checks the product-topology instance diamond by with_reducible_and_instances rfl and proves toTopologicalSpace_prod by rfl. This review does not claim a fresh kernel check of the entire expanded metric hierarchy. The patch changes no topology or map.

The private termUp error arises while Lean prints the failed expression. It is not independently identified as the cause of the HAdd failure.

## Exact primary support

The following repository paths were bound to the actual d47b source tree6bc77dc57cb049e71ad54654aca792ffa69be6aa:

- NativeInterface/V2/Data.lean, blob892debbd5d2d239c59f8b0adb28b7dbc04dc31dc, line55: BraneData.support is defined as range b.embedding.
- Unconditional/ContinuationLevelClass/OriginalFrozenCoefficientLabels.lean, blob7b5f474ae593177da8dc81b867f040f594eb62b5: coefficientNodeClass accepts the common implicit high label and returns PolygonClass (TopCat.of M) (stripLabels low high). The explicit high argument chooses the intended Uret already present on the left.
- Floer/SignedSquareClassCore.lean, blob43292e6ac7e14d8fe3b0ed7792334f6ad85f42df, lines55–57: the actual square has the supplied labelled PolygonClass target.
- RelativeEvaluationCore.lean, blobbd0bb2257d6534ed9ae069edb0be5d0c8f4d26ef, lines33–50: PolygonClass is the integral ModuleCat object built from that ambient space and the labelled inclusions.

At mathlib commitfc4f59e577feb1a4956671bc04ac18aaaf8cd842, Topology/UniformSpace/Basic.lean is blobcbc6696cdecc11a37061dff55820d2d613d1c232 (product diamond around882 and projection equality around1013). Topology/MetricSpace/Basic.lean is blob21a46503d2bcda4fc17b7f26e85b19bba93d42b7 (Prod.metricSpaceMax around146). These are primary code evidence, not an assumed replacement topology.

## Contract and body preservation

The complete public header changes honestly from SHA2569c1b0d33c870d8ec0c076bbf82195f249f54c4f56f7ea13e1afff20fbd90709d to d4d172e247cfe53ac200b9ae4470981dfd823607872de5362213b351963d96a7. The theorem stays at line88; new source is9851 UTF-8 bytes,9656 UTF-16 code units and182 physical lines. SHA256 is0dfa679520fcbb32eed231380f6d5250ed9ac1cee90b05daf7d7567dcbfbdd80.

The entire proof and following axiom-print/guard text, the entire prefix (including scoped pp.rawOnError), all imports/options, and both local instance bodies at73/76 are byte-identical. Both instance material hashes were checked independently. All original maps, selectors, levels, forest payloads, labels and signed integral classes remain the same; no hypothesis or desired-state premise is introduced.

Mechanical receipt: e8d3bab2dc93072e86af0bbae5df5dc2ff77f18c. The large raw operand strings remain local and in the already canonical raw; they are not duplicated in this receipt. No source authoring, ref mutation, expanded inventory upload, compiler run or acceptance claim was performed by this review.
