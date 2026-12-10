# Continuation gluing is locally full in the original native fibre

## Scope and status

This contribution targets only `continuation-maps--breaking-local-fullness`.
It proves the local-fullness deduction for the same retained continuation
recoveries. It does not construct coherent corrections, prove their neck
injectivity or continuity, or finish their attachment to the original native
index. Those are the original separately owned input actions.

The source implementation is complete. Compiler, exhaustive axiom, artifact
and final publication acceptance are recorded separately; this report alone
does not grant a blueprint status. The intended accepted disposition is
**Conditional** on the three unresolved original inputs below, with the
original statement, assumptions and all five prerequisite arrows unchanged.

## Original mathematical statement

Fix the required continuation datum, selected auxiliary parameter, original
weight, full input and output chord paths, and prescribed boundary tracks.
Retain the coherent correction family already supplied by its own action.
For each allowed breaking, restrict that same family's native recoveries to
a sufficiently long open neck ray. For every open interval in the ray
containing a neck value, the image of the interval contains a neighbourhood
of its recovery in the original native index-one fibre.

The implementation proves the stronger version for every parameter
neighbourhood. It also proves that the whole restricted ray is an open
embedding. It makes no claim that the finite endpoint belongs to the ray,
or that a sequence converging to a broken boundary is eventually covered.
Boundary coverage, energy convergence and the compactification remain
separate original actions.

## Proof

### 1. Restrict the retained chart at the same parameter

`FixedParameter.lean` defines `NativeFibre` as the subtype of original
compactified physical maps that are maps of actual native continuation
strips, with its ordinary subspace topology. It does not introduce a
translation quotient.

The original `RetainedNativeChart.zeroHomeomorph` identifies a neighbourhood
of the joint section-zero set with a neighbourhood of native solutions.
Its existing readout retains both the auxiliary parameter and the whole
physical map. `fixedParameterZeroHomeomorph` therefore restricts that exact
homeomorphism to a fixed parameter. The forward map is literally the
original physical tube map. Both restricted neighbourhoods are open in
their corresponding fixed-parameter spaces.

### 2. Derive a real native coordinate from the actual state derivative

`RealCoordinate.lean` works at an arbitrary represented state `x` of the
same chart `C`. Fredholmness, index one and surjectivity refer to the single
operator

```
fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x
```

The Fredholm index formula and surjectivity give a one-dimensional kernel.
The existing complemented-kernel implicit-function theorem
`exists_implicitCurveData` constructs a real coordinate on the literal zero
set. Composing with the fixed-parameter homeomorphism produces a real open
partial homeomorphism on the full native solution carrier.

No existence of a native real chart is assumed. The proof never equates
operators belonging to separately chosen charts merely because their zero
sets are homeomorphic.

### 3. Apply the intermediate value theorem to the same recovery curve

`Curve.lean` retains all clauses of the repository's existing native
index-one witness: one original chart, its represented state, full-domain
and core membership, the literal map, the section equation, Fredholmness,
comparison to that same chart's centre index, surjectivity, and index one
of the same represented derivative. Its map version is definitionally the
same predicate as `ContinuationClassLocalConstancy.Consumer`'s
`HasRetainedIndexOneWitness`, after replacing the map subtype's value with
the native strip's `.map`. The independent expanded-contract review records
this comparison; no unrelated class-constancy theorem is needed here.

The already proved `NativeCurveLocalFullness` theorem applies the
intermediate value theorem in real coordinates to a continuous injective
curve. It shows that every neighbourhood in the neck ray has neighbourhood
image in the full native fibre. Restricting the target to the native
index-one subspace preserves this conclusion because the same curve lies
in that subspace. This restriction needs no global index-constancy premise.

### 4. Recover the exact native-strip topology and literal correction maps

`NativeTopology.lean` proves that a native strip is determined by its full
compactified map and constructs the resulting homeomorphism onto
`NativeFibre`. Its topology is exactly the induced-map topology used by the
existing continuation development. The homeomorphism restricts to every
predicate on those same maps.

`NativeRecovery.lean` uses this homeomorphism to prove the open-embedding and
open-interval conclusions directly for the actual native-strip index-one
subtype.

`Recovery.lean` fixes the original `BreakingFrameFamily`, supplied
correction states and supplied native recoveries, together with the exact
identity between each native map and its framed tube map. Its conclusion
is a neighbourhood statement for those literal tube maps. Raising the
threshold only restricts the already chosen functions. If the original
injectivity, continuity and recovered-index inputs have different later
thresholds, their maximum supplies the common later ray. Proof irrelevance
does not change any frame or state when the threshold inequalities are
re-presented.

### 5. Cover the original paper families

`Paper.lean` applies the deduction to every constructor of the existing
`PaperContinuation` type:

1. Ordinary-stage comparisons, including the empty stage.
2. Compact physical comparisons.
3. Compact final-time comparisons, with their moved lower brane.
4. Ordinary-to-incoming compact comparisons.
5. Incoming-to-ordinary compact comparisons.
6. Selected compact comparisons with their distinct retained endpoint
   parameters.
7. Ordinary-to-selected-incoming comparisons.
8. Selected-incoming-to-ordinary comparisons.
9. Selected moving comparisons in both directions, with their original
   moving lower track and full endpoint paths.

No regular parameter or geometric datum is selected again. Each clause
quantifies over the complete original input/output chord carriers. The
fixed-family theorem is universal in the supplied ray, so it applies to
every member of the retained breaking carrier without an additional
finiteness assumption or a restricted class of breakings.

## Unchanged prerequisite boundary

| Original prerequisite | Role in this proof | Required accepted disposition |
|---|---|---|
| `continuation-maps--breaking-injectivity` | Injectivity of the same physical recovery maps on a later ray | Remains an explicit geometric condition while Open |
| `continuation-maps--breaking-native-continuity` | Continuity of those maps in the original compact-map topology | Remains an explicit geometric condition while Open |
| `continuation-maps--breaking-recovered-index-one` | Index one in the actual retained native witness of each same recovery | Remains an explicit geometric condition while Open |
| `continuation-analysis--native-local-zeros` | The retained native zero homeomorphism and exact physical readout | Existing proved input |
| `continuation-regularity` | Surjectivity in the same retained native regularity witness | Existing proved input |

The recovered-index condition must finish the original retained-chart
attachment. An index-one result only for a separate recentered coefficient
section does not satisfy this condition. The contribution neither hides
that unfinished step nor introduces a replacement index.

## Verification requirements

The contribution manifest names seven implementation roots and one
exhaustive audit root. The audit checks all declarations originating in
those seven modules, including private and generated declarations, against
`propext`, `Classical.choice` and `Quot.sound`. It also checks the actual
module origin, export visibility and declaration kind of 34 required public
heads: 18 theorems and 16 definitions. Full elaborated types and all 16
definition bodies are emitted with omission rejection for independent
contract review.

Build work reuses source-qualified Lean 4.36 artifacts from the preserved
compatible producer. A fresh check of the owned roots through the unchanged
common repository gate remains separate from cache reuse and diagnostics.
The final evidence packet records the exact source, compiler, imported
artifacts, commands, logs, receipts, output hashes and independent reviews.

The proposed blueprint publication preserves the original statement,
assumptions, prerequisites, all other nodes and the frozen layout. No
manuscript correction is required by this deduction.
