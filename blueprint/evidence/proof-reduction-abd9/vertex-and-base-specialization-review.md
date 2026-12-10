# Exact generic-coefficient and base-count specializations

## Accepted scope

This is the final supplementary audit at
`b8a70fa9593ce6608692b0c32701b776537c02a9`. The independent `external_reuse`
reviewer accepted both retirements after reading the complete native theorem
types, selected-datum producer, generic field automorphism, and base-count
definitions. The initial caution in `ordinary-class-vertex-review.md` is
superseded by this explicit original-contract review: the required operations
are direct applications of checked general theorems, not new geometric
constructions or unproved changes of witnesses.

| Retired Open action | Replacement | Net reduction |
| --- | --- | ---: |
| `vertex-model` | Its original six prerequisites, applied with the existing inverse-preserving unit map | 1 Open |
| `joint--base-zero` | Its original eleven prerequisites, recursively expanding `vertex-model`, with the existing exact product count theorem and canonical-count equality | 1 Open |

There are **2 fewer Open actions and no new actions** in this supplement.
Together with the three disc readouts and the three assembly/square-zero
retirements in the companion reviews, this lane contributes eight retirements.
This is not the final integration total; the root integration record includes
the separately reviewed continuation and collar reductions.

No new Lean declaration is claimed compiled. The conditional native
vertex-cancellation theorem keeps its original `hSquare` input. The original
geometric curved identity remains Open and supplies that exact input after
the already accepted potential cancellation.

## 1. The actual four-chord matrix is the existing conditional theorem specialized

The original `vertex-model` statement is:

> The actual native four-chord matrix of the selected symmetric height datum S is zero for the prescribed inverse incident generic-circulation units.

`JainFirst/Pairwise/NativeHeightFiniteVertex.lean` proves
`nativeHeightFiniteMatrix_eq_zero` for the actual datum `D`, its actual full
native chord and isolated-strip types, and the original
`nativeModuliWeight lambda`. Its inputs are precisely:

- The literal first-height Hamiltonian `hH` with `0 < epsilon < pi`;
- The actual antipodal and factor-swap symmetries `h_rho,h_P`;
- The actual opposite-endpoint parity of the full native isolated fibres;
- The retained finite enumeration of those entire fibres;
- The original coefficient-unit covariance under a ring automorphism;
- Square zero of this **same** `nativeHeightFiniteMatrix`.

These are already the hypotheses and selected data of the retained
conditional `vertex-zero` action. The theorem does not impose a new
finite-energy cutoff, a restricted set of representatives, an independently
selected datum, or a separately calibrated exponent.

### The selected family and finite carriers remain unchanged

`TrineKleinHilbertHeightFiniteVertex.lean` applies the matrix/count theorem
with exactly `(F.data a)`, `(F.height a)`, `(F.antipode a)`, `(F.swap a)`,
and the selected full-fibre parity facts. Its cancellation conclusion is
universal in `lambda` and `sigma`, after selection of `F,a` and the finite
carriers.

`TrineKleinHilbertHeightConstructedFiniteVertex.lean` carries that same
implication through the whole-fibre finite construction. The original
`varying-vertex-data` selector retains this implication together with the
same `F,a,delta`, original regularity, and complete finite fibres. We use its
retained implication; we do **not** call an existential selector again.

Consequently one local datum works at every graph vertex. The inverse
incident coefficient triples and their automorphisms may vary with the
vertex, but the datum, full carriers, physical symmetries, and original
count definition do not.

### The required inverse-unit covariance is a direct homomorphism operation

Fix a vertex `v`, and put

```
f_i = GenericCirculation.circulation G hb (phi v i).val.1,
lambda_i = (f_i)⁻¹.
```

`GenericCirculation.exists_vertex_involution` in
`JainFirst/Pairwise/GenericGraphCirculation.lean` supplies an automorphism
`sigma` of the already selected field `GenericCirculation.Coeff E` with

```
sigma (f_0 : K) = f_0,
sigma (f_1 : K) = f_2,
sigma (f_2 : K) = f_1.
```

`NativeTrineWeights.trineSwapIndex` is literally `Equiv.swap 1 2`, as
defined in `NativeVertexSwapDegrees.lean`. Apply `Units.ext` to those three
equalities and evaluate the permutation at the three elements of `Fin 3`.
This supplies, for every `i`,

```
hUnits i : Units.map sigma.toMonoidHom (f_i) = f_(trineSwapIndex i).
```

The unit map is a group homomorphism, so the exact required covariance is
the following application of `map_inv` and congruence:

```lean
(map_inv (Units.map sigma.toMonoidHom) (f i)).trans
  (congrArg (fun u : Kˣ => u⁻¹) (hUnits i))
```

Its type is precisely

```lean
Units.map sigma.toMonoidHom ((f i)⁻¹) = (f (trineSwapIndex i))⁻¹
```

which is the `h_sigma` argument of `nativeHeightFiniteMatrix_eq_zero` at
`lambda := fun i => (f i)⁻¹`. No new scalar automorphism, lift, coefficient
field, graph-edge assignment, or geometric transport is selected. There is
no assertion that `sigma` fixes coefficients of unrelated edges.

The retained conditional theorem now returns the exact required four-chord
matrix zero. Equivalently its companion
`nativeHeightFinite_count_eq_zero` gives zero for every complete native
endpoint fibre, and the definition of `nativeHeightFiniteMatrix` reads off
the same sixteen entries.

### Graph substitution

The sole baseline consumer is `joint--base-zero`. Replace `vertex-model`
by its original six prerequisites:

1. `varying-vertex-data`;
2. `vertex-zero`;
3. `weights--characteristic-two`;
4. `weights--local-involution`;
5. `weights--fixed-first`;
6. `weights--swap-other-two`.

If the base-zero action is also retired, propagate these to `target` through
the base-count implication. Keep `vertex-zero` active and conditional. Its
unchanged square-zero hypothesis is supplied by the same local curved
identity plus the exact potential cancellation, as documented in
`native-assembly-and-square-zero-review.md`.

## 2. The selected empty-stage matrix is the existing native product count

`GraphCoefficients.nativeBaseCounts_matrixOver_zero` in
`JainFirst/Pairwise/GraphNativeFiniteCount.lean` is already the complete
geometric product-to-graph transfer theorem, over **any** coefficient field.
It says the whole native base matrix is zero when each entire local native
isolated-fibre sum vanishes at the original inverse incident units.

Apply it with

```
D := fun _ => F.data aL,
P_base := P.data empty,
c := 0,
f := GenericCirculation.circulation G hb.
```

The actual product Hamiltonian and structure hypotheses are exactly
`OrdinaryStage.baseHamiltonian` and `OrdinaryStage.baseComplexStructure` in
`JainFirst/Unconditional/OrdinaryStage/BaseStage.lean`. They come from the
unchanged `OrdinaryStageFamily.base` field. The independent compiled
`blueprint/evidence/ordinary-stage-class-referee.md` explicitly checks that
these are the precise `hH,hJ` arguments of `nativeBaseCounts` and
`nativeBaseCounts_matrixOver_zero`.

The local zero-sum hypothesis is exactly the conclusion just obtained from
the selected conditional vertex theorem, for every local native input and
output. All vertices use the same local datum and original full carriers.
The product theorem already performs the native isolated-orbit assembly,
coefficient insertion, and complete finite summation. No product regularity,
stationary-isolation hypothesis, new count comparison, or transpose is added.

### The canonical count is literally the same record

The full `StageCounts` definition in `StageCountsCore.lean` has four fields:

1. `datum`;
2. `chords`, a `Fintype` structure on its actual chord type;
3. `rigid`, `Fintype` structures on its actual isolated-strip types;
4. `exponent`, the integral exponent of each actual isolated orbit.

Compare the two constructors:

| Field | `canonicalStageCounts` | `nativeBaseCounts` |
| --- | --- | --- |
| `datum` | Supplied `P.data empty` | Same supplied `P.data empty` |
| chord type | `HamiltonianChord (P.data empty) G.vertexConstraint (edgeStage empty)` | Identical type |
| isolated fibres | `IsolatedStrip input output` on that datum | Identical types |
| `exponent` | `stageIsolatedExponent G phi` | Same definition |

With the same finite instances the two records are equal by `rfl`. This is
not only a proposed adapter: the compiled ordinary-stage referee explicitly
checks `nativeBaseCounts ... = canonicalStageCounts ... empty ...` by `rfl`.
If a previously retained enumeration is displayed instead, `Fintype` is a
subsingleton, and its dependent function types are subsingletons. Thus
`Subsingleton.elim` identifies the two chord/isolated-fibre enumerations
without changing any carrier, orbit, exponent, or summand. The same operation
is already used in checked count code such as `JainFirst/PSSClassCounts.lean`.

`StageCounts.matrixOver` in `FiniteStageCountEndpoint.lean` is literally the
finite sum of `stripWeight f (C.exponent u)` on these full fibres. Therefore
the theorem's zero matrix is exactly the canonical selected empty-stage
matrix, including its original row/output and column/input ordering. This
also fills the original `FiniteCountWitness.baseZero` field without altering
the other stage counts or the selected ordinary family.

### Graph substitution

The sole baseline consumer of `joint--base-zero` is `target`. Replace the
retired action by all eleven original prerequisites, then recursively
substitute `vertex-model` as above:

1. `ordinary-stage-data`;
2. `canonical-stage-count`;
3. `product-model--local-zero-transfer`;
4. `vertex-model` (expanded to the six existing inputs above);
5. `joint--base-hamiltonian`;
6. `joint--base-complex-structure`;
7. `weights--characteristic-two`;
8. `weights--cubic-sum`;
9. `weights--local-involution`;
10. `weights--fixed-first`;
11. `weights--swap-other-two`.

Duplicates may be removed from `needs`, but no logical premise is removed.
In particular `target` retains a dependency path to conditional
`vertex-zero`, then to the Open actual local-height curved identity and all
its potential-cancellation inputs. Ordinary stage square zero similarly
retains its own Open curved-identity path.

## Source binding

These current source hashes bind the reviewed unchanged declarations. The
base-stage hash also matches `ordinary-stage-data.json`; the other
declarations are the existing sources of the already retained proved or
conditional actions, with no new compilation claimed by this review.

| Source under `JainFirst/` | SHA-256 |
| --- | --- |
| `Pairwise/GenericGraphCirculation.lean` | `84954d0d10f611d3227fb2aab0ffb108d5c32585fd4077dc8568b9843957a091` |
| `Pairwise/NativeHeightFiniteVertex.lean` | `b25bddc62b8faf6bb7d9c89910e4028246c3d6626a745d59f21344b075d43359` |
| `Pairwise/TrineKleinHilbertHeightFiniteVertex.lean` | `3f13e96ed0ba969babba7ae287c6ddc842c77657d5eea4d0a7900b3d17875dfe` |
| `Pairwise/TrineKleinHilbertHeightConstructedFiniteVertex.lean` | `23a4d4cf5dc4e36068c56743033cd781ffda108fa12b993c689ce5402d46e284` |
| `Pairwise/NativeVertexSwapDegrees.lean` | `1e98cb20d35022107c659f6723698ef5cf9b031f8c9eb813ea9b70ca203718be` |
| `Pairwise/GraphNativeFiniteCount.lean` | `2ae1a65e657f4d4a2fb71fee57c5180c36d2aa6118f3db43db6e1655ed3f86ac` |
| `Pairwise/GraphNativeCount.lean` | `b9304bed2089f7fa4a2528177e7f205a6d2c0470ea65105dafdf6a83aac41bc2` |
| `Pairwise/NativeGraphModuli.lean` | `ef2b4fa55911ee5f29e95d5e39ca3d2ba029be91ccaf5f7fbda2f361b23b6b06` |
| `Unconditional/OrdinaryStage/BaseStage.lean` | `1f9dd0628d2cca6f5e49af14a246ecd4b2f95a738b91c4de94099d8d0b9325db` |
