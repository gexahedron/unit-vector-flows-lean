# Original action correspondence

Action: `ordinary-low-dimensional-compactification--trine-equation-passage`.

The implementation theorem is
`JainFirst.Unconditional.NativeTrineEquationPassage.retained_principalEquationPassage`
in `Consumer.lean`. It states the requested conclusion for the literal supplied
`S = F.data aL`. The proof sources are candidates until their strict build,
exhaustive audit and independent original-contract review pass.

| Original obligation | Exact implementation |
| --- | --- |
| Retain the local datum S from the common selection | `F` and `aL` are arguments; every strip and conclusion uses `F.data aL`. No selector occurs. |
| Choose one positive threshold before the sequence | `exists eta > 0` precedes the full chords, sequence, translations, exceptional set and limit. |
| Allow every sequence of source translations | `c : Nat → Real` is arbitrary and enters the identical expression `(u m).longitudinalShift (c m)` throughout. |
| No concentration off the finite exceptional set | The premise is exactly the published `WindowEnergySmall eta ... Z`. |
| Upgrade the retained locally uniform limit | `v` and its convergence are supplied; the conclusion concerns that same `v` and that same translated sequence. |
| Original equation and boundary conditions | The conclusion is the existing `PrincipalLimit (F.data aL) globalTrine globalEquators ... Z v`. Its clauses are unchanged. |
| Smoothness and all chart derivatives | The same `PrincipalLimit` supplies smoothness on the punctured closed strip and locally uniform convergence of every target-chart derivative. |
| Preserve the positive exponential weight | This statement uses no exponential-weight parameter; it applies at every retained weight, and performs no weight change. `eta` is an energy threshold. |
| Do not extract another subsequence | The consumer uses only the first, same-sequence branch of `EquationPassageAt`. |

## Proof dependencies and concrete geometry

The existing independent-boundary mean-value theorem
`exists_uniform_smallEnergy_strip_independentEnds` is applied to the constant
family of the supplied datum. Its first conclusion is precisely the real-source
`SmallEnergyGradient` consumed by `equationPassageAt_of_smallEnergy`.
Consequently no conversion of complex Euclidean balls to real product-norm
balls is assumed, and the two frozen boundary structures need not coincide.

The target is the original compact product of three unit spheres, with its
original product metric and `trineSpatialInclusion`. The isometry and smooth
immersion theorems are `trineSpatialInclusion_isometry` and
`trineSpatialInclusion_isImmersion`. The actual boundary embeddings are
`trineArcBrane false` and `trineArcBrane true`; their support equalities are
`trineArcBrane_support`, their Lagrangian embeddings are
`trineArcBrane_lagrangian`, and their compactness, manifold and boundaryless
instances are the published corresponding theorems. The target symplectic form
is `trineProductForm`, with `isSymplectic_trineProductForm`.

The proof uses these six local boundary instances explicitly: the manifold,
boundaryless-model and compact-carrier instances for each of the two published
branes. The standard target normed-space, finite-dimensional, manifold,
boundaryless-manifold and compact-space instances are those of the original
three-sphere product. No new geometric typeclass is postulated.

## Scope

The theorem requires neither a pre-proved equation for `v` nor a smoothness,
boundary-condition or derivative-convergence assumption on `v`. Those are its
conclusions. It does not assert removal of the points of `Z`, finite energy or
existence of ends for `v`; those belong to other actions. The generic theorem
`equationPassageAt` additionally proves subsequence existence, but the original
action's consumer neither uses that branch nor changes a selected subsequence.

`Audit.lean` inventories every declaration originating in `Main.lean` and
`Consumer.lean`, including private and generated declarations and local
instances. It requires the four named public theorems to retain their source
origin, export visibility and declaration kind, and rejects every recursive
axiom except `propext`, `Classical.choice` and `Quot.sound`.
