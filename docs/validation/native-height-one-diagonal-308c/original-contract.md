# Original-contract review: one native diagonal

## The actual claim

`NativeHeightOneDiagonal.lean` proves that one diagonal entry of the square of the original finite native height matrix suffices to make the entire matrix zero. It also proves vanishing of every complete original isolated-strip coefficient sum. The scalar diagonal identity is an explicit hypothesis, not a geometric result proved by this contribution.

The implementation is additive over main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`. It changes no existing selected datum, chord, isolated-strip carrier, labelled class, coefficient evaluation, field, regularity condition or blueprint status.

## Inputs retained from the existing theorem

The existing `NativeHeightFiniteVertex.nativeHeightFiniteMatrix_eq_zero` and the new `nativeHeightFiniteMatrix_eq_zero_of_one_diagonal` use the same inputs:

| Input | Meaning in both theorems |
| --- | --- |
| `D : StripData trineProductForm` and `hH` | The same selected datum and its original prescribed first-sphere height Hamiltonian |
| `hρ`, `hP` | The original antipodal and factor-swap identities of that datum's almost complex structure |
| `0 < ε` and `ε < Real.pi` | The original four-chord classification range |
| `rigid` | A `Fintype` on the entire original isolated native quotient for every pair of full native chords |
| `hParity` | The original degree relation for each actual isolated native strip |
| `K`, `[Field K]`, `[CharP K 2]` | The original characteristic-two coefficient field |
| `lambda : Fin 3 → Kˣ` | The same three incident units used by `nativeModuliWeight` |
| `σ`, `hσ` | An automorphism of that same field with the original factor-swap action on those units |

The old theorem's additional hypothesis is `M * M = 0`, for the actual `M = nativeHeightFiniteMatrix ε D hH lambda`. The new theorem requires only `(M * M) (false, false) (false, false) = 0`. Its conclusion uses the identical `M`.

The source does not add a separately supplied matrix shape or a coefficient formula. Native support is derived using `nativeHeightFiniteMatrix_support`; native factor-swap transport is derived using `nativeHeightFiniteMatrix_swap`. Both are the existing original-data theorems.

## Why the cross-fibre comparison is already available geometrically

For full native chords `x,y`, the existing `StripAntiSymmetry.isolatedStripHomeomorph` maps the entire original isolated fibre from `x` to `y` homeomorphically to the fibre from `ρy` to `ρx`. This is not a map on a selected finite subset or on an assumed index-filtered presentation.

The existing theorem `StripAntiSymmetry.isolatedStripHomeomorph_polygonClass` identifies the signed labelled class of that actual strip transformation. `nativeHeightReversal_labelledClassMap` identifies the target class map with the native antipodal class map. Finally, `exists_nativePolygonWeight_antipode_scalar` says that the discrepancy between the original weight and its signed antipodal image is one unit on each complete fixed-end fibre.

The new source assembles these facts, handles the empty fibre directly, and transports the finite sum along the same homeomorphism. It thereby proves an equality of the original field-valued sums. No Novikov-series evaluation, universal-ring specialization, coefficient extension, index-preservation certificate or new regularity result is required.

## The four coefficients

Write a native label as `x = (o,i)`, let `Px = (!o,i)` be factor swap, and let `ρx = (o,!i)` be antipodal reversal on chords. The native support theorem leaves the coefficient `aₓ = M(Px,x)` in column `x`.

For `x₀ = (false,false)`, the single diagonal identity says `a_{Px₀} a_{x₀} = 0`. Factor swap gives `a_{Px₀} = u σ(a_{x₀})` for an actual endpoint unit `u`. Since a field has no zero divisors and `σ` is injective, both coefficients vanish. The derived reversal comparison gives the vanishing of `a_{ρPx₀}` and `a_{ρx₀}`. These are all four columns. The final theorem moves back to arbitrary full native chords using the existing exhaustive `nativeHeightFourChordEquiv`.

The private matrix lemma makes this finite argument explicit. Its public consumer derives all of its support and symmetry assumptions from the native data. The sole unproved geometric input remains the one diagonal identity.

The chosen native chord is deliberately called `x₀`. In the source convention, the Hamiltonian is `−ε · sphereCoordinate 0`, while `endAngle false false = 0`. No identification of this label with a manuscript maximum/minimum label is implicit in the theorem.

## Exactly which work this replaces

The first v2 simplification proposal created two new Open adapter records:

- `vertex-zero--cross-fibre-reversal`, for the two remaining cross-circle finite-sum comparisons;
- `vertex-zero--one-diagonal-native`, for applying abstract one-diagonal cancellation to the complete native matrix.

This contribution supplies both adapters directly on the native `Bool × Bool` carrier. The universal fraction field in the earlier proposed wording is unnecessary: the public theorem works over the original compatible field itself, including the already constructed generic-circulation field.

These are proposal records, not two Open records already present in the unchanged active main graph. Therefore successful validation must not be reported as a reduction of the current main Open count by two. It removes two additional implementation obligations that the earlier simplification would otherwise have introduced.

In particular, this contribution does not close the active geometric actions `pair-square--local-height-curvature`, `pair-square--local-height-zero`, `vertex-model` or `joint--base-zero`. The proposed narrower local route still has to construct the actual compactification, weighted boundary identity and zero potential calculation for the chosen diagonal, with the same datum and coefficients. Finite-fibre selection and regularity remain supplied by their original producers. The original `vertex-zero` record is Conditional, and this work does not silently promote it.

## Verification scope

The unique contribution manifest is `ci/lean/contributions/native-height-one-diagonal-308c.json`. It requests one implementation root and its exhaustive audit. The audit imports the implementation both publicly and with `import all`, checks all declarations from that origin including private/generated declarations, requires all five public theorem heads to retain that owner and theorem kind, and rejects every recursive axiom except `propext`, `Classical.choice`, and `Quot.sound`.

The scoped local driver qualifies the unchanged 1,494-module project dependency closure against original successful receipts and source/import/output/log hashes. It preserves the historical receipt flags. It then invokes the unchanged common strict checker for exactly the two new roots, with warnings as errors, one admitted Lean worker, and a private output namespace. Dependency acceleration and successful elaboration remain distinct from independent review of the public statements and exhaustive audit output.
