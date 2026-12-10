# Retiring the triangular count identification assembly

Baseline: `08cf884729a8d1e4b99545643f33a60d35bae685`.

## Decision

`cylindrical-comparison--identify-triangular-complex` is a redundant assembly after the already proved selected-member end-block theorem and its three surviving original inputs. It can be removed with no new mathematical obligation. Preserve its original record, and replace it in every consumer by:

- `continuation-homotopies`;
- `cross-block-equation`;
- `cylindrical-comparison--comparison-chain-maps`;
- `end-blocks` (make this already proved exact carrier identification explicit).

Its companion `cylindrical-comparison--identify-end-complexes` and the strict `joint--edge-comparison` must remain. The count is one fewer Open action. Combined with the separate `cylindrical-comparison` constructor retirement, this is two fewer Open actions, with no new producer and no reduction of either surviving endpoint contract.

## Exact carrier and coefficient identification already available

`JainFirst/Unconditional/CylindricalEndBlocks/Main.lean` defines `weightedMatrix R w y x = Σ q:R x y, w q`, `weightedDifferential = Matrix.mulVecLin`, and proves `stageCounts_differential_eq`. These are output rows, input columns, exactly the convention of `StageCounts` and the algebraic endpoint.

For the same retained member `retainedData hQ W pStar s (bStar s)`, its complete incoming chord carrier is identified by `incomingChordSumEquiv` with

`StageC pStar (insert edge s) ⊕ StageC pStar s`.

`Sum.inl` is the antidiagonal/sphere end and `Sum.inr` the torus end. The isolated theorem `incoming_isolated_triangular_stageCounts` supplies all three presentations, including the original graph-weighted `StageCounts.differential` presentation:

- `cAnti := falseEndStageCounts hQ pStar (insert edge s) hFinAnti`;
- `cTorus := falseEndStageCounts hQ pStar s hFinTorus`;
- `ΦA`, `ΦT` are the original endpoint-unit changes using `incomingAntiGraphGauge` and `incomingTorusGraphGauge`;
- `Ψ := (ΦA.prodCongr ΦT).trans (sumProdEquiv e)`;
- `a := ΦA.symm.toLinearMap.comp (cross.comp ΦT.toLinearMap)`;
- for every pair `v`, `Ψ (triangular (cAnti.differential f) a (cTorus.differential f) v) = dIn (Ψ v)`.

The full selected closing theorem `selected_regular_endBlocks_isolated` in `IsolatedBridge.lean` derives all needed finiteness and regularity from ONE selected tuple. It identifies the isolated and index-one matrices exactly, including self-pairs. The analogous `selected_regular_endBlocks` theorem supplies the full intrinsic index-one-quotient statement. Thus this is no longer a seed-baseline-only result, and there is no separate map-identification problem hidden at the triangular end.

The coefficient field is the existing `JainFirst.Pairwise.K` when invoking the literal StageCounts theorem. The more general `incoming_indexOne_triangular_identification` is stated for arbitrary fields. No extension-of-scalars or choice of a second generic circulation is required.

## Transport of the identical already constructed maps

Write `T` for this graph-weighted triangular module, `X` for the whole native incoming carrier, and `Y` for the whole native outgoing carrier. Let `D` be the triangular operator, `dX` and `dY` the actual native endpoint count operators, and `Ψ:T ≃ₗ[K] X` the displayed equivalence. The two retained moving continuation counts are precisely

`i₀:X→ₗ[K]Y`, `p₀:Y→ₗ[K]X`.

The still-open `cylindrical-comparison--comparison-chain-maps` gives

`dY ∘ i₀ = i₀ ∘ dX`, `dX ∘ p₀ = p₀ ∘ dY`.

Set `i := i₀ ∘ Ψ` and `p := Ψ⁻¹ ∘ p₀`. These definitions are an exact reindexing of those very same finite counts. They introduce no new continuation family or solutions. From `Ψ ∘ D = dX ∘ Ψ`, cancellation of Ψ proves

`dY ∘ i = i ∘ D`, `D ∘ p = p ∘ dY`.

The action `continuation-homotopies` already asserts its equation ON THE ACTUAL TRIANGULAR TOTAL COMPLEX, for the chosen continuation maps. If it is implemented first on `X`, its retained homotopy `h₀:X→ₗ[K]X` transports by the only possible formula `h := Ψ⁻¹ ∘ h₀ ∘ Ψ`. Applying Ψ⁻¹ to

`Ψv = p₀(i₀(Ψv)) + dX(h₀(Ψv)) + h₀(dX(Ψv))`

gives exactly

`v = p(i(v)) + D(h(v)) + h(D(v))`.

If the output is additionally identified by `Φ:S ≃ₗ[K]Y`, use `i := Φ⁻¹ i₀ Ψ`, `p := Ψ⁻¹ p₀ Φ`, and the same h. Cancellation gives the same equations with the identified sphere operator. The original source of Φ and its independent-data comparison is the still-open `cylindrical-comparison--identify-end-complexes`; it is not supplied or discharged by this note.

The existing `ChainRetract` constructor consumes exactly these three maps and identities. The cross-block identity is retained separately and never used to assert square-zero.

## Native and paper conventions

`JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean` proves `increasingIsolatedMatrix_eq_transpose` and `stageIncreasingMatrix_eq_transpose` by reflexivity. Its native input is the full positive-end path and output the full negative-end path. Hence the native upper-triangular block form is already the `EdgeComparison.sphereUpper` convention. For a paper presentation with increasing longitudinal direction, transpose ALL matrices and reverse product order; a dual transpose is not an unexplained equality of native and paper linear maps. The formal endpoint and the argument above consistently use the native output-row/input-column convention, so no additional transpose theorem is needed to construct the ChainRetract.

## Boundaries of this retirement

The isolated end operators are those selected by `Q(pStar)`, not the independent ordinary-stage `P(s)`. The separate end-comparison and strict `EdgeComparison` attachments remain Open. None of their hypotheses or conclusions is weakened. The two selected K members, H member, weight, branes, coefficient labels, full chords, retained chart and actual finite carriers are unchanged. This retirement proves no new analytic compactification, count identity, endpoint regularity or independent-data gauge equivalence.

All relevant formulas are existing finite-dimensional linear-map compositions and the exact proved end-block intertwiner; there is no new mathematical producer to create. A tiny future source wrapper is code assembly, and must not be presented as a fresh geometric theorem or an additional Open action.
