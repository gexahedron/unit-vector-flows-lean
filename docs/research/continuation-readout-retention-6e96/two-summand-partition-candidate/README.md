# Actual ordinary–central completed partition

**Status: UNCOMPILED RESEARCH SOURCE.** The two public theorems have not been elaborated, audited by the Lean kernel, or added to a production manifest. Independent source review of this owner is pending. The existing ordinary and central map owners are retained byte-for-byte.

## What is now constructed

For each breaking orientation, the source obtains the already constructed ordinary cutoff pair and the already constructed central cutoff pair for the same actual preglue frame `T.frames R hR`. It derives their sum, instead of adding a partition certificate as a new assumption.

Write \(\chi_R\) for the signed ordinary weight. The actual ordinary fields contribute
\[
 A_{\mathrm{ord}}(z)D_{\mathrm{ord}}(z)=\chi_R(z)\,\mathrm{id},
\]
and the actual central fields contribute
\[
 A_{\mathrm{cen}}(z)D_{\mathrm{cen}}(z)=(1-\chi_R(z))\,\mathrm{id}.
\]
The two proved identities give their pointwise sum on the entire closed strip. The production `stripFibrePartition_source` recovers equality on the complete unweighted source, including its derivative slots, by injectivity of the weak value map. The production target theorem gives the corresponding equality on the actual \(L^4\) equation target.

The ordinary operators are the literal `nativeFibrePatch`, `nativeFibreSourceCut`, `nativeFibreMerge`, and `nativeFibreCut`. The production cancellation theorems cancel their opposite translations. The ordinary shift is \(+R\) for negative breaking and \(-R\) for positive breaking. The central source and target maps act in their original coordinates, with no translation.

Thus the public conclusions are actual continuous-linear-map identities:
\[
 P_{\mathrm{ord}}C_{\mathrm{ord}}+
 P_{\mathrm{cen}}C_{\mathrm{cen}}=\mathrm{id}_{W^{1,4}_0},
 \qquad
 M_{\mathrm{ord}}D_{\mathrm{ord}}+
 M_{\mathrm{cen}}D_{\mathrm{cen}}=\mathrm{id}_{L^4}.
\]
They are not assumptions passed to a new splice package.

## One uniform bound before the neck

The old constructors supply positive constants \(B_{\mathrm{ord}}\) and \(B_{\mathrm{cen}}\), each independent of the neck. The new proof fixes
\[
 B=(B_{\mathrm{ord}}+B_{\mathrm{cen}})
       (2+\mathrm{cutoffDerivativeBound})
\]
before quantifying over every sufficiently large \(R\) and every admissible frame proof.

This single \(B\) bounds all four unweighted source maps, all four target maps, and all four translated ordinary maps. It also bounds all four pointwise field values and their actual full source derivatives by
\[
 \|A(z)\|\le B,\qquad
 \|D A(z)\|\le B+\frac{64\,\mathrm{cutoffDerivativeBound}}R\,B.
\]
The value and derivative bounds come from the two concrete existing constructors. No new smoothness, boundedness, inverse, or coefficient-defect premise is introduced.

## Same-witness attachment

- The original ordinary `CompletedPhysicalSection C`, its original tube radius, the original \(\delta\), and the same initial recovery \(Q\) are inputs throughout.
- The complete global/regional recovery and two-edge trace certificates consumed here are exactly those consumed by the unweighted ordinary constructor. This owner does not select another recovery or identify an old weak choice with a stronger choice.
- The central input is the original retained chart `Ccentral` and its actual represented state `xcentral`, with its retained `ChartReadoutGeometry`, original core membership, and exact map equality to the original continuation component \(w\). The proof does not replace `xcentral` by zero or `Ccentral.centre`.
- The continuation family and selected parameter are unchanged. The same lower/upper branes and the same \(T\) occur in both map constructors.
- All completed operators in this owner use weight zero. The geometric certificates still retain the original \(\delta\). No claim about translation being an isometry in the original weighted norm is made.

The sphere-product specialization matches the actual ordinary supplier. The central map constructor itself remains the more general separate source.

## Public inventory

1. `exists_negative_actual_twoSummand_partition`
2. `exists_positive_actual_twoSummand_partition`

There is one private helper, `ordinaryCentral_completed_partition`, which specializes the existing finite-partition theorem to two summands and invokes the genuine translation cancellations. Its temporary pointwise premise is explicitly derived in both public proofs from the two scalar identities.

## Remaining work

This source assembles actual bounded cuts and patches. It does not assert a small forward or reverse commutator, a uniform inverse, a kernel-rank conclusion, or a phase-slice inverse. Those require the actual component operator suppliers and the coefficient/weight estimates being handled separately.

The original directional ordinary operator must use its genuine unweighted directional Fredholm/right-inverse construction. An injective directional gauge is not treated as a two-sided equivalence. The final return to the original glued weight uses the existing smooth-gauge transport with its stated norm factor.

The frozen ancestors still have the explicitly recorded domain/binder elaboration obligations under active hosted repair. This owner uses explicit `Floer.openStrip`/`Floer.closedStrip`, declaration-local central chart/state binders, and literal ambient model expressions. Those source precautions are not compiler evidence.

## Source preservation

The source was assembled from exact retained source text and immutable GitHub files while the workspace was offline. No compiler or controller was run. The adjacent provenance file records the exact source digest and imported dependency pins. This research checkpoint changes only this owner and its documentation.
