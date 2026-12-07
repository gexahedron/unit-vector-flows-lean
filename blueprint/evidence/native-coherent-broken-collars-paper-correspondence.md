# Bounded manuscript–native correspondence review

## Baseline and conclusion

This is a **source review**, not new compiler or artifact acceptance, and not certification of the whole paper. The inspected proof is [`741b091ae7a445dc41242451fb82e522883c4811`][proof]; the coordination/main snapshot is [`f163bb460f593c52a284b0abbe7ceeced2380bbf`][main]. The current [v2 manuscript][paper] has SHA-256 `405d8083aa46f7c11112744601c1a72f294a76b1f876fde152aaddbc06bff739` and Git blob `68acd4b142acd2c3823588b93c57871e5c674363`. Its bytes and the principal convention adapters were checked identical at these two commits. Older reviews quote an earlier manuscript hash; this review reads the current text.

**Conclusion:** the inspected strip arrows, local height flow, signed classes and index formulas correspond through existing convention translations. No mathematical discrepancy requiring a manuscript amendment was established. The remaining coverage and compactification obligations must still be proved for the original selected objects.

## Coordinates and endpoint order

The manuscript’s discussion before `eq:pair-square` defines $x\to y$ by negative end $x$, positive end $y$, with matrix row $y$, column $x$. The [native strip][strip] instead names its positive end `input` and negative end `output`. The dictionary is:

| Quantity | Paper-to-native identification |
| --- | --- |
| Longitudinal and time coordinates | Same $s,t$ |
| Paper strip $x\to y$ | `Strip D y x` |
| Negative endpoint $x_-$ | `output` |
| Positive endpoint $x_+$ | `input` |
| Paper count matrix | Transpose of the raw native count matrix |

This does not reflect the physical strip. [StripDomain][domain] defines the increasing compactification $(1+s/\sqrt{1+s^2})/2$; [StripParameterTopology][limits] proves its limits at both infinities. `atOutput` and `atInput` impose the complete parametrized chord maps at the corresponding edges. No replacement chord or $s\mapsto-s$ is used.

## Hamiltonian sign and the actual height flow

The manuscript declares $\iota_{X_H}\omega=-dH$ and $u_s+J(u_t-X_H)=0$. The pinned [TauCeti definition and contraction theorem][hamiltonian] use $\omega(X_K,v)=dK(v)$. Therefore the same physical field uses $K_{\mathrm{native}}=-H_{\mathrm{paper}}$.

For the actual local height datum this is implemented: [firstSphereHeightHamiltonian][height] is $-\varepsilon(u_1)_x$, whereas `lem:local-clean-circle` uses $+\varepsilon(u_1)_x$. [firstSphereHeight_vectorField][flow] identifies the native field with rotation generator $(-\varepsilon,0,0)$; `firstAxisRotation` and `piHeightFlow_coordinates` identify its flow with rotation through $-\varepsilon t$, exactly the paper’s flow. The native equation is consequently the same physical equation.

The existing [energy adapter][energy], `trineContinuation_energy_eq_classArea_negativeHamiltonianConvention`, assumes the native Hamiltonian equals $-K(t,p)$, independent of the longitudinal coordinate, with cylindrical almost-complex ends and the stated endpoint hypotheses. Write $A_K(x)=\int_0^1 K(t,x(t))\,dt$ for its actual Hamiltonian endpoint integral. The theorem concludes

\[
E(u)=\operatorname{Area}([u])+A_K(\mathrm{output})-A_K(\mathrm{input}),
\]

matching the corresponding specialization of `eq:continuation-energy`. For the autonomous height Hamiltonian and its constant chords, these integrals reduce to the endpoint height values. This verifies the actual height choice and that conditional adapter; it does not assert an implemented convention equivalence for every possible Hamiltonian family.

## Signed classes, weights and indices

[StripClassCore][class] constructs the class from the two oriented square triangles and labelled sides. The [ambient boundary calculation][boundary] leaves right minus left as the vertical contribution. Under the endpoint dictionary this is $e_{\mathrm{input}}-e_{\mathrm{output}}=e_y-e_x$, as in the manuscript’s discussion of open classes. [StripQuotientClass][quotientclass] preserves this class under translations. The readback changes neither class orientation nor coefficient weight; it requires no inversion of the weight.

[TrineSpatialSectionHasIndex][index] explicitly requires the derivative of the original section, its Fredholm property and its declared index. The definition does not itself supply those witnesses. The [relative-chain theorem][relativeindex], `exists_trineHeight_family_uniform_relativeChain_energy_index`, proves

\[
E(u)-\sum_iE(v_i)=\pi\left(m-\sum_i m_i\right)
\]

for the exact first-height Hamiltonian, roundness near the canonical endpoints, a retained before-datum cap with $0<\delta<\kappa$, certified tails, actual section-index witnesses and matched full chords. Its carrier is `Fin (N + 1)`, so $N=0$ gives one comparison strip with the same ends. This has the sign of the manuscript’s fixed-end index–energy identity. It is not an unrestricted index theorem for arbitrary strip data.

## Existing matrix adapters

[NativeCylindricalDiagonalCounts][matrices] explicitly documents both conventions. Its general `increasingIsolatedMatrix_eq_transpose` and ordinary `stageIncreasingMatrix_eq_transpose` use the identical native `IsolatedStrip` carrier and every original weight. The general construction applies beyond cylindrical targets despite the module name. [nativeHeightFiniteMatrix][heightmatrix] uses raw native rows and columns, so its paper readback is the transpose under the displayed chord labels. These adapters resolve the indexing difference; they do not prove any unfinished geometric boundary identity.

## What the coherent collar contributes

The [selected trine attachment][selected] retains the original packet, positive weight/rate, original cap and one coherent family $C$. The [ordinary and trine assembly][assembly] constructs one common later positive neck for the complete original finite carriers. The [collar structure][collar] gives a homeomorphism from $(0,1/N)$ onto an open subset of the original unbroken native translation quotient, with literal representative $C.\mathrm{nativeStrip}$ at $R=1/t$, unchanged signed class and exact energy sum. [StripTopologyCore][topology] fixes that topology from the actual compactified maps before quotienting.

An open punctured range does not yet identify a compactified boundary point. [NativeEndGluingAcceptance][acceptance] additionally demands actual original Sobolev/frame realizations, eventual coverage of arbitrary `FullConverges` sequences and the exact parameter-zero equivalence. Disc collars, overlap coherence, compactified one-manifold structure and parity remain separate. The coverage bridge must retain the same tube, inverse range, phase normalization and correction radius; small continuous values can feed the existing a priori uniqueness estimate, but the needed arbitrary-sequence membership is not supplied by the collar alone.

## Literature applicability and access limits

The native local-S target is compact: [TrineProduct][target] is three unit spheres, while [globalTrine and globalEquators][branes] are proved compact embedded Lagrangian supports. [TrineArcLabels][labels] supplies their actual smooth boundaryless branes. Local coordinate tubes do not replace these by noncompact branes.

[Robbin–Salamon 2001][rs], §1, Hypothesis H and Theorems A/B, pp. 576–577, supplies asymptotic results. Under the stated compactness, closed transverse totally real boundary and compatibility hypotheses, Theorem A relates finite energy, end convergence and exponential decay; Theorem B refines the leading asymptotic behavior. These are not gluing-collar theorems. Applying them to a Hamiltonian presentation still requires the appropriate physical/gauge dictionary.

[Biran–Cornea 2013][bc], §3.1, uses finite-energy strips modulo real translation. Remark 3.2.1 permits the noncompact extension under a common compact-image bound; §4.2 supplies planar confinement in the cylindrical setting. The manuscript explicitly gives `lem:horizontal-window`, applies one common rectangle to the required strips/comparisons, and retains an energy/curvature allowance uniform as necks grow (lines 1041–1119, 1220–1226 and 1341–1364). No noncompactness mismatch was established by this comparison.

The independent literature review retrieved only metadata/abstracts for [Oh 1993][oh93] and [Oh 1995][oh95], despite targeted searches. Their full gluing hypotheses were therefore not independently verified. The manuscript’s general references do not themselves identify every hypothesis with the native topology, chosen weighted realization or full-building convergence. This note supports a bounded source correspondence; it supplies no global proof certification, action-status change or fresh compiler acceptance.

[proof]: https://github.com/gexahedron/unit-vector-flows-lean/tree/741b091ae7a445dc41242451fb82e522883c4811
[main]: https://github.com/gexahedron/unit-vector-flows-lean/tree/f163bb460f593c52a284b0abbe7ceeced2380bbf
[paper]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex
[strip]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripCore.lean#L62-L85
[domain]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripDomain.lean#L39-L41
[limits]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripParameterTopology.lean#L33-L45
[hamiltonian]: https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Symplectic/Hamiltonian/Manifold.lean#L408-L419
[height]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineEndpointHessian.lean#L37-L40
[flow]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineHeightChords.lean#L50-L139
[energy]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineContinuationClassArea.lean#L69-L93
[class]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripClassCore.lean#L43-L81
[boundary]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/StripCompactnessStripClassesCore.lean#L91-L108
[quotientclass]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripQuotientClass.lean#L29-L79
[index]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineSpatialSectionHeightFredholm.lean#L68-L85
[relativeindex]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineHeightRelativeChainIndex.lean#L34-L59
[matrices]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/NativeCylindricalDiagonalCounts.lean#L9-L94
[heightmatrix]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/NativeHeightFiniteVertex.lean#L101-L112
[selected]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/NativeTrineCoherentCollarSelected.lean
[collar]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/NativeTrineCoherentCollar.lean#L59-L135
[assembly]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/NativeCoherentBrokenCollarAssembly.lean
[topology]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Floer/StripTopologyCore.lean#L22-L33
[acceptance]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/NativeInterface/V2/Gluing.lean#L34-L71
[target]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/TrineTopologicalCore.lean#L17-L18
[branes]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineGlobalEmbeddings.lean#L119-L141
[labels]: https://github.com/gexahedron/unit-vector-flows-lean/blob/741b091ae7a445dc41242451fb82e522883c4811/JainFirst/Pairwise/TrineArcLabels.lean#L33-L66
[rs]: https://www.numdam.org/article/AIHPC_2001__18_5_573_0.pdf
[bc]: https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf
[oh93]: https://doi.org/10.1002/cpa.3160460702
[oh95]: https://doi.org/10.1002/cpa.3160481104
