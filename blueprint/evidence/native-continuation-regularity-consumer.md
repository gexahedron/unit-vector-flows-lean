# Native continuation regularity: consumer handoff

This handoff describes proof source `96be1686e4efc73778bd77c122d1d2a6cccbaabd`. Independent native and action acceptance passed for this exact source in run 47818911528. See the adjacent native-continuation-regularity.json for exact proof, artifact and review bindings. Links below are relative to this document's repository location.

## Start with the retained packet and families

The public entry point is [RegularityPaper](../../JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean), in namespace `JainFirst.Pairwise.NativeSelectedContinuationRegularity`. Supply the original graph and boundary data, `Q` with its member witness `hQ`, window `W`, ordinary axes, local packet `F`, parameter `aL`, and the retained positive weight `δ`. The hypothesis `OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ` comes from the [common-weight construction](../../JainFirst/Pairwise/NativeCylindricalCommonWeightPicker.lean). Keep that witness and weight throughout consumption.

Each `PaperContinuation` value stores an actual continuation family `K`. Construct these families before selecting their regular parameter. Here the Lean variable `K` denotes the fixed admissible family. Its chosen datum is `K.family.data c`, which is the selected member called `K` in the blueprint action. Existing [compact family constructors](../../JainFirst/Unconditional/ContinuationData/Main.lean) and [retained moving-family constructors](../../JainFirst/Pairwise/NativeCylindricalSelectedComparisonRetained.lean) supply the relevant data. The selector adds no assumed regular member, countable atlas, or chart-construction premise to this paper-facing interface.

## Exact selection and quantifier order

`exists_oneParameter_for_paperContinuations_mem_ball` accepts a countable index type, a fixed collection `problems`, a centre `c₀`, and a radius `r > 0`. Its conclusion has the order

\[
\begin{aligned}
&\exists c\in B(c_0,r),\quad
\forall i,\quad\forall\text{ full input/output chords},\\
&\forall\text{ native solutions }u\text{ for }K_i.\mathrm{family.data}(c),\\
&\qquad\mathrm{NativeRegularAt}(c,u.\mathrm{map}).
\end{aligned}
\]

The chart and represented state are existential witnesses inside the final regularity predicate; they may depend on the solution. The parameter `c` is identical across all listed problems and endpoint fibres. There is no energy or index cutoff. The companion `exists_oneParameter_for_paperContinuations_mem_open` allows any prescribed nonempty open set.

Fix the collection before invoking the theorem. A subsequently chosen family, or an uncountable collection of all possible endpoint parameters, is outside this conclusion. Full endpoint finiteness is discharged by the case-specific proofs. The [global argument](../../JainFirst/Pairwise/NativeSelectedContinuationRegularityGlobal.lean) derives second countability from the actual carrier inside `HilbertParameters × C(ChordInterval × ChordInterval, M)` and obtains countable coverage from it.

## The nine stored paper cases

For compact families, `CompactContinuationFamily Pminus Pplus` lists the negative end/output first and positive end/input second. Track these Lean names when matching the paper's end notation. In the table, `Physical i` and `Final i` denote the original physical and final-frame cylindrical data.

| Constructor | Retained problem |
|---|---|
| `ordinary` | `K` between `Pminus.data s` and `Pplus.data s`, on the vertex/stage pair, including the empty stage. |
| `compactPhysical` | `K` between `Physical i` and itself on its original compact pair. |
| `compactFinal` | `K` between `Final i` and itself, with the actual final-frame lower brane. |
| `ordinaryToIncoming` | Negative `P.data s`, positive `Physical (s,false)`, with their common compact boundary pair. |
| `incomingToOrdinary` | Negative `Physical (s,false)`, positive `P.data s`. |
| `selectedCompact` | Negative `Q.data pminus i`, positive `Q.data pplus i`; the two retained parameters may differ. |
| `ordinaryToSelectedIncoming` | Negative `P.data s`, positive the actual selected member `Q.data p (s,false)`. |
| `selectedIncomingToOrdinary` | Negative `Q.data p (s,false)`, positive `P.data s`. |
| `selectedMoving` | Either direction `forward` over `retainedData hQ W p s b`, for `edge ∉ s`, with the buffered moving lower track and original fixed upper brane. |

The [selected compact predicates](../../JainFirst/Pairwise/NativeSelectedContinuationRegularityCompactSelected.lean) quantify over the actual full chord carriers of `Q.data p i`; their spectral and rate witnesses come from that same member. The [moving predicate](../../JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean) retains the complete datum indexed by `p,b`, its complex structure, and the prescribed tracks. Here `p`, `pminus`, `pplus`, and `b` are already fixed endpoint/member parameters. The newly selected `c` is the auxiliary continuation parameter. Both moving directions can be included as separate problems using the same retained member.

## What the regularity witness supplies

[RegularityData](../../JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean) defines `NativeRegularAt` by an actual retained chart `C` and a state `x` in its weighted space `StripW1p δ C.planes 4`. Unpacking it supplies:

- membership of `(x,c)` in `C.stateDomain` and of `x` in `C.tube.core`;
- literal equality `C.tube.map x = u.map`, together with `C.sectionMap (x,c) = 0`;
- Fredholmness and surjectivity of the state derivative at fixed parameter, `fderiv ℝ (fun y ↦ C.sectionMap (y,c)) x`;
- equality of that operator's Fredholm index with `C.stateLinearization.index`.

The retained chart contains the original full end paths, moving boundary supports, boundary tangent-plane readouts, smooth section on its open spatial region, and coefficient evidence identifying the section with the weighted physical continuation operator. The tube theorem `core_subset_region` places the returned state in that open region, where the stored section smoothness applies. Its zero homeomorphism reads back the same parameter and entire native map. Thus the regularity witness belongs to the original equation and full endpoint fibre.

The chart's centre can differ from `(c,u.map)`. Preserve the returned `C,x` when applying subsequent operator or index results. In [RegularitySelection](../../JainFirst/Pairwise/NativeSelectedContinuationRegularitySelection.lean), derivative continuity and the Fredholm perturbation theorem retain the centre's index in this chart, and transversality supplies surjectivity there. A homeomorphism of zero sets, or a separately selected chart at the same native map, does not transfer derivatives. A consumer choosing another chart needs the appropriate differentiable transition or operator-conjugacy argument.

## Fix the energy-control ball before selection

Choose `r > 0` first, then select `c` in `B(c₀,r)`. Its norm is bounded by `‖c₀‖ + r`. The [retained moving curvature estimates](../../JainFirst/Pairwise/NativeCylindricalSelectedComparisonRetained.lean), `retained_family_curvature_bound` and `_on_ball`, provide an allowance from `B₀ + B₁ ‖c‖` on the family's already proved common confinement window. The [general energy consumer](../../JainFirst/Unconditional/ContinuationData/ConsumerFit.lean), `uniform_energy_bound_on_ball_of_admissible`, connects a bounded parameter ball to energy once its stated confinement and area-limit hypotheses are supplied.

Keep the chosen `K` and `c` when using these estimates. Curvature control alone does not establish a geometric-area bound at fixed index. Likewise, a common regular parameter for countably many problems does not automatically give a common numerical energy bound across that collection. For the paper's finite collection, combine the relevant established bounds by taking a finite maximum.

## Downstream obligations and paper correspondence

Later constructions should carry `K`, `c`, `δ`, the complete chords, native maps, and relevant chart witnesses explicitly. The remaining work has distinct outputs:

- Relative homotopies: construct the required parameter families with the chosen continuation members on their prescribed faces, literal identity faces, and the same selected comparisons at separated-neck limits.
- Energy and index: identify the retained operator's numerical/relative Maslov index, prove the geometric-area comparison and limits, and supply uniform total curvature control over the entire homotopy, including long necks.
- Compactification: establish compactness up to the required breakings and bubbles, with parameterized regularity and dimensional exclusions for those families.
- Gluing and counts: construct the relevant collars and matching, prove finiteness and weighted boundary identities, and attach the resulting maps and inverse homotopies to the same endpoint complexes.

The correspondence is with [paper §3](../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), especially “Fixed boundary structures,” “Fixed-index energy bounds,” and §3.1's moving comparison. Its detailed comparison paragraph retains the selected complex structure, permits auxiliary Hamiltonians, and adds a bounded curvature allowance to geometric area. The formalized selector follows that arrangement.

An earlier overview sentence in §3 called the moving comparison unperturbed. Session `f785` has committed the correction in [draft PR #67](https://github.com/gexahedron/unit-vector-flows-lean/pull/67): the planar collar bounds geometric area uniformly in the neck length, and the permitted auxiliary Hamiltonians contribute a separate uniform curvature allowance. At this handoff's preparation, that draft remains unmerged. This handoff changes no manuscript text and identifies no additional mathematical mismatch in the selector's scope.
