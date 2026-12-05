# Original native profiles, concentration, classes and gluing convergence

Date: 5 December 2026. Contribution: `codex/paper-obligations-20261205`, [PR #9](https://github.com/gexahedron/unit-vector-flows-lean/pull/9). The concurrent stationary-index contribution at `8921ce5` is incorporated. All implementation changes in this contribution are additive.

## Mathematical outcome

The new proofs remove four geometric attachments close to the manuscript: full matching and sharp mass accounting for actual selected profiles; the genuine closed source-minus-chain class and its Maslov/energy identity; the missing empty-stage preglue class and energy comparison; and physical convergence of the original retained corrections. They retain the original ordinary family `P`, original `StageWeight`, full chord paths, original operators where an index occurs, and the same selected profiles or corrections.

These are 23 strictly checked Lean modules, including four exhaustive audits. They do not prove the conjecture unconditionally. The actual cross-ended Fredholm attachment, complete compactification, whole isolated-fibre finiteness, and coherent gluing collars remain unfinished.

## 1. Matched profiles with a sharp physical budget

`NativeSelectedStageProfileMatching` proves exterior and adjacent matching for the complete original chord paths of every supplied ordered exhaustive actual profile family. It uses the original moving cuts and neck matching; it does not assume the profiles are bubble-free. `NativeSelectedStageProfileNonempty` proves that empty exhaustive extraction forces eventual stationarity. Every nonstationary source sequence therefore has at least one profile.

The concentration modules construct actual first bubbles from the original concentration points. The existing geometric brane-area bounds give a physical cost of at least \(2\pi\) at each boundary concentration point and \(4\pi\) at each interior concentration point. Compact cores and shrinking concentration neighborhoods are made disjoint. The shifted windows of the different ordered profiles are then separated in the original source domain, so their mass is not counted twice.

For the same actual profiles \(p_i\), with filled strips \(v_i\), the result is

\[
\sum_i\bigl(E(v_i)+2\pi b_i+4\pi s_i\bigr)\le A,
\]

where \(b_i\) and \(s_i\) count their retained boundary and interior concentration points and \(A\) bounds the original source energies. This is a lower cost per retained concentration point, not a reconstruction or complete area accounting of its entire bubble tree.

The concrete theorem

`NativeStageConcentration.ordinaryStage_fixedIndex_matched_profiles_with_budget`

chooses \(\chi>0\) and \(B\ge0\) before the proper stage, full chord pair and source sequence. For each nonstationary sequence of strips whose actual original `selectedSection` derivatives have the same retained index, it constructs one strictly increasing subsequence, a nonempty finite ordered matched profile family and

\[
\sum_i\bigl(E(v_i)+2\pi b_i+4\pi s_i\bigr)
\le E(u_0)\le B,\qquad (N+1)\chi\le B.
\]

The exact cutoff \(E(u_0)\) follows from the already proved same-ended retained-index energy identity for every \(u_n\). The coarser \(B\) is kept separately. The bounded-energy producer covers every stage including the empty stage; the fixed-index producer uses the existing proper-stage retained-index API.

The light direct producer returns `NativeSelectedProfilesAlong`: strict subsequence, ordered centers, exhaustion and absence of concentration away from the finite sets, together with the original profile maps, full ends, native equation, finite energy, local value/gradient information and compact-mass convergence. It does not assert a new all-chart-jet extraction theorem. The adapter `ordinaryStage_ordered_profiles_matching_and_budget` applies to **any supplied original full `OrderedLevelsAlong` selection** and proves matching and mass on exactly its existing profiles, subsequence and centers. The prior stronger convergence clauses are not replaced.

## 2. A genuine closed class and exact energy defect

`NativeSelectedStageChainClass` telescopes the complete signed chord-end chains. For a source and matched finite profile chain, it constructs the literal original graph-labelled class

\[
q=\operatorname{pairClassMap}\!\left([u_0]-\sum_i[v_i]\right),
\qquad \partial q=0.
\]

Stationary profiles are permitted. `NativeSelectedStageChainMaslov` decomposes every such closed two-label class into actual lower and upper relative disc classes using vanishing ambient first homology. It evaluates the existing determinant-Maslov character as

\[
\mu_{\mathrm{det}}(q)=2\sum_e\deg_e(q).
\]

This Maslov integer is defined geometrically, independently of energy. `NativeSelectedStageChainEnergy` uses the actual final Hamiltonian frame and one endpoint gauge chosen before the source and components. The gauge terms and the physical Hamiltonian endpoint integrals telescope along the same complete chord chain. It proves

\[
E(u_0)-\sum_iE(v_i)=\pi\,\mu_{\mathrm{det}}(q).
\]

Class conservation, no-neck energy equality and a component index sum are not premises. Combining this identity with the constructed physical mass budget gives

\[
2\sum_i b_i+4\sum_i s_i\le\mu_{\mathrm{det}}(q).
\]

If this **closed geometric Maslov deficit** is below two, the retained concentration sets are all empty. Actual profile essentiality then makes every same profile nonstationary. The direct original-weight producer `ordinaryStage_fixedIndex_profiles_with_closedMaslov_budget` returns the matched witnesses, literal class equality, exact energy identity and sharp charge bound together.

The precise remaining analytic attachment is

\[
\mu_{\mathrm{det}}(q)
=\operatorname{ind}D_{u_0}-\sum_i\operatorname{ind}D_{v_i},
\]

where every derivative is the original retained `selectedSection` derivative at the original weight and the profile chord pairs may differ. The existing relative-index theorem compares strips with the same full ends. It does not supply this several-component identity. Therefore the geometric deficit hypothesis is not presented as a bound on the source Fredholm index, and the full bubble-control action remains Open.

## 3. Empty-stage and all-stage preglue classes and energies

The literal vertex-product preglue now has a simultaneous whole-graph neck estimate derived from its actual local charts. Its full physical tails then produce **one end-fixing longitudinal clock for the entire graph**. Actual graph-brane retractions yield a homotopy to the genuine sewn square that preserves the boundary supports and fixes both full exterior chord paths.

Radial contraction in the same original retained tube carries that homotopy to every state in its original region. For sufficiently long necks, every actual retained regional zero at every stage, including the empty stage, therefore has

\[
[g]=[u]+[v],\qquad E(g)=E(u)+E(v).
\]

The original integral graph exponent adds, the original monomial multiplies, and the recovered strip is nonstationary when either original component is nonstationary. These conclusions use the same `P`, `StageWeight`, retained frames, restored offset, moving trace planes, tube and literal native recovery.

A separate uniqueness theorem for the literal base preglue transfers its existing exponential residual estimate to **every** original restored presentation, including the retained base frames. This removes the missing base error-transfer obligation. It does not construct a uniform right inverse for that actual retained empty-stage operator or a base correction zero. Native product-chart regularity is already proved; its comparison with the retained restored operator and the required uniform inverse bound remain separate.

## 4. Physical convergence of the same original corrections

`NativeRestoredStageDisplacement` derives a uniform physical displacement modulus from the actual norm-preserving rotation frames and compactness of the entire sphere product and time interval. The existing uniform weighted Sobolev value theorem converts the **original correction norm** into displacement of the actual physical map. The original positive-rate exponential correction estimate therefore makes every retained correction uniformly close to its literal preglue center.

The exact outer formulas of that preglue give the two correct shifts:

\[
g_R(z-(R,0))\longrightarrow u(z),\qquad
 g_R(z+(R,0))\longrightarrow v(z).
\]

The value convergence is uniform on every compact subset of `Floer.closedStrip`, including both boundary lines, for arbitrary cofinal indexing filters. For every supplied whole cofinal natural-number sequence of the same corrections, `retainedStageCorrection_smooth_shifted_convergence` applies the existing genuine native C0-to-smooth theorem and obtains every physical chart derivative on the original compact chart windows. It introduces no derivative-convergence premise and takes no new subsequence.

This is a property of the original quantitative correction packets, including any packet at the empty stage. It does not construct the missing selected all-stage family, prove continuity or differentiability in neck length, provide exponential derivative rates, identify recovered indices, or construct a quotient collar.

## Blueprint consequences

The frozen graph structure, dependency arrows, positions, panel layout and manuscript are preserved. Exactly two application statuses change:

| Action | Previous | Current | Remaining input |
|---|---|---|---|
| `strip-gluing--stage-class-addition` | Open | Conditional | The same selected all-stage regional correction zeros on the common eventual range. |
| `gluing-convergence--proper-stage-physical-jets` | Open | Conditional | The same retained quantitative correction family with its original positive-rate bound. |
| `gluing-convergence--proper-stage-total-energy` | Conditional | Conditional | The existing complete correction-family construction; its base regional-zero energy property is now also proved. |
| `strip-gluing--stage-completed-correction` | Open | Open | Entire isolated-fibre finiteness and, when needed, the actual retained empty-stage uniform inverse/corrections. |
| `ordinary-index-two-bubble-control` | Open | Open | The original cross-ended Fredholm attachment and complete stable compactification. |
| `ordered-levels` | Formalized | Formalized | Its original full contract is preserved; new same-witness matching and mass support is attached. |

## Manuscript correspondence

The source-minus-chain decomposition and Maslov/area calibration implement **“Closed classes and relative indices”** and `eq:closed-labelled-area` in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. The exact \(E(u_0)\) cutoff and concentration accounting support its **“Fixed-index energy bounds”** paragraph. These compact native-stage results are not credited to the different noncompact cylindrical cross-block problem.

Independent review found no contradiction requiring a manuscript correction. The manuscript's use of bounded-energy compactness, regularity and index restrictions still has formal prerequisites to discharge. The paper is unchanged; the formalization does not pretend those prerequisites are complete.

## Verification and independent review

All **23** new sources passed strict Lean 4.36 checks with `-DwarningAsError=true`, stable before/after source, configuration and direct-import identities, and all five generated artifacts. Four exhaustive audits enumerate the actual originating declarations, including private and generated declarations; require the declared public theorem/definition names and kinds; and recursively reject every axiom outside `propext`, `Classical.choice` and `Quot.sound`.

| Package | Implementation origins | Declarations | Private/generated | Required public heads |
|---|---:|---:|---:|---:|
| Matching and physical concentration | 8 | 118 | 74 | 31 |
| Closed chain, Maslov, energy and charge | 5 | 76 | 41 | 24 |
| Base and all-stage preglue | 4 | 34 | 14 | 16 |
| Retained physical convergence | 2 | 37 | 25 | 10 |
| **Total** | **19** | **265** | **154** | **81** |

The public-head total is 77 theorems and four definitions. No `sorry`, `admit`, custom axiom or `unsafe` declaration was added. Three disjoint agents developed the profile, chain and base packages and cross-reviewed final exact sources; the chain author independently reviewed the root convergence package and base package. The corresponding source/import/output/log identities were independently rechecked.

The machine-readable [receipt](native-stage-profile-gluing.json) contains all source fingerprints, exact strict receipt/log links, complete origin and declaration inventories, review links, status changes and the retained limitations. Imported project artifacts were accepted only with matching source/configuration/direct-import/five-artifact fingerprints or rebuilt when needed. This is a strict replay of the 23 new roots and their exhaustive audits, **not a fresh whole-project compilation**.
