# Fresh external formalization audit and adapter assessment

Audit date: 2026-12-10. Original Jain source review: 08cf884729a8d1e4b99545643f33a60d35bae685; final integration baseline: 57721fb0fd8483fda57451baae12a994f5db7b20.

Recovery note: the prose was reconstructed after executor replacement, but all 15 original fresh GitHub source retrievals survived exactly in the tool store and are preserved under retrieved-sources/. Each contains the original content, blob SHA and URL. The external source manifest supplies their exact identities. This audit claims no wholesale current-tree verification where only particular files or metadata were refreshed.

**Result:** no newly imported external theorem eliminates an additional original geometric obligation with a smaller verified adapter. The actual nine-action reduction uses precise accepted in-repository ingredients and elementary applications on unchanged data. Existing external imports already accepted at the baseline are not counted again.

## Exact repositories and fresh pins

| Repository | Fresh reviewed head | Fresh files inspected | Consequence |
| --- | --- | --- | --- |
| TauCetiProject/TauCeti | 4b0afec38df9a891055cdc71ed90fb7b11f0df51 | Floer/Gluing, Operator/Splitting/ConstantRank, VectorBundle/Kernel, Connected/ProperRay, Path/Arc, toolchain | Useful general analysis/topology; closest geometric gluing theorem has substantial boundary/norm/witness adapters |
| google-deepmind/formal-papers | 7308d778fb017668cbed66cd6ebb2cd693f6d181 | UnitVectorFlow, README, toolchain | Jain conjecture is defined as a proposition and used as a hypothesis; not supplied as a proof |
| t4v1/damian_formalizare | 545ebb1a7d4c55299b1f59787a7ff0d4d703af27 | MorseFloer/Part2/Ch11 | Abstract continuation algebra assumes the geometric count relations that remain Open here |
| FormalCommons/symplectic-geometry | cc2945849ad6eddf7298e763fc1dfeee58a6873d | README and toolchain refreshed | No newly verified exact geometric replacement; fresh coverage is limited to these files |
| stevensivek/1-Manifolds | d69dbf558b0c9d9aabb37149a776186bd1c3d9b3 | README at pinned head | Classification requires the topology and separation structure still needing original-data attachment |
| harfe/fixed-point-theorems-lean4 | 93a3eed3364281a9dbf9652bb52356a8db65057c | README and toolchain | Brouwer/Kakutani do not provide a compact-convex self-map encoding of the Jain constraints |

TauCeti and FormalCommons are at Lean 4.37.0-rc1, while the target and freshly checked PaperLib toolchain are Lean 4.36.0. The fixed-point repository is at Lean 4.35.0. A version upgrade is therefore an extra compatibility task, not a free import. The target's exact pinned dependencies remain unchanged.

## 1. TauCeti Floer gluing

Source: [Gluing.lean at the reviewed head](https://github.com/TauCetiProject/TauCeti/blob/4b0afec38df9a891055cdc71ed90fb7b11f0df51/TauCeti/Geometry/Symplectic/Floer/Gluing.lean), blob 20c5fcef95e64e88cfe19d2a2b48bf71281a6cb4.

The principal declaration is TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add. It is a quantitative gluing theorem for periodic Floer cylinders in a finite-dimensional symplectic vector space. It uses its own Sobolev framework, supplied right inverses and exponential/asymptotic and nonlinear hypotheses.

The active Jain obligations retain Lagrangian strip boundaries, prescribed moving tracks, the original positive weighted completions, full parametrized chord carriers, manifold tube coordinates, physical phase normalization, and—in the disc case—scale-dependent measured source/target norms. The external theorem does not establish those identifications. It also does not give the original native class/weight readback or a same-selected-witness family by itself.

An adapter would have to prove boundary realization, weighted and measured estimates, literal derivative/right-inverse identification and native readback before using the general Newton argument. Those are material parts of the existing Open suppliers. The in-repository finite-family Newton theorem already takes the exact original weighted equations and heterogeneous configurations. Importing the external cylinder theorem does not reduce those suppliers and would introduce more interface work.

**Decision:** do not change the active route on this basis. No retirement credit.

## 2. Kernel and constant-rank APIs

Sources:

- [ConstantRank.lean](https://github.com/TauCetiProject/TauCeti/blob/4b0afec38df9a891055cdc71ed90fb7b11f0df51/TauCeti/Analysis/Normed/Operator/Splitting/ConstantRank.lean), blob 82108a1878ec8b064deada4f6ae59b04e218a2ed.
- [Kernel.lean](https://github.com/TauCetiProject/TauCeti/blob/4b0afec38df9a891055cdc71ed90fb7b11f0df51/TauCeti/Topology/VectorBundle/Kernel.lean), blob f3c167dc5ee0efb0a877d46b07bb00a856fe0c8c.

The constant-rank kernel/range parametrization statements assume finite-dimensional source and target. The original source is an infinite-dimensional Sobolev completion, so this is not a direct substitute for disc phase-slice continuity.

The Banach kernel-bundle construction is more general but takes an invertible combined operator A.prod q as input. It packages a splitting after the essential invertibility construction is supplied; it does not prove the missing original geometric premise.

For the disc deduction the useful local block is explicitly
B_epsilon x = (Dhat_epsilon x, ell(Lambdahat_epsilon x)).
Its base inverse is (y,k) -> Qhat_a y + k. Existing finite-dimensional left-inverse and Neumann inverse continuity APIs already suffice for this argument. The new external bundle package would add type conversions and a toolchain issue without removing a mathematical action.

**Decision:** use the explicit local block application with existing accepted analysis. No new external import credit.

## 3. Proper rays and one-manifold classification

Sources:

- [ProperRay.lean](https://github.com/TauCetiProject/TauCeti/blob/4b0afec38df9a891055cdc71ed90fb7b11f0df51/TauCeti/Topology/Connected/ProperRay.lean), blob 1e76c3a1422323167331187a77000a3b5bb31725.
- [Arc.lean](https://github.com/TauCetiProject/TauCeti/blob/4b0afec38df9a891055cdc71ed90fb7b11f0df51/TauCeti/Topology/Path/Arc.lean), blob cec3516d15e209334b3d79cfcbf84aafb8fc18e6.
- [1-Manifolds README](https://github.com/stevensivek/1-Manifolds/blob/d69dbf558b0c9d9aabb37149a776186bd1c3d9b3/README.md), blob 8d26974fafb304050e9c0bf95241f7cd26300c3e.

The proper-ray existence theorem uses locally compact, sigma-compact, Hausdorff, locally path-connected hypotheses and a noncompact-component condition. It yields an escaping path but does not by itself identify an injective reparametrization of the already chosen correction family with the exact original cofinal tails. The arc results in the inspected source assume the required injectivity. They are not a free loop-erasure operation preserving the gluing map.

The one-manifold classification yields a line or circle for the appropriate connected Hausdorff second-countable locally real space. To invoke it here one still has to attach the topology to the full original native index-one carrier, prove the same-carrier openness and ensure the specific corrected path has the required proper/collar properties. An abstract homeomorphic model does not automatically preserve the original count, endpoint labels, phase or tail-convergence criterion.

This inspection motivated a separate exact same-carrier topology proof, PR282, using original charts and existing local openness machinery. That source work has separate compiler/contract review and is not included in the nine-action mathematical application reduction.

**Decision:** no retirement by a bare appeal to external classification. Keep exact native topology/collar attachment unless separately proved and accepted.

## 4. PaperLib's unit-vector-flow file

Source: [UnitVectorFlow.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean), blob ff2bc0d34fefdc278b87a0336a5b1fe47561870c.

This file provides graph-flow definitions, invariance/transport results, easy cases and a proposition Graph.JainUnitVectorFlowConjecture. The declarations JainUnitVectorFlowConjecture.exists_isUnitVectorFlow and exists_sphere_flow explicitly take hJ : JainUnitVectorFlowConjecture. Defining the conjecture and deriving equivalent encodings does not prove hJ.

Even a cheap bridge between graph encodings would leave exactly that missing premise. The file therefore does not replace the target proof.

The repository README, freshly inspected at the same head (blob 8b53466c79c788d0c73766850b9fe1ef39d6a7e4), also makes clear that some larger developments use private axioms. A candidate theorem must be audited recursively through public, private and generated declarations; its exported name alone is not evidence of an axiom-free result. This audit does not indiscriminately reject the repository: accepted specific Newton/cocycle results already used in the target remain useful and are not counted twice.

Earlier project audits of annulus/interior-puncture removability and closed-cylinder compactness remain prior evidence, not a claim that every current source file was re-audited here. Those results do not directly supply the original Lagrangian boundary, changing-density, matched-bubble-tree or full collared class attachments.

**Decision:** no shortcut proof of Jain in the inspected file; no imported reduction.

## 5. Abstract Floer continuation algebra

Source: [MorseFloer/Part2/Ch11.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean), blob 1d46a6aa4febd772140206beb1a71845facfd4e9.

The inspected file develops transfer maps, chain-map identities, homotopy identities and induced homology algebra. Its ChainMapPairs, ChainHomotopyPairs and concatenation/count hypotheses encode the relevant geometric boundary-count relations. The transfer_chainMap and transfer_homotopy conclusions follow after those identities are supplied.

For the Jain project the difficult work includes the actual native compactified families, full count fibres, matching, class and index identities and precise same-selected-data readback. The abstract algebra does not establish those premises. Importing it would require adapters for the original finite fibres, coefficients, operators and map conventions and would not eliminate the geometric actions.

The existing in-repository ChainRetract already needs only the three original maps and three literal identities, with no global square-zero premise. Its constructor and selected end-block conjugation directly retire two duplicate algebraic application rows without adopting a new external Floer model.

**Decision:** reuse existing local algebra. No new external geometric credit.

## 6. Symplectic libraries and fixed-point alternatives

FormalCommons was freshly checked only at its README/toolchain and current head. Its current chart-oriented development does not, in those inspected sources, supply an exact full relative moving-boundary Floer compactification. Previous more extensive project surveys are not being presented as a fresh exhaustive search.

The fixed-point repository documents Brouwer/Kakutani developments. The Jain unit constraints are nonconvex. A valid route would require constructing a compact convex carrier and a self-map or correspondence whose fixed point yields every original vertex balance and every edge unit constraint, then proving the hypotheses and readback. No such reduction is supplied by the inspected repository. Replacing the geometric proof with the name of a fixed-point theorem merely moves the main missing mathematics into an unconstructed encoding.

**Decision:** these routes do not establish an overall reduction with verified adapters.

## Practical outcome and conventions

The external inspection sharpened the actual simplification: retain the original graph and analytic objects, apply the accepted heterogeneous Newton theorem directly, use a small explicit block-inverse argument for dependent disc normalizations, derive unbroken tails from the already accepted complete-chord lemmas, and transport the exact counted operators by the existing selected isomorphisms.

For manuscript conventions the standard sources consulted include Biran–Cornea on Lagrangian cobordism, Oh's monotone Floer papers and Maslov-two correction, Salamon's Floer lectures (pregluing/right inverses/quadratic estimates), and Wehrheim's compactification work. Use ordinary terms such as pregluing, right inverse, weighted Sobolev space, phase slice (defined as a normalization kernel), full parametrized Hamiltonian chord, and autonomous level (defined by longitudinally independent data). Formal implementation vocabulary such as reader or retained packet belongs in the evidence notes, not unexplained mathematical prose.

There is no claim of completion of the 74 remaining geometric constructions. Exact source/toolchain fingerprints and explicit adapter costs explain why superficially similar external theorems were not used to erase them.
