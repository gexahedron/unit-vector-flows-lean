# Fixed-index continuation energy referee

## Verdict

**Endorse the homotopy fixed-index-energy action as a conditional corollary of its existing inputs, with the cross-neck relative-index attachment made explicit. Do not prune the complete nine-constructor fixed-K action merely from the cylindrical producer.** Constructor 9, `selectedMoving`, is the same corollary for either direction. Constructors 1–8 require a compact, full-chord corrected-area/class attachment that the literal cylindrical producer does not state. Their existing curvature allowance and topological calibrations make the expected result plausible and reduce the residual to a precise comparison, but do not by themselves establish that comparison on their actual continuation solutions.

This is a mathematical/source-scope referee verdict, not a new compiled theorem, Formalized promotion, or independent acceptance of unexecuted source. I did not consult another model or agent. I do not claim a geometric counterexample to the expected compact Floer energy theorem. The negative part is a failure of the proposed direct deduction at its currently cited scope.

## Exact original contracts

The homotopy node quantifies over each full ordered chord pair `(x,y)` and integer `k`, then over **all** nonnegative necks and solutions whose original fixed-neck state derivative has index `k` at the retained weight. Its own assumptions explicitly demand one correction constant uniform on the preassigned parameter ball, the same actual capped/collared classes and the actual index–Maslov attachment. One retained relative parameter `c*` is used everywhere; its norm is inside the ball selected before the neck.

The fixed-K node covers the full selected continuation carrier, not just cylindrical comparisons. Its assumptions explicitly warn that ordinary degree–energy estimates support only already identified autonomous pieces. Its selected continuation source has nine constructors, eight compact and one moving. I preserve the exact two target contracts, the two open producer contracts and the relative regularity contract below; no statement, status, witness, prerequisite or active graph is edited by this report.

## The homotopy deduction

Fix the original graph, proper stage (including the protected base stage where required), retained member `A`, full ordered endpoints `x,y`, positive weight `δ`, selected comparisons and their two parameters, the preassigned positive-radius ball, and the one selected relative parameter `c*` in that ball. Fix an integer `k`. Let

\[
\mathcal F_k=\{(T,u):T\ge0,\ u\text{ is an actual }H_{T,c_*}\text{ strip from }x\text{ to }y,
\ \operatorname{ind}_\delta D_u=k\}.
\]

If this fibre is empty, choose `E_k=0`. Otherwise choose **one reference `(T₀,u₀)` from this entire fibre**, not a separate reference at each neck. This existential reference does not change or reselect `A`, a comparison, an endpoint, a perturbation parameter, `δ`, or any original family.

Write `B_u` for the *same* original collared class used by the producer and let `d` be its original total graph-degree character. The exact relative attachment needed from `cylindrical-comparison--actual-index-attachment` is

\[
\operatorname{ind}_\delta D_u-\operatorname{ind}_\delta D_{u_0}
=\mu(B_u-B_{u_0}). \tag{H-index}
\]

Here both state blocks are evaluated at their own fixed necks, but in the identical original weight and endpoint convention; the Maslov character on the right is one common actual collared character. The accepted full-product geometric calibration gives

\[
\mu(B_u-B_{u_0})=2\bigl(d(B_u)-d(B_{u_0})\bigr). \tag{H-degree}
\]

Consequently `d(B_u)=d(B_{u₀})` on this fixed-index fibre. The energy producer supplies one `C` independent of `T` (and uniform on the fixed relative-parameter ball), so

\[
E(u)\le2\pi d(B_u)+C=2\pi d(B_{u_0})+C.
\]

Choose `E_k=max(0,2πd(B_{u₀})+C)`. This proves exactly the quantified energy assertion. No compactness, regularity-derived energy cutoff, finite number of strips, or uniformity over unbounded relative parameters is used. Relative regularity is needed only to supply the retained admissible `c*`; the energy argument does not infer a state index from surjectivity.

The integer `k` does **not** determine an absolute degree with zero offset. It determines degree *differences* after the original index/class attachment. The single reference fixes the endpoint/family offset. The correct proof neither writes `d=k/2` nor claims a reference solution exists at zero neck or at every neck.

### Why the cross-neck step has actual source scope

`ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean:103`, `selectedRelativeContinuation_actualCollaredArea_eq_originalDegree`, permits two independent `T,T'≥0`, two independent relative parameters and two actual solutions with the same full input/output chords. It evaluates the actual collared signed difference, not a class in a larger coefficient label. Its packet-weight capped version begins at line 140.

`ContinuationCollaredMaslov/SelectedRelativeApplication.lean:80`, `selectedRelativeContinuation_geometricMaslov_of_originalPacketWeight`, likewise chooses one original chart pair before **both** independent nonnegative necks and relative parameters. The cap records, actual maps and full endpoints remain fixed. `ClosedDifference.lean:76,98` supplies the exact closed difference and cancellation of the same endpoint correction chains, even when the interior clocks and continuation data differ.

`ContinuationCollaredMaslov/GeometricMaslov.lean:37` decomposes the full closed difference into both genuine label-disc classes, retaining every factor. The Maslov character must be the one with the actual tangent-plane readbacks; `NativeSections.lean:55,98` explains why matching those readbacks identifies it. One may not replace it by an arbitrary section datum. Combining both actual factor Maslov/degree calibrations gives (H-degree); merely saying “the collared Maslov character exists” would be insufficient. The lower vertex and upper stage normalizations are `MixedStageVertexMaslovDegree.lean:122` and `MixedStageStageMaslovDegree.lean:82`; the upper trace factor obeys `NativeCylindricalTraceMonotonicity.lean:228` and its physical area/Maslov identity. The closed actual area/degree formula itself is `ContinuationCollaredAreaDegree/Core.lean:79,108`.

`NativeRelativeContinuationMovingCorrectionBound.lean:206` gives the ordered analytic correction uniformly for every nonnegative neck and every relative parameter in the preassigned closed ball. The result is a bound on the same Hamiltonian end-integral difference minus integrated curvature, not an unrelated family estimate.

Thus I find no additional analytic input for this homotopy corollary **once the still-open actual energy and actual-index producers deliver their stated same-class, all-neck scope**. This report does not close either of those producers.

### A scope test that rules out a misleading proof

If one weakens (H-index) to an index-difference statement only between strips at the *same* neck, the deduction fails. The abstract data `T=n`, `ind=0`, `d=n`, `E=2πn`, with one strip at each integer neck, satisfy a uniform degree-energy bound and every within-neck comparison vacuously, but have no uniform fixed-index energy bound. This is not a counterexample to the actual collared geometry; it isolates the missing cross-neck offset normalization in such a weakened argument. The full actual-index attachment must forbid this neck-dependent offset.

## All nine fixed-K constructors

The actual source is `NativeSelectedContinuationRegularityPaper.lean:63–86`; its regularity predicate dispatches all nine cases at lines 90–102. “Compact” below means target `(Dart E → UnitSphere)`, not the noncompact cylindrical target.

| # | Constructor | Literal retained data and carriers | Cylindrical producer covers it? |
|---|---|---|---|
| 1 | `ordinary` | `K : CompactContinuationFamily (Pminus.data s) (Pplus.data s)`; fixed graph vertex/stage branes; full ordered chords; all stages including `∅` | No |
| 2 | `compactPhysical` | `K : CompactContinuationFamily (Physical i) (Physical i)`; graph vertex and actual physical trace-end stage brane | No |
| 3 | `compactFinal` | `K : CompactContinuationFamily (Final i) (Final i)`; the actual Hamiltonian-image lower vertex brane and trace-end stage brane | No |
| 4 | `ordinaryToIncoming` | retained ordinary member to original physical incoming compact end; original full endpoint paths | No |
| 5 | `incomingToOrdinary` | reverse of case 4, with the same fixed compact brane supports | No |
| 6 | `selectedCompact` | `K : CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)` with independent original parameters | No |
| 7 | `ordinaryToSelectedIncoming` | original ordinary member to the supplied selected incoming `Q.data p (s,false)` | No |
| 8 | `selectedIncomingToOrdinary` | reverse of case 7, retaining the supplied parameter and ends | No |
| 9 | `selectedMoving` | exact retained cylindrical member `retainedData hQ W p s b`, its selected comparison family, and `forward : Bool` | Yes, for both directions |

Cases 1–8 retain arbitrary original Hamiltonian chords; their definitions do not replace them with constant endpoint maps. Case 3 has its own moved lower brane, which cannot be replaced by the physical lower brane. Distinct endpoint data in cases 1 and 6 cannot be identified merely to fit a fixed-Hamiltonian theorem. The ordinary regularity source explicitly includes the empty stage; the autonomous retained-stage energy theorem excludes it, so that autonomous theorem also cannot discharge the all-case continuation obligation.

For case 9, the same fixed-end reference proof works at the one fixed selected K. `SelectedApplication.lean:92,124` supplies the actual area/degree comparison, the corresponding collared-Maslov selected application uses the same class, and `NativeRelativeContinuationMovingCorrectionBound.lean:233` supplies the actual one-way correction allowance. The original chosen parameter has finite norm; choosing an allowance radius containing it does not reselect that parameter. No round-trip neck is involved in this fixed-K subcase.

## The precise compact residual

For each fixed compact K and full ordered pair `(x,y)`, let

\[
q_K(u)=\int H_+(x)-\int H_-(y)-\int_{\mathrm{strip}}\kappa_K(z,u(z)).
\]

The existing admissible family already gives a finite bound on `q_K` for the selected member. `ContinuationData/ConsumerFit.lean:580` bounds curvature on every fixed parameter ball and compact target. Here the whole sphere-product target is compact, and the selected parameter lies in some finite-radius ball without any new selection. The end integrals are fixed on a fixed ordered pair; the original finite chord carriers also permit a finite maximum if the desired conclusion is uniform over all full endpoint pairs of this one K. No new long-neck estimate is required for these cases.

The compact attachment still needed for the proposed deduction is a same-original-strip comparison of the form

\[
\bigl(E_K(u)-q_K(u)\bigr)-\bigl(E_K(v)-q_K(v)\bigr)
=\Omega_K\bigl(B_K(u,v)\bigr)
=\pi\,\mu_K\bigl(B_K(u,v)\bigr), \tag{K-area}
\]

where `B_K(u,v)` is the actual closed labelled difference for these *full original chords and genuine branes*, and where the pending actual-index attachment supplies

\[
\operatorname{ind}_\delta D_u-\operatorname{ind}_\delta D_v
=\mu_K\bigl(B_K(u,v)\bigr). \tag{K-index}
\]

Given (K-area) and (K-index), no further energy analysis remains: if the fixed-index fibre is nonempty, choose one reference `v` in it; then `E_K(u)-q_K(u)=E_K(v)-q_K(v)`, hence

\[
E_K(u)\le E_K(v)-q_K(v)+\sup q_K.
\]

Use the maximum with zero; use zero in the empty fibre. References can be chosen for each full ordered pair, and a finite maximum gives a whole-carrier bound whenever required. None of these references selects a different K, chord, weight, frame or perturbation.

The topological half is well supported: `NativeStageClosedArea.lean:132,150` evaluates the same closed compact labelled classes by `2π` times their original total degree; the vertex/stage determinant calibrations supply the same normalization for the genuine geometric Maslov character. Hamiltonian image invariance is needed for the moved lower brane in case 3. These facts do not on their own assert the first equality of (K-area) for an arbitrary compact continuation with its full nonconstant ends.

### Why the existing ordinary and generic formulas cannot be silently substituted

`MixedStageSelectedEnergyDegree.lean:239` compares `u v : Strip P input output` of one **autonomous strip datum P**. Its proof explicitly uses `chordFinalFrameStrip` for that same P. The continuation constructors instead give `ContinuationStrip (K.family.data c) ...`, possibly joining two independent endpoint data, with a longitudinally varying Hamiltonian and a nonzero curvature correction. It is not a type-correct or mathematical application of that theorem to substitute those continuations for autonomous strips.

`NativeSelectedStageFixedIndexEnergy.lean:160` gives an autonomous energy/index difference for the *same retained selectedSection*, original P and positive StageWeight, and only nonempty stages. It does not identify a continuation state operator with that selectedSection or cover its protected empty stage.

There is a useful broader formula at `HamiltonianImageContinuationClassArea.lean:157`, `ContinuationStrip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian_add_curvature`. It constructs the cap representatives and includes the genuine curvature integral. However, its explicit hypotheses include `hendMinus : ∀ t, output t = xMinus`, `hendPlus : ∀ t, input t = xPlus`, and centred symplectic charts simultaneously straightening both labels. The nine-constructor compact contracts retain full paths and do not supply those constant-end equalities. A full-chord difference theorem, or a proved gauge/capping transport that keeps their actual data and class, would fill this gap; replacing an endpoint path by its initial point would not.

`ContinuationEnds.lean:128,156` constructs the analytic improper area and its correction, but deliberately leaves its identification with a geometric relative class separate. `LabelledLaurentArea.lean:51,63,79` proves the abstract reference/offset and bounded-correction deductions, but explicitly takes the area/class comparison and bounded correction as hypotheses. It is an excellent algebraic pattern for the final corollary and does not discharge (K-area).

I have not proved that no other source anywhere could supply this compact bridge. I inspected the cited producer contracts, their actual nine-case continuation consumers, the accepted ordinary graph area/degree and Maslov formulas, the actual collared selected/relative applications, the admissible correction bridge and the generic curvature-aware class-area theorem. At that checked scope, (K-area) on the original full compact carriers remains an attachment, not an already demonstrated direct consequence of the cylindrical producer. The expected compact result may require only a short geometric/capping argument, but that argument should be written and reviewed before deleting the complete action.

## Recommended simplification scope

The parameter fixed-index-energy node can be archived as a proved-on-the-page conditional corollary, with its consumers wired to the same actual energy producer, the same cross-neck actual-index attachment and the same retained relative-parameter selection. This is pruning of a derived obligation, not Formalized promotion of either still-open producer. Preserve the reference argument and (H-index)/(H-degree) in the reconstruction notes.

Do not delete `continuation-maps--fixed-index-energy` for all nine constructors solely by the same citation. Either retain that node with the compact residual (K-area) stated precisely, or first supply/review the full-chord compact comparison for cases 1–8 and the actual compact index attachment. The selected-moving subcase can be recorded as derived without pretending that it covers the compact cases. No new selected datum, all-stage energy cutoff, or wide record wrapper is justified.

## Provenance and exact source bindings

Author/referee: `/root/trine_artifact_review`, 2026-12-10, at parent `/root`'s request. Reasoning in this report is this referee's own; no external model, Astra consultation, subagent, compiler, cache copy, CI job or remote dispatch was used. PR185 control authorship is unrelated to this new source-scope verdict and confers no acceptance here. Only this report file and its parent directories are created. No canonical blueprint/source file, commit or push is changed.

Read baseline: commit `1d8a17ec916043f8c7684540c8d99a6339b47725` in branch `codex/native-proof-simplification-round2-20261210`, isolated reconstruction checkout. Each file below was rechecked byte-for-byte against that exact Git commit before preservation. Open producer statuses remain Open. These hashes bind what was read; they do not newly accept uncompiled modules.

```json
{
  "JainFirst/Floer/ContinuationEnds.lean": "2bf630a8705f44cdaf8b12663e8c94fd74747e56dacdd1d271943deb0de7a398",
  "JainFirst/Pairwise/ContinuationNativeClassArea.lean": "b9616da6a72dcced608cdceac131bf2da08331da4bdb2f74d4ea8fdc42dc8f0f",
  "JainFirst/Pairwise/HamiltonianImageContinuationClassArea.lean": "7314dc0d8a4c275d4c1f6397e1ba4574ff05957032efa9e5955d73cb4a9a05d6",
  "JainFirst/Pairwise/LabelledLaurentArea.lean": "ee659e29849c13f55b9bbc4d19d9cd95f4c42e7a77733c978ce8d555bce13b48",
  "JainFirst/Pairwise/MixedStageSelectedEnergyDegree.lean": "314568d4704e1fd996ef6f1f535b379a742665c46b2581a821bcef62df527c2e",
  "JainFirst/Pairwise/MixedStageStageMaslovDegree.lean": "5e1d2bed81d1ce3eaa53694b76c0999d2a02e3190f897b3df73647cb1aa5ef61",
  "JainFirst/Pairwise/MixedStageVertexMaslovDegree.lean": "94d881195cb6c7838c6ab8bd37b13d20d39d49a6918edf12bb4cccaf63a0d41f",
  "JainFirst/Pairwise/NativeCylindricalTraceMonotonicity.lean": "e370bfed1880eddf23da4baaa0328f1c6dc5be1542e9573e1fc29aeca445d8d1",
  "JainFirst/Pairwise/NativeRelativeContinuationCompactCorrectionBound.lean": "d628c0b092d87222db910ff483006f81a4cdde55784189e6efa20303db7aa9c9",
  "JainFirst/Pairwise/NativeRelativeContinuationMovingCorrectionBound.lean": "08f4063f43994d983150137b2837c11fcb7dccd0e801c3f85704a92e1d6855dc",
  "JainFirst/Pairwise/NativeSelectedContinuationRegularityCompactEnds.lean": "b06bacb1a75dbd992e3cd76a44a1e25df889d60cf1b4a44217554b1b561a5eeb",
  "JainFirst/Pairwise/NativeSelectedContinuationRegularityCompactSelected.lean": "55900a495ee3192e256fa9bce271d2d5b95503b4885012c0869c90bfec39216a",
  "JainFirst/Pairwise/NativeSelectedContinuationRegularityIncoming.lean": "b9641824523868841f19a169ce0256d8662bfaba937c1c7e6aaeb815b616ae44",
  "JainFirst/Pairwise/NativeSelectedContinuationRegularityOrdinary.lean": "5209223f576a0940b0b19ec1474cfe2fde3fbc709486822068565e30ffc123f3",
  "JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean": "ea41dbd118f49144389421bf086fd2a7de0f87168e071e2b0fcfaaf15bfa15db",
  "JainFirst/Pairwise/NativeSelectedStageFixedIndexEnergy.lean": "27a36d5b2645945247c9d06511fa9c047c9d0478e0f2dd461366555d00577956",
  "JainFirst/Pairwise/NativeStageClosedArea.lean": "779f4e1d9dcfb1395f75d2a5df1f271b106d9683d48599410919d2d1f54062f8",
  "JainFirst/Pairwise/TrineContinuationClassArea.lean": "67db7e060e7e7b01b7affeecd81df333d3e66f5972ff348e24ffffff63356ad7",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/ActualClasses.lean": "0b4470a63e3506bf60b762f66da1a02d98f9563835a114b61c6058ba3c5ecdc2",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/Core.lean": "7d63e07b6f5ee4a3e51b13a4efe5634c0ff4f1f072aeb191e4edaee27e0c373e",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedApplication.lean": "70b84665be426d739f6b5a7bea945c0783602f53cf4e6de93d2e75a045e46fea",
  "JainFirst/Unconditional/ContinuationCollaredAreaDegree/SelectedRelativeApplication.lean": "ee6fd8c84b032ebf6dab0100580756cc78ac006144a94759e37021b528a481c8",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/ClosedDifference.lean": "9ff965fd62efefff852ca751e8167485a72a8bf5af14b35db656e8cee0a261a3",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/GeometricMaslov.lean": "2d9ae4c1a8f1edb5f9803e5297c6898469d45ab23d4ba31f3565ff425c38c127",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/NativeSections.lean": "4897bf73467888d42635dfbd0f05984fb85dbac762cf2b67f539828bece4d373",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedApplication.lean": "f29636f65c2699f358d6808264814b16f437371058947a89a31cbb20c0a295a6",
  "JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedRelativeApplication.lean": "ada6004e16bec49e85868f25aacccbebee2ad702bcc9a6b542737d1a37685008",
  "JainFirst/Unconditional/ContinuationData/ConsumerFit.lean": "5d33c088877539c42390530f44ee813f5818eb43dfe010f302f6d5a0f5744a56",
  "JainFirst/Unconditional/CrossBlock/Energy/PairMonotoneDiscs.lean": "3935ba8f752f59a099b63d57dc3cb2b6c222e1a9faca3e9ac7eebf0bb8b37048",
  "blueprint/milestones.json": "52c2f7b77194029d1e8d088961c9de9c36a42188e88b5a4c2999b2e1ffd627ec"
}
```

## Original contract snapshot

```json
{
  "continuation-analysis--parameter-regularity": {
    "assumptions": "For each fixed graph instance retain the exact required ordered endpoint data, full chord paths, original boundary labels or prescribed moving tracks, coefficient field and characters. K_b denotes one retained admissible family; K is its one selected regular member. Never replace an endpoint or reselect the datum independently in a downstream action. Choose c* once inside H_tau,c, preserving its already fixed K boundary faces and all support restrictions. Prove a single global relative selection for all required fibres and use that identical H_tau=H_tau,c* in every later action. Fixed-member state regularity is not parameter-family regularity, and the homotopy parameter contributes to expected dimension. Choose the single retained regular relative parameter c* inside a preassigned open ball of positive radius about zero. Use the same radius for the closed-ball analytic allowance and retain that same c* thereafter. This local choice within an open ball is part of the existing relative genericity obligation, not a new selected family.",
    "id": "continuation-analysis--parameter-regularity",
    "needs": [
      "continuation-analysis--parameter-data",
      "continuation-analysis--parameter-sections",
      "continuation-analysis--parameter-fredholm",
      "continuation-analysis--universal-onto",
      "continuation-analysis--parameter-universal-onto",
      "continuation-analysis--parameter-chart-cover",
      "continuation-analysis--identity-face-regularity"
    ],
    "statement": "Select one c* in the retained relative family so that H_tau=H_tau,c* has surjective state-plus-homotopy-parameter derivative at every required zero.",
    "status": "open",
    "title": "Make the same homotopy family regular",
    "witnesses": {
      "continuationData": "continuation-data",
      "continuationMember": "continuation-regularity",
      "continuationSection": "continuation-analysis--sections",
      "continuationWeight": "continuation-analysis--common-weight",
      "homotopyData": "continuation-analysis--parameter-data",
      "homotopySection": "continuation-analysis--parameter-sections"
    }
  },
  "continuation-homotopies--parameter-fixed-index-energy": {
    "assumptions": "Finite graph G with incidence enumeration φ, the fixed edge and the trace radius ϱ ∈ (0, 1/8); every proper stage s (edge ∉ s, the base stage ∅ included — one statement covers all of them, the published objects being the same retainedData hQ W p s b at every such stage, so there is no separate base-stage child); the retained cylindrical witnesses of cylindrical-test-curves--all-strip-regularity (height a, end paths Q(p*), families F(p*, s), member selections) and the selected member A = A*_s = F(p*, s)(b*_s) with its complete chord carriers over both test curves; the two selected moving comparison members K₁ and K₂ at A of continuation-regularity (members of the two opposite comparison families of cylindrical-test-curves--selected-comparison-endpoints, occupying the left and right windows of the round trip); the relative homotopy family H_{τ,c} of continuation-analysis--parameter-data (τ ≥ 0 the neck, c the relative parameter; H_{0,c} = ofStripData A for every c, and for τ ≥ 1 the two windows carry K₁ and K₂ at their selected parameters shifted by relativeScale(τ)·c), with its round-trip lower track and the fixed upper brane; the retained continuation weight δ of continuation-analysis--common-weight. The one relative parameter c* of continuation-analysis--parameter-regularity is used throughout, H_τ = H_{τ,c*}; the round trip is the one based at the test curve whose complex is the triangular complex (the homotopy of continuation-homotopies). The energy is the integral of continuationDensity of H_τ. The constant does not depend on τ. It is obtained from the bound E ≤ 2πℓ + C of cylindrical-continuation-energy for the same collared and capped classes (C uniform for the relative parameters in the ball in which c* is chosen) and from the index–Maslov identification of cylindrical-comparison--actual-index-attachment for the relative family, which fixes the degree ℓ by k. No compactness is asserted. Nothing is reselected: no endpoint, chord path, member, comparison family, relative parameter, weight or coefficient. ",
    "id": "continuation-homotopies--parameter-fixed-index-energy",
    "needs": [
      "cylindrical-continuation-energy",
      "cylindrical-comparison--actual-index-attachment",
      "continuation-analysis--parameter-regularity"
    ],
    "statement": "For every ordered pair (x, y) of complete chords of A and every integer k there is a constant E_k such that every native solution of H_τ from x to y, for every τ ≥ 0, whose fixed-τ state derivative has Fredholm index k at the weight δ has H_τ-energy at most E_k.",
    "status": "open",
    "title": "Bound homotopy energy on fixed-index fibres"
  },
  "continuation-maps--fixed-index-energy": {
    "assumptions": "For each fixed graph instance retain the exact required ordered endpoint data, full chord paths, original boundary labels or prescribed moving tracks, coefficient field and characters. K_b denotes one retained admissible family; K is its one selected regular member. Never replace an endpoint or reselect the datum independently in a downstream action. Use the literal Fredholm index of the selected K and its actual Maslov/class attachment; prove the energy bound on the full fixed-index carrier. Ordinary degree-energy estimates support only the already identified autonomous pieces.",
    "id": "continuation-maps--fixed-index-energy",
    "needs": [
      "continuation-regularity",
      "continuation-analysis--fredholm",
      "cylindrical-comparison--actual-index-attachment",
      "cylindrical-continuation-energy"
    ],
    "statement": "Bound physical energy on the full fixed-index continuation moduli space using the permitted uniform curvature or collar control.",
    "status": "open",
    "title": "Bound actual continuation energy",
    "witnesses": {
      "continuationData": "continuation-data",
      "continuationMember": "continuation-regularity",
      "continuationSection": "continuation-analysis--sections",
      "continuationWeight": "continuation-analysis--common-weight",
      "homotopyData": "continuation-analysis--parameter-data"
    }
  },
  "cylindrical-comparison--actual-index-attachment": {
    "assumptions": "For each fixed graph instance retain the exact required ordered endpoint data, full chord paths, original boundary labels or prescribed moving tracks, coefficient field and characters. K_b denotes one retained admissible family; K is its one selected regular member. Never replace an endpoint or reselect the datum independently in a downstream action. Identify the index of the identical state block L=fderiv_state at fixed family/neck parameter with its actual collared/capped Maslov class. Do not substitute an ordinary, same-height, trine, or independently selected index witness.",
    "id": "cylindrical-comparison--actual-index-attachment",
    "needs": [
      "continuation-analysis--fredholm",
      "cylindrical-test-curves--actual-brane-attachment",
      "moving-boundary-index",
      "cylindrical-continuation-energy--class-identification",
      "cylindrical-continuation-energy--collared-maslov"
    ],
    "statement": "For every required member of K_b and the relative candidate family H_tau,c, the index of its original fixed-parameter continuation state operator equals the geometric relative Maslov index used in the comparison.",
    "status": "open",
    "title": "Attach the actual cylindrical moving-boundary index",
    "witnesses": {
      "continuationData": "continuation-data",
      "continuationMember": "continuation-regularity",
      "continuationSection": "continuation-analysis--sections",
      "continuationWeight": "continuation-analysis--common-weight",
      "homotopyData": "continuation-analysis--parameter-data"
    }
  },
  "cylindrical-continuation-energy": {
    "assumptions": "Use the same full actual strip, degree, endpoint caps, collared class and continuation datum throughout. The geometric collar bound and the analytic end/curvature correction must both be uniform for every required neck length.",
    "id": "cylindrical-continuation-energy",
    "needs": [
      "cylindrical-continuation-energy--equal-end-area-degree",
      "cylindrical-continuation-energy--endpoint-area-bound",
      "long-neck-collar-bound",
      "continuation-energy-identity",
      "cylindrical-continuation-energy--analytic-correction-bound"
    ],
    "statement": "Every required actual cylindrical continuation strip of degree ℓ satisfies E ≤ 2πℓ + C with one constant independent of the round-trip neck length.",
    "status": "open",
    "title": "Bound actual cylindrical continuation energy uniformly"
  }
}
```
