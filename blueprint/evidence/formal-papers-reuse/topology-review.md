# PaperLib topology reuse: source-level consumer audit

**Verdict:** no additional upstream topology port or native cocycle wrapper is justified by the remaining consumers. The useful generic topology is already implemented locally. The upstream alternatives either require the unproved native geometry, change the face carrier, or impose incompatible hypotheses. No Lean draft, canonical edit, build, Git operation, network access, or status change was made in this lane.

This is a source review, pending independent review; it is not a new proved result. [provenance.json](provenance.json) records the exact signature/hypothesis excerpts, hashes of 31 PaperLib files, the complete transitive **PaperLib** import closure of 12 candidate roots, their exact external import boundaries, and hashes of the local consumers. The coordinator supplied revision `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`. The upstream Mathlib/TauCeti dependency trees were not present in the supplied checkout, so no complete recursive axiom result is claimed. No `axiom` or `megatheorem` declaration was found by a line-based scan of those 31 PaperLib sources; that scan is not an axiom audit.

## 1. Global chart gluing and actual collar coherence

Candidate: [`PaperLib.OpenPartialHomeomorph.IsCompatibleFamily.glueOfNonempty`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean#L468).

The exact compatibility premise is

```lean
def IsCompatibleFamily (e : ι → OpenPartialHomeomorph X Y) : Prop :=
  (∀ i j, ∀ x ∈ (e i).source ∩ (e j).source, e i x = e j x) ∧
    (∀ i j, ∀ y ∈ (e i).target ∩ (e j).target,
      (e i).symm y = (e j).symm y)
```

The glued homeomorphism has source and target equal to the respective unions and agrees with each supplied map. This assembles restrictions of one injective map. Native atlas compatibility allows nontrivial coordinate changes, different completed spaces, and different kernel models. Those charts do not satisfy literal equality of their coordinate maps. Therefore this theorem does not prove `collar-coverage--collar-coherence` and cannot manufacture compatible correction choices. Even when applied to a genuinely compatible restricted collar family, all the same-map compatibility and local homeomorphism facts have already been supplied.

The smaller transition-cocycle component has already been ported in `JainFirst/Imports/PaperLib/TransitionCocycle.lean` and attached to `RegularQuotientCoordinates` in `JainFirst/Analysis/RegularQuotientTransitionCocycle.lean`. Keep using that port; do not import the whole gluing module.

**ObservedNativeQuotient follow-up.** An additional triple-cocycle/representative wrapper is redundant. `ObservedNativeQuotient.chart` is itself an `OpenPartialHomeomorph` on the original `StripModuli i o`; the existing generic theorem applies directly to `S.chart`, `T.chart`, `U.chart`, with its required middle-chart domain restriction. Each `representative` clause already identifies the literal recovered map with the corresponding original quotient point. Moreover `NativeSelectedStageObservedOverlap.lean:60`, `contDiffOn_observedNativeQuotient_transition`, already proves

```lean
ContDiffOn ℝ ∞ (fun x ↦ T.chart (S.chart.symm x))
  (S.chart.symm.trans T.chart).source
```

for observed charts of the same original native quotient, allowing different centres, positive weights and retained completed sections. Thus a new observed cocycle wrapper supplies neither a missing smooth-overlap theorem nor a collar comparison. A `ChartedSpace` assembled from these charts uses their existing inverse identities.

During this audit, the coordinator brought concurrent commit `3b2dd8d` into the shared checkout. Its `NativeSelectedStageObservedCocycle.lean:40`, `observedNativeQuotient_smooth_cocycle`, has now been read and hashed: for three supplied observed charts at the **same original weight**, it proves the exact restricted composite domain, smoothness of the composite, and equality with the direct transition on that domain. It consumes the existing imported `transition_source` and observed pairwise smoothness. The coordinator reports strict checking and Std3 guards for that concurrent contribution; it is outside this lane's new-build scope. Reuse this already landed native application and add no duplicate. It still assumes the three charts and does not construct an actual collar or identify a collar with the native atlas.

## 2. Proper local maps and end compactification

Candidate: [`IsLocalHomeomorph.toHomeomorphOfIsProperMap`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Covering/ProperHomeomorph.lean#L133).

Its signature requires a Hausdorff path-connected domain, a simply connected target, `IsLocalHomeomorph f`, and `IsProperMap f`. These premises are stronger than the local route already provided by `CollarGluing.isOpenEmbedding_gluingParam`: continuity and injectivity of the actual gluing map on `Ioi R₀`, together with a locally-real native target. Properness alone does not supply quotient injectivity, and the original full moduli fibre is not supplied as simply connected. This is not a shortcut to gluing uniqueness or coverage.

Candidate: [`FreudenthalEndSpace.instCompactSpace`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Compactification/Freudenthal.lean#L403). It compactifies `X` by `TauCeti.EndComponents X`, under Hausdorffness, weak local compactness, sigma compactness, local connectedness and preconnectedness. The required carrier is the designated original broken-strip and marked-disc building carrier. Identifying that carrier with Freudenthal ends, proving injectivity and exhaustion, and identifying the topology with `FullConverges` would reintroduce the unproved native obligations. It is also less directly suited to possibly disconnected fibres than the existing assembly.

Candidate: [`Manifold.exists_boundaryCollar_of_compactBoundary`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Manifold/CollarBicollarChart/BoundaryCollarDouble.lean#L472). It starts with an existing Hausdorff manifold with boundary and compact boundary. Using it to prove the topology of the compactification would be circular. It also chooses an existential topological collar, without identifying it with the retained physical correction maps.

The exact existing substitute is `FaceCollars.exists_compactification` in `CollarAssembly.lean:466`, then `nativeCompactificationAcceptance_of_collars` or `nativeCompactificationAcceptance_of_collarRoute` in `CollarAcceptance.lean:223,252`. These already preserve an explicitly supplied face type and geometric convergence relation.

## 3. Sequence/filter convergence and collar parameter recovery

Candidate: [`continuous_tfae_of_countablyCompact_sequential`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Compactness/SequentialContinuity.lean#L464). It characterizes continuity between two already countably compact, sequential, Hausdorff spaces by closed-image/fibre or compact-image/intersection properties. It does not construct a topology whose sequence convergence is the native geometric relation. Assuming the compactified target topology and its convergence characterization would assume what the local consumer asks to prove.

The local `FaceCollars.eventually_tail_ofGluing_iff` already translates eventual collar-tail entry into gluing lengths tending to infinity. `GluingAt` in `CollarAcceptance.lean:86` records the remaining exact native equivalence and `collarsAt_of_gluingAt` consumes it. No general sequential-continuity port reduces this premise.

`NativeEndGluingAcceptance` in `NativeInterface/V2/Gluing.lean:61–63` requires

```lean
∀ a : ℕ → Ioo (0 : ℝ) ε,
  Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) ↔
    FullConverges D J X x z (native ∘ a) b
```

for the **same chosen** `native` and face `b`. `FullConverges` existentially descends `ParametrizedConverges`; the latter includes actual spherical gauge maps, building-locus domain landing, all-chart derivatives, nodal/breaking gauge collapse, inherited full end matching, side labels, the Hamiltonian/almost-complex equation clause, energy and eventual original integral class. Compact-window physical jets alone are not this relation. A sequential/filter theorem cannot add these clauses.

The existing actual local-S `TrineHeightGluingInverseFamily.tendsto_cocompact_recovery` and `not_tendsto_recovery_unbroken` in `TrineHeightGluingProperness.lean:112,127` already prove compact escape for arbitrary filtering/indexing and the literal recovered maps. They require no continuity upgrade of the chosen packets. They do not prove the converse direction from `FullConverges` to a vanishing collar parameter. No duplicate properness adapter is needed.

## 4. Native quotient, proper actions and slice overlap

Candidate: [`Manifold.SatisfiesGodementCriterion.hasQuotientManifoldStructure`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/Manifold/GodementQuotient.lean#L718). It assumes a finite-dimensional boundaryless `C^r` manifold of unquotiented solutions and a closed embedded equivalence graph of the correct dimension whose second projection is a smooth submersion. Establishing these on the native solution carrier includes the difficult chart/translation work. It also produces an existential atlas rather than an identification of the already selected section/slice witnesses. The local observed-chart construction and direct overlap theorem are a closer fit.

Candidate: [`Manifold.exists_isOpenEmbedding_orbitRelQuotient_orbitNormalSpace`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/Manifold/CompactLieSlice/SliceTheorem.lean#L636). The theorem assumes `[CompactSpace G]`, a smooth compact Lie group action on a finite-dimensional Hausdorff second-countable manifold. The strip action is real translation; this group is not compact. Its current weighted completion is not the finite-dimensional manifold in that statement. Replacing the action or completion would not preserve the native quotient.

Candidate: [`IsOpenQuotientMap.of_local_sections`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Topology/Maps/OpenQuotient.lean#L334) and quotient saturation calculus. The original quotient map is already proved open in `Native/StripShiftQuotientTopology.lean:77`, and `exists_stripPhase_openSlice` in `Native/StripLocalPhaseQuotient.lean:61` produces an open embedding of the native phase slice using the actual physical shift. Reproving abstract openness would not help.

## 5. Smooth parameter families and the current native premises

Candidate: [`Manifold.contDiffOn_leftInverse_of_isOpen`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/Manifold/EmbeddedSubmanifold/ParametricDiffeomorph.lean#L145) assumes a continuous inverse, a smooth forward map on open Banach domains, and an invertible full derivative at every inverse point. This does not identify moving spliced source spaces or construct coherent selected corrections. The larger `contDiffOn_parametric_invFunOn_of_bijOn` at line 747 additionally assumes finite-dimensional closed embedded submanifolds, fibrewise diffeomorphisms, joint smoothness, and a uniform displacement bound. Those hypotheses are not a replacement for the native moving-source problem.

`StrongParametricNewton.exists_continuous_sliceZero_of_splice` already avoids operator-norm continuity of raw translation operators: it requires the actual strong continuity/uniform bounds and common ambient-space realization. Use it once those inputs have been supplied for the same retained correction family. Pointwise Newton uniqueness in one fixed inverse range is not injectivity of neck length in the native translation quotient.

## Exact local reuse map and remaining work

| Actual action ID | Reuse already present | Missing native attachment; no credit from the upstream alternatives |
| --- | --- | --- |
| `gluing-uniqueness` | Pointwise Newton uniqueness in `StrongParametricNewton` | Quotient injectivity of neck length for the same actual family; uniqueness in a fixed correction slice is narrower |
| `collar-coverage--broken-collar` | `FaceCollars.ofGluing`, `isOpenEmbedding_gluingParam` | Same physical family, continuity, quotient injectivity, local real atlas, correct class/index, original finite carrier and retained caps |
| `collar-coverage--disc-collar` | The same generic collar constructors | Actual marked-disc correction family and all its literal native collar properties |
| `collar-coverage` | `GluingAt` / `CollarsAt` equivalence | Actual inverse gluing/coverage near each required broken face |
| `collar-coverage--disc-coverage` | The same generic equivalence | Actual inverse disc gluing/coverage near each required marked-disc face |
| `collar-coverage--parameter-full-convergence` | `eventually_tail_ofGluing_iff` | The entire same-map `FullConverges` geometry and converse parameter recovery |
| `collar-coverage--collar-coherence` | `contDiffOn_observedNativeQuotient_transition`; concurrent `observedNativeQuotient_smooth_cocycle` | Each chosen broken/disc collar must be linked to these actual charts; the supplied-chart cocycle does not provide that link |
| `mixed-regularity--native-quotient-coverage` | `selectedMember_nativeQuotientCoverage`, `exists_properStage_observedChartAt_point`, `allStages_observedChartAt_of_baseCoverage` | The first two have proper-stage scope; the all-stage assembly retains explicit original empty-stage `hBase`. Preserve existing verification state and original witnesses |
| `ordinary-low-dimensional-compactification` | `seqCompact_of_extraction`, `seqCompact_of_admissibleExtraction` | Actual building extraction and the complete original-topology, gauge, node, end, side, energy and class attachments |
| `ordinary-low-dimensional-compactification--boundary-topology` | `FaceCollars.exists_compactification`, `nativeCompactificationAcceptance_of_collarRoute` | Original face realization, full-convergence uniqueness, exhaustion, fibre finiteness/Lindelöfness and actual collars |
| `ordinary-low-dimensional-compactification--boundary-parity` | Existing local boundary-parity machinery, as identified by the campaign brief | Needs the actual compactified one-manifold and boundary identification; no parity port was developed or audited in this lane |
| `collar-coverage--sobolev-frame-realizations` | Original-frame identity comparison identified by the frontier | Actual Sobolev realization of the same native collar maps; topology libraries supply no weighted realization |

This matrix covers those twelve action IDs only. Continuation compactifications and cylindrical continuation collars are owned by other lanes; broad words such as “compactification” or “collar” in this report give them no inferred coverage. The strong Newton and smooth-translation findings are supporting library comparisons, not claims that an unlisted moving-source action is discharged.

The frontier snapshot is less detailed than the source inventory: the inspected checkout contains regular quotient charts, observed smooth overlaps, proper-stage observed coverage, and a native quotient-coverage module. Source presence is not new build or blueprint-status evidence. The coordinator should reconcile those existing contributions through their own verification receipts, retaining their selected witnesses, before adding another topology module.

**Recommended integration:** no new topology module from this lane. Keep the existing small PaperLib cocycle port, reuse the exact local APIs above, and spend the remaining effort on coherent physical corrections, native quotient injectivity/coverage, original empty-stage attachment, and the full building convergence clauses. None of the reviewed PaperLib roots removes one of those obligations more cheaply than the selected local route.
