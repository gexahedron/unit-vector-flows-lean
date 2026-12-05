# Lyapunov–Schmidt follow-up, 6 December 2026

## Decision

Do not port the three proposed Lyapunov–Schmidt declarations for the four reviewed active actions. This is a source-level consumer-fit judgment, not a claim that PaperLib's general obstruction chart already exists locally and not kernel acceptance of a proposed adapter. No Lean file was added, no build was run, and no active action is closed by this report.

The upstream theorem is genuinely useful for a smooth Fredholm equation whose **total** derivative is not onto: it produces a smooth finite-dimensional obstruction equation while retaining the original parameter. The current proof route does not need such a singular obstruction chart. Its necessary regular-chart and parameter-selection intermediate results already exist, including literal recovery of the original parameter. The remaining native chart and collar obligations are not consequences of the proposed source theorem. The comparison below is at the level of those intermediate results, not merely whole-action closure.

Source pin supplied by the coordinator: `642cfe616ff9cac7357068d0bb3f4043ef4a7be6` in `/private/tmp/formal-papers-reuse-20261205`. Local checkout baseline supplied by the coordinator: `74d386b`. This lane used no Git commands; `ls-provenance.json` records actual source hashes and dependency lockfiles to make the read set auditable. Exact upstream signatures and relevant local declarations are transcribed in `ls-signatures.md`.

## What the candidates actually provide

All three declarations are in `Bifurcation.LyapunovSchmidtSplitting`, file `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean`.

| Declaration | Exact substantive hypotheses | Conclusion and limitation |
| --- | --- | --- |
| `exists_of_isFredholm` (line 239) | Complete nontrivially normed scalar field; a continuous linear `L₀ : E →L[𝕜] Y` with `L₀.IsFredholm`. Ambient `E` and `Y` need not themselves be complete in this declaration. | Selects one splitting `S`, finite kernel and finite cokernel complement, and the index dimension formula. It does not construct an operator or prove it Fredholm. |
| `exists_isOpen_contDiffOn_complementMap_reducedMap` (line 500) | `𝕜` is `RCLike`; Banach parameter `Λ` and state `E`; normed target `Y`; open `Ω`; `(μ₀,x₀) ∈ Ω`; `ContDiffOn 𝕜 n F Ω`, `n ≠ 0`; `F (μ₀,x₀)=0`; a fixed splitting of the **state** derivative `spatialFDeriv F x₀ μ₀`. | Open `U ⊆ Λ × ker DₓF`, `V ⊆ S.domCompl`, smooth complement `ψ` and obstruction `Φ`; range equation iff `w=ψ p`, and full equation iff `w=ψ p ∧ Φ p=0`. The theorem keeps the same supplied `F`, `S`, and basepoint. |
| `exists_zeroSetHomeomorph_complementMap_reducedMap` (line 547) | The same data and hypotheses. | A homeomorphism from `{p ∈ U' \| Φ p=0}` to `{q ∈ W \| F q=0}`, with explicit forward `(μ,k) ↦ (μ,x₀+k+ψ(μ,k))` and inverse `(μ,x) ↦ (μ,S.projKer(x-x₀))`. Both directions preserve `μ` literally. Its two sides are Banach-space zero subtypes, not native solutions. |

Only the kernel and obstruction target become finite-dimensional from Fredholmness. If `Λ` is the project's Hilbert perturbation space, `Λ × ker DₓF` remains infinite-dimensional. No finite-dimensional parameter space or genuine Hamiltonian variation is constructed by these declarations.

The local `JainFirst/Unconditional/Gluing/LyapunovSchmidt.lean:121` is **not** an equivalent general theorem: it assumes `D.comp Q=id`, a bounded right inverse, quantitative remainder and defect estimates, and obtains a Lipschitz graph in the chosen right-inverse slice. It has no non-surjective obstruction target and no joint smooth parameter theorem. The decision does not rely on treating these two files as duplicates.

## The necessary intermediate results already available

### Non-surjective state derivative and universal zero charts

The relevant distinction is state surjectivity versus total surjectivity. Existing universal charts allow the state derivative `D₁` to have a cokernel. They require the actual total derivative `D₁.coprod D₂` to be onto, precisely the hypothesis supplied by the chosen transversality route.

* Mathlib `Analysis/Normed/Operator/Fredholm/Basic.lean:292,322` already supplies `IsFredholm.fredholmPackage` and `IsFredholm.nonempty_fredholmPackage`. The package contains the topological kernel/range decompositions and the induced continuous equivalence. TauCeti `Topology/Algebra/Module/ContinuousLinearMap/Index.lean:76` supplies the exact index formula. PaperLib's first candidate packages those existing pieces into its own structure; its proof at lines 244–254 explicitly uses `hF.fredholmPackage`.
* TauCeti `Analysis/Fredholm/UniversalLevelSet.lean:67,104` proves `IsFredholm.hasRightInverse_coprod` and `closedComplemented_ker_coprod` from state Fredholmness and total surjectivity. It solves the finite cokernel using the **same** parameter operator, then the range using the Fredholm package. There is no assumption of state surjectivity or a pre-existing zero manifold.
* TauCeti `Analysis/Fredholm/LevelSet/Parametric.lean:99` defines `levelSetParameterMap` by taking the parameter component of the inverse chart of the original zero subtype. Line 132, `levelSetParameterMap_levelSetChart`, states exactly that applying this map to the chart of an original zero returns that zero's original parameter. Smoothness is line 158; its strict derivative is line 172; line 204 gives the equivalence between surjectivity of its derivative and state surjectivity.

This is not the full non-onto Lyapunov–Schmidt conclusion: its chart domain is the kernel of the **total** derivative, and the original parameter is a smooth projection on that chart, rather than a free first coordinate of `Λ × ker DₓF`. It is the exact intermediate needed to select regular members. It already handles singular fixed-parameter fibres inside a regular universal zero set.

### The existing native application, not only an abstract library API

`JainFirst/Pairwise/HamiltonianImageContinuationFiniteDirections.lean:108` proves `exists_finite_continuationHamiltonianDirections`. Given the actual strip, frame, weight, CR interior test realization, Fredholm state operator, and admissible open source window, it chooses **actual compact-source Hamiltonians** whose weighted responses span the same state cokernel. `HamiltonianImageContinuationFiniteFamily.lean:204` turns these into `Surjective (L.coprod continuationWeightedHamiltonianParameterMap ...)`.

`HamiltonianImageContinuationLocalRegularity.lean:116`, `exists_locally_rigid_continuationFiniteHamiltonianFamily`, already feeds this exact finite family into a supplied original local equation. Its proof identifies the parameter derivative by eventual equality with the literal weighted native residual, obtains total surjectivity, and calls the existing universal-chart local regularity theorem. State surjectivity is the **output** for regular parameters, not an input at the starting strip. Its remaining supplied-chart and index-zero restrictions are genuine; PaperLib LS does not supply the chart or remove those restrictions.

There is a second concrete application of this route: `CobordismFixedBoundaryFiniteJointSection.exists_actual_regularZeroChart` in `CobordismFixedBoundaryFiniteJointZeroChart.lean:159`. It retains the original joint region and exact derivative, with finite kernel dimension and smooth inverse. `CobordismFixedBoundaryFiniteJointParameterProjection.lean:35,63,136` reads the literal parameter of this same inverse, proves smoothness, and identifies nearby projection regularity with nearby state regularity. These fixed-boundary sources are evidence of the implemented mechanism, not substitutes for the full continuation attachment.

## Action-by-action fit

### `mixed-regularity--native-quotient-coverage`

The chosen member is already regular. `exists_selected_regularZeroCoordinates` in `NativeSelectedStageSmoothZeroCoordinates.lean:75` applies the existing regular IFT to the exact retained `selectedSection`, weight and derivative. `exists_properStage_observedChartAt_point` in `NativeSelectedStageQuotientCoverage.lean:52` already supplies actual observed quotient charts at every point of every proper-stage quotient. Its proof takes the original representative and invokes the selected-section phase chart; there is no missing abstract regular zero-chart theorem here. `contDiffOn_observedNativeQuotient_transition` in `NativeSelectedStageObservedOverlap.lean:60` supplies the smooth transition between the original native charts.

The precise remaining coverage premise exposed by `allStages_observedChartAt_of_baseCoverage` (line 70) is `hBase`: an `ObservedNativeQuotientAt` chart at every empty-stage quotient point, retaining the chosen positive weight, original data and chords. An LS chart of a supplied Banach section does not provide the empty-stage physical section, actual phase/slice, native realization, finite observations, or shifted-map attachment in that premise. Its surjective specialization repeats the already available regular IFT substep. No necessary intermediate on this action is saved by a new LS port.

### `continuation-analysis--native-local-zeros`

The desired arrow is

`original native continuation solutions ≃ₜ original weighted joint section zeros`,

preserving both `b` and the physical map. The PaperLib arrow is

`reduced obstruction zeros ≃ₜ original weighted joint section zeros`.

The action has no Fredholm prerequisite; it depends on the retained section and end jets. The physical recovery must establish regularity and finite energy of every weighted weak zero, weighted coverage of every nearby original native solution, inverse identities, and continuity jointly in `b`. LS assumes the smooth Banach equation and does none of these tasks. Smooth dependence of `ψ` as a map into a weighted `W¹,p` space does not itself give spatial `C∞` regularity or finite energy of its values; a regularity argument or compatible higher-regularity construction is still needed. Composing its homeomorphism with a supplied native homeomorphism would still assume the entire missing arrow, and would change the desired endpoint to reduced zeros without saving a required proof.

The exact already implemented ordinary-stage analogue is `exists_selectedSection_nativeZeroHomeomorph` in `NativeSelectedStageNativeRecovery.lean:117`, whose map identity is `(H b).val.map = C.chart.map b.val`. Its proof uses the actual weighted inverse and native recovery; no obstruction chart enters. The continuation tube theorem `exists_trineSpatialContinuationTube` in `HamiltonianImageContinuationNativeWeightedTube.lean:58` provides a fixed actual tube, but does not yet provide those familywise inverse/recovery statements. Importing LS would not shorten them.

### `continuation-analysis--parameter-regularity`

The exact generic global selection theorem already exists: `JainFirst.residual_isRegularParameterOn_of_fredholm`, `ParametricTransversality.lean:135`. It requires smoothness, Fredholmness of the partial state derivative, total surjectivity at the designated zeros, a regularity-order bound, and second countability of the product. It permits a Banach parameter space. `dense_residual_forall` (line 197) handles countably many simultaneous conditions with one parameter.

For `H_(τ,c)`, apply this with state `X × ℝ` (or the retained finite-dimensional geometric-parameter model) and perturbation parameter `c`. The partial derivative is then **state plus τ**, exactly the regularity the action asks for. The literal `c` recovery in `levelSetParameterMap_levelSetChart` ensures the theorem selects a member of the same family. Relative faces/support restrictions must be built into that family's domain and parameter directions; neither theorem invents them. The full continuation section, Fredholm attachment, global chart/countability and relative onto hypotheses remain necessary for either approach.

Thus the local index-zero theorem named in the blueprint evidence is not the strongest already available generic selection result. The reusable global theorem is present today. LS would introduce an obstruction reduction followed by another selection proof where the direct global selection result already exists. This finding can improve the action's evidence/consumer plan without changing its Open status.

### `continuation-homotopies--parameter-gluing`

The selected route needs a continuous family of corrections on the actual long-neck family, uniform estimates, slice uniqueness and recovery/coverage in the same compactification. `exists_continuous_sliceZero_of_strong` in `StrongParametricNewton.lean:70` already obtains continuous unique slice zeros and `‖sol p‖ ≤ 2 B ‖f p 0‖` from uniformly bounded strongly continuous right inverses and uniform quadratic/defect bounds. `exists_continuous_sliceZero_of_splice` (line 206) also handles approximate right inverses, with a precise norm bound and the same original family. These are stronger in the needed uniform direction than a local IFT at a single solution.

PaperLib LS assumes an exact base zero `F (μ₀,x₀)=0`; the gluing construction starts at an approximate preglued solution with a nonzero defect. Its local neighborhoods need not be uniform as neck length tends to infinity. It neither supplies those uniform bounds nor a solution at the broken configuration in a common Banach chart. Applying it at already corrected finite-neck solutions would only give local reparametrizations after the required correction has been constructed. The remaining actual homotopy operator, splicing, pregluing, uniqueness/coverage and native compactification attachment remain unchanged. No LS sublemma replaces those tasks.

## Proof cost and possible future use

* Linear splitting: the required package is already a one-call `hFred.nonempty_fredholmPackage`; the PaperLib theorem is a short wrapper into a new structure. A port does not remove a current proof obligation.
* Literal parameter recovery: the existing equality is a two-line proof (`rw` by the inverse-chart definition and `left_inv`) at TauCeti `LevelSet/Parametric.lean:140–142`. Its smoothness and derivative-to-state-regularity equivalence are already proved and consumed by the project's global selection theorem.
* Regular zero coordinates: already constructed on the original verified region by `exists_regularZeroCoordinates` and by the native selected-section application. A surjective LS specialization would reconstruct the same regular chart stage and still need all native slice/quotient arguments.
* Native zero identification: LS removes zero lines of the missing native-to-weighted inverse or weak-zero regularity proof. The two homeomorphisms have a common endpoint, not the same endpoints.
* Homotopy collars: LS removes zero lines of the uniform Newton/splicing premises, which are the analytic data still needed to construct the collar. The quantitative abstract correction theorem is already present.

If the selected proof route later needs the local topology of a **non-regular universal zero set** (total derivative not onto), a Kuranishi-type obstruction model, or a bifurcation theorem at a prescribed nonregular member, this decision changes: the two nonlinear LS declarations are then a meaningful new port, and preserving their explicit parameter formulas would be essential. No such necessary consumer appears in the four reviewed action statements or their current chosen intermediate route.

## Source closure and verification boundary

The full PaperLib import closure of the proposed file contains exactly two PaperLib sources: `Analysis/Bifurcation/LyapunovSchmidt.lean` and `Analysis/Bifurcation/Basic.lean`. Their exact import boundaries, hashes, upstream dependency revisions, local comparison hashes, and quoted declaration ranges are in `ls-provenance.json`. The upstream license is Apache 2.0. Upstream pins TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, while the local checkout pins `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`; both pin Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No upstream dependency checkout exists under its `.lake/packages`; the manifest therefore distinguishes upstream dependency **pins** from locally inspected dependency **sources**.

A future selective port can omit the bifurcation examples, rank-one specialization and reduced-jet theorems. Its needed source spine is the splitting/projection identities, parameterized range equation and invertibility, complement/reduced maps, open reduction, and the original-zero homeomorphism through line 612. That is a substantial new nonlinear API, not a one-line import adaptation. This review does not certify a minimal compilable import list or a kernel-checked selective port.

The checks here were source inspection, exact action matching, declaration/dependency lookup and source hashing only. They provide no new strict-build or axiom-audit evidence. All four active actions remain Open.
