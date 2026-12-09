# Independent PaperLib follow-up referee

Review date: 2026-12-06. This review reads the actual source, including the native consumers, independently of the specialist reports. The supplied upstream revision is `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`. The initial `open-actions.json` snapshot contains **97 distinct Open actions**, rather than the pasted audit's older count of 98. No whole-action closure is proposed by this contribution. Publication later integrated 13 incoming cylindrical formalizations; the final **84-open** graph and refreshed audit-source bindings are independently reviewed in `post-pull-review.md` / `post-pull-review.json`.

**Final verdict: ESTABLISHED, with the explicit scopes below.** Three useful additions were found: attachment of Fredholmness/index to the literal finite Hamiltonian derivative; a quantitative inverse on the exact nodal matching source and its neck-splice consumer; and original local energy convergence for an already retained C¹ chart limit. These save concrete intermediate work. Their acceptance does not require closing the larger geometric action. Conversely, another general LS, Schur, Sard or Maslov wrapper is not useful merely because its conclusion resembles the name of an Open action. Final scoped strict receipts and their source/artifact bindings passed the independent checks described below. No must-fix issue remains in these contributions.

This referee ran no Lean build, Git write, network request, or canonical edit. The exact-rational checks below are independent sanity checks, not kernel proofs. Final compiler/audit receipts are reviewed separately from mathematical source fit.

## Finite Hamiltonian derivative

**ESTABLISHED in source.** `JainFirst/Pairwise/HamiltonianImageContinuationParameterFredholm.lean` has one parameter-block definition and six public theorem heads. Its decisive identity is

`continuationStateFamilyLinearization L columns = L.coprod (continuationStateFamilyParameterLinearization columns)`.

The parameter block evaluates to `∑ i, a i • columns i 0`. This is the literal derivative of the existing `continuationStateFamily Ψ columns (x,a) = Ψ x + ∑ i, a i • columns i x` at `(0,0)`, not a replacement equation. The existing derivative proof in `HamiltonianImageContinuationWeightedParameter.lean:155` uses differentiability of the same columns and `HasFDerivAt Ψ L 0`. At zero parameter the terms involving the state derivative of a column vanish.

TauCeti `Analysis/Fredholm/Stabilization.lean:56` makes the coproduct Fredholm from `L.IsFredholm` and finite-dimensional parameter space; it does not require the columns to span the cokernel. `Analysis/Fredholm/Parametric.lean:593` adds the parameter dimension to the index. Consequently zero columns, redundant columns and `n=0` are legitimate, and no surjectivity conclusion is asserted. The two final theorems identify the actual nonlinear `fderiv` at the same reference point, rather than only proving an unrelated block calculation.

There is a concrete native consumer: `TrineContinuationParameterSectionOn` in `HamiltonianImageContinuationTrineParameterSection.lean:140` uses exactly this joint family with its selected `SpatialStripTube`, state section, original weight, tangent frame, boundary planes and supported Hamiltonian directions. Its existence theorem retains those same data. The adapter can consume its actual state Fredholm witness without reselecting a tube or Hamiltonian family.

**GAP retained:** `n` counts the finite Hamiltonian perturbation parameters in this family. It is not automatically the geometric homotopy parameter dimension of `H_τ,c` at fixed `c`. The actual geometric family/derivative identification, state Fredholmness, admissible-column surjectivity and native solution/zero correspondence remain separate. Nor does a reference-point result imply Fredholmness at arbitrary parameters: on an infinite-dimensional Banach space, `F(x,a)=(1+a)x` has Fredholm total derivative `[id,0]` at `(0,0)` and zero, non-Fredholm total derivative at `(0,-1)`.

## Nodal inverse and the same inverse in the splice

**ESTABLISHED in source.** `JainFirst/Native/GluingNodalMatchingNorm.lean` constructs an inverse with codomain exactly `(nodeDifference ev ev').ker` for the restriction of `D.prodMap D'` to that kernel. Given the supplied component inverses `Q,Q'` and `K : P →L[ℝ] D.ker` satisfying `(ev.domRestrict D.ker).comp K = id`, the unrestrained formula is

`R(f,g) = (Q f - K (ev (Q f) - ev' (Q' g)), Q' g)`.

The sign enforces matching. Because the correction lies in **the kernel of the same first-component operator D**, it changes neither equation. No evaluation lift from the stationary second component is used. The max-product and subtype norms yield

`‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖`.

This is an addition to `GluingNodalMatching.nodalPair_regular:140`, whose existing conclusion supplies Fredholmness, index, onto and a bounded inverse, but no bound in these component witnesses. In the actual disc endpoint chart, the first source is `slice.ker`, the first operator is `(fderiv ℝ f 0).comp slice.ker.subtypeL`, and `ev` is the same marked-evaluation derivative; substituting the unsliced disc space would be wrong.

The second public theorem is a real consumer of the estimate. It obtains **one R before the neck parameter**, retains its identity and bound, and invokes `StripGluing.eventually_exists_uniform_rightInverse_of_splice` with that exact matching kernel and restricted broken operator. For explicit eventual cutoff bound `B`, patch bound `A`, exact target partition and norm-small commutator, it proves eventual glued inverse norm at most `2 * (A * C * B)` with the displayed nodal bound `C`. Nonnegativity of `A,B` is explicit. No convergence or smallness assumption is silently inferred from the phrase “splice”.

**GAP retained:** this is uniform in the neck for the supplied fixed nodal configuration. Uniformity over discs/marks, family-uniform thresholds, actual weighted identifications, cut/patch maps and commutator estimates still require native proofs. The conclusion does not select inverses continuously in the neck.

Two adversarial tests explain necessary scope. With `D(x,z)=x`, `D'=id`, `ev_ε(x,z)=εz`, `ev'=id`, `Q f=(f,0)` and `Q'=id`, all component inverse norms are one and evaluation norms are bounded for `0<ε≤1`; matching nevertheless forces `z=g/ε`. Every matching inverse has norm at least `1/ε`, so pointwise evaluation surjectivity cannot yield uniformity. Separately, add an unconstrained kernel coordinate and set `R_N(f,g)=((f,g,Nf),g)`: this is another valid inverse with arbitrarily large norm. The new theorem bounds the inverse constructed from its supplied `Q,Q',K`, not an arbitrary earlier inverse chosen from existence.

`finite_nodal_check.py` checks the correction sign, exact matching, both equations and the norm estimate for 750 rational operators and 6,750 input cases. `finite_nodal_result.json` records PASS and the counterexamples. These finite checks supplement the independent proof review; they do not prove the Banach-space theorem or certify axioms.

## Original local continuation energy

**ESTABLISHED.** The canonical `HamiltonianImageContinuationChartEnergy` is genuinely a missing physical-density readback of `HamiltonianImageContinuationChartC1`, not another elliptic regularity wrapper. Its two public conclusions are locally uniform convergence of the original `continuationDensity D` and convergence of its integral on each compact subset of the regular interior patch.

The private chart-jet expression evaluates the original chart two-form at `v(z)` on `dv(1,0)` and `dv(0,1)-X_H(z,v(z))`. The exact TauCeti identity `SmoothTwoForm.continuousLinearMapAt_perturbedMFDeriv_apply` (`Floer/Chart.lean:241`) gives these two tangent coordinates. The definition of intrinsic density (`Floer/Manifold.lean:293`) is the original form evaluated on the two perturbed derivatives. This proves the chart identity for **any differentiable readback in the chart source**; it does not assume the limiting Floer equation. `ContinuationStrip.density_eq_intrinsic` (`ContinuationEnergy.lean:127`) then identifies the original sequence density.

The proof combines locally uniform map and derivative convergence into convergence of the full jet, uses continuity of the same form/Hamiltonian vector field on the open chart target, and applies the exact continuous-convergence characterization in TauCeti `Topology/UniformSpace/LocallyUniformConvergence.lean:63`. Thus a merely continuous nonlinear jet function is sufficient; global uniform continuity is not assumed. On compact `K`, uniform convergence and continuity of the limit give an eventual constant bound `C+1`; restricted Lebesgue measure is finite and the original densities are measurable. The dominated convergence step has no energy-convergence premise.

Apply the theorem to `u ∘ φ`, `Ω \ Z`, and **the same v** from `exists_continuationChart_C1_subseq_off_finset` (`ChartC1.lean:106`). Its chart-confinement premises restrict to the same regular locus, and its limit-chart premise follows from `MapsTo v C` and the original `C ⊆ chart.target`. It chooses no further subsequence or physical map. The Hamiltonian datum `D`, two-form and input-sequence boundary/end labels remain fixed. The limit is literally `(extChartAt _ a).symm ∘ v`.

**Exact model scope:** both ChartC1 and the new theorem use finite-dimensional `E`, `ChartedSpace E M` and `I=𝓘(ℝ,E)`. Trine's displayed `I₃=(𝓡 2).prod ((𝓡 2).prod (𝓡 2))` equals the self model on the corresponding nested product of Euclidean spaces by two `modelWithCornersSelf_prod` rewrites (`Mathlib/Geometry/Manifold/IsManifold/Basic.lean:573`); normalization of the `ModelProd` charted-space instances must be retained. Existing `TrineAmbientNativeForm.nativeFullModel_eq` and `TrineLabelManifolds.productTorusModel_eq` use that pattern. This is a cheap exact transport, not evidence of a geometric obstruction. A direct compiled trine specialization is not claimed by this review.

**GAP retained:** fixed `D`; compact interior subsets in one chart; the retained regular locus. No endpoint or boundary extension of the interior limit is proved merely because the input sequence has those labels. No total energy equality, concentration mass, no-neck estimate, escaping-tail estimate, cross-chart extraction, or varying-parameter energy readback follows.

## LS and Sard compared to the existing parameter chart

PaperLib `Analysis/Bifurcation/LyapunovSchmidt.lean:239,500,547` is genuinely useful general mathematics. From the Fredholm state derivative it chooses domain/kernel and range/cokernel complements and produces a smooth complement solution and obstruction map. Its zero-set homeomorphism keeps the original parameter as a literal first coordinate. It does **not** require the total derivative to be onto; the parameter space can remain infinite-dimensional. Its nonlinear result does require a genuine reference zero and its stated smoothness/complement hypotheses. It is not the same theorem as the native quantitative right-inverse gluing graph.

The selected universal-regularity route already uses TauCeti `levelSetParameterMap_levelSetChart` (`Analysis/Fredholm/LevelSet/Parametric.lean:132`). This chart requires the **total** derivative to be onto, not the state derivative. It recovers the original parameter as a smooth function of the same universal-kernel chart coordinate, for points in the actual chart source. That is sufficient for the existing transversality proof; free-product parameter coordinates are not needed there. `JainFirst/ParametricTransversality.lean:105,135` already obtains almost-everywhere finite-dimensional parameter regularity and residual Banach-parameter regularity from state Fredholmness, total surjectivity, sufficient differentiability and the stated countability assumptions, imposed at the designated zeros.

The proposed finite-dimensional Sard heads in PaperLib `Geometry/Manifold/ParametricTransversality.lean:159,197` instead assume finite-dimensional parameter, state and target spaces and total surjectivity at zeros. Reconstructing LS plus finite Sard would duplicate the already implemented native intermediate. Neither donor supplies actual admissible Hamiltonian spanning, relative support/face restrictions, or the native map-to-zero inverse. In particular, an LS homeomorphism between reduced zeros and Banach zeros does not manufacture the missing homeomorphism between native solutions and those Banach zeros merely because they share an endpoint.

**Disposition:** retain the existing universal chart and Sard–Smale route for these contracts. Defer the full LS import until a concrete singular-total-equation or bifurcation consumer needs its additional obstruction chart. This is a targeted cost/usefulness decision, not rejection because the donor fails to close a whole action.

## Other analytic microlemmas and selected bubbles

PaperLib `CurveRegularity.lean:1234` proves strong local derivative L² convergence for C² maps and a C² limit solving one fixed continuous target-dependent J equation; it does not assume uniform sequence derivative bounds. That is genuinely stronger than bare C⁰ convergence. For the actual smooth source-dependent continuation equation, native ChartC1 already derives C¹ limit regularity and locally uniform **full derivative** convergence, using the compact-local derivative bounds already obtained by ChartCompactness. The useful new step is the physical energy readback above, not a second derivation of weaker convergence.

Exact source spot checks corroborate the native same-map counterparts: `Confined.exists_contMDiffOn_update_of_finite_area_confined` (`PunctureLimit.lean:560`) fills only the puncture of the supplied confined finite-area curve; `Confined.exists_holomorphicSphere_of_finite_area_plane_confined` (`SphereRemoval.lean:179`) preserves the given affine plane at every finite coordinate, its original area exactly, and confinement. These are adequate counterparts to the proposed puncture/cap donors once their actual hypotheses hold.

The connected-bubble donor (`BubbleAnalysis.lean:852`) is **not redundant with an arbitrary positive-area sphere**: its conclusion contains the actual point `u_inf 0` in the bubble image. Its premises include a smooth fixed-J whole-ball limit, compact-open and L¹ area convergence off the concentration point, positive concentration and atlas/mean-value data. Its public conclusion has no area upper bound, and it existentially chooses a bubble rather than identifying a previously selected one. Native `LocalSphere.lean:56` already supplies the mass-facing interface with the original local mass upper bound and retained rescaling convergence. For a future node-matching contract the connected donor remains genuinely distinct; none of its needed hypotheses or same-selected-bubble comparison may be silently substituted. For the currently specified mass contract it is not a cheaper replacement.

## Maslov and original relative classes

Independently corroborated the root comparison. Upstream `SpectralFlow.maslovIndex` (`FredholmMaslov.lean:695`) concerns a continuous path in the Fredholm Lagrangian Grassmannian of one symplectic Banach space relative to a fixed Lagrangian. Its interval-additivity and fixed-endpoint homotopy results do not identify it with the original strip operator index or capped relative class.

Upstream `Symplectic.lagrangianMaslovIndex` (`MaslovClass.lean:365`) is the degree of the Gauss phase along a loop in a globally immersed Lagrangian in one fixed finite-dimensional Hermitian vector space. Native `cylindricalTraceRelativeMaslov` (`NativeCylindricalTraceMaslovCore.lean:215`) instead has domain the actual pair's relative H₂ and uses the actual determinant-square bundle. `cylindricalTraceFactorSphere_periods` (`NativeCylindricalTraceMonotonicity.lean:76`) proves Maslov value **4** on the relative image of an absolute factor sphere. Boundary-loop information alone therefore loses an actual nonzero sphere contribution.

This does not forbid a Maslov comparison after specifying a suitable filling trivialization, determinant bundle and endpoint/capping bridge. It does forbid silently replacing the native class by either raw upstream index. The needed determinant-ray invariance and incoming naturality already exist at `NativeCylindricalTraceMaslov.lean:33,62`. Applying them to the same constructed capped map remains the geometric attachment; another generic homotopy/additivity wrapper does not supply it.

## Audit adequacy and verification boundary

The reviewed ParameterFredholm audit imports its owner both publicly and with `import all`, enumerates actual-origin declarations using module indices with exporting disabled, and recursively collects axioms for every originating declaration, including private/generated ones. It requires the six named public declarations to have theorem kind and correct owner/export, and separately requires the public parameter-block definition to have definition kind. This definition guard was added after the independent review pointed out the missing explicit guard. Its allowed recursive set is exactly `propext`, `Classical.choice`, `Quot.sound`.

The reviewed NodalMatching and ChartEnergy audits use the same exhaustive origin mechanism and each guards its two public theorem heads. ChartEnergy's private jet definition and intrinsic-identity/continuity helpers are included. An upstream grep finding no `axiom` or `sorry` is not that audit, and is not acceptance of an unimported PaperLib megatheorem.

The coordinator's final `blueprint/evidence/formal-papers-followup.json` records **nine strict successes**: the three implementation modules, their three exhaustive audits and three unchanged direct native prerequisites. `check_receipts.py` independently verified all nine current source hashes, all 27 produced artifact hashes, all 33 recorded direct-local-dependency artifact hashes, strict warning-as-error flags, toolchain/manifest bindings and no missing recorded dependency artifacts. This verifies the supplied scoped build receipts; it is not a referee-run Lean build or a fresh full-project build.

The successful origin audits record **38 declarations**: 11 ParameterFredholm, 3 NodalMatchingNorm and 24 ChartEnergy, of which 23 are private. They guard **10 required public theorems** plus the separate public parameter-block definition. Every recursive axiom set is empty or contained in the standard-three allowlist. The initial review independently parsed the raw ChartEnergy output. The final post-pull review independently parses **all three raw audit outputs**, verifies all 38 rows and exact per-owner/private/public counts, and checks their equality with the published axiom inventory. Three trailing-blank-line audit cleanups were strictly rebuilt; `post-pull-review.json` supersedes the earlier `referee-receipt-check.json` for final audit-source/artifact bindings. No implementation or proof was changed.

`check_sources.py` also passed: 97 distinct Open IDs, all 10 required theorem source heads and the definition, three canonical owners and three audit guard designs. Its `referee-source-check.json` records exact hashes of the reviewed native, TauCeti, Mathlib and pinned-checkout sources. The supplied upstream revision is not re-certified by an independent Git membership check in this follow-up.

Final canonical SHA-256 values:

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/HamiltonianImageContinuationParameterFredholm.lean` | `4bd1a65ab195231c0c6798f02d72c7ff94f85f0aba37df40ebd9405d0ab07060` |
| `JainFirst/Native/GluingNodalMatchingNorm.lean` | `5099e1d01cdc87d0676b11cc21810e0f1adc6aa6b17b0a641491c763ad09b45c` |
| `JainFirst/Pairwise/HamiltonianImageContinuationChartEnergy.lean` | `edcedee0c07303412dbd87ac15f89f744ac079b8c5a0d216c2978ec5fe0441b4` |
| `JainFirst/Pairwise/HamiltonianImageContinuationParameterFredholmAudit.lean` | `71bba5aab5ac4807029a2210330a9e4d203965b3e5fcfb52b99559ef3834c781` |
| `JainFirst/Native/GluingNodalMatchingNormAudit.lean` | `bade2e13b12905d24e3a84c02f579ac52d9cd8e985befccb1fb660fa1def840a` |
| `JainFirst/Pairwise/HamiltonianImageContinuationChartEnergyAudit.lean` | `443e5db0e36ee64e994a71c6a5e52339d84ad7086152136483401d3fc1362a0b` |

## Six supporting blueprint updates

Independently read all six new evidence paragraphs against their original mathematical contracts. They correctly distinguish the finite perturbation dimension from the geometric homotopy parameter, fixed-configuration neck bounds from uniform family bounds, and retained interior density from full compactification. The regularity paragraph correctly reuses the existing residual-selection route after the actual relative-family hypotheses are established.

`check_evidence.py` compared all **586** active records against `blueprint-before-evidence.json`. Exactly the six authorized records differ, and only their `files` and `evidence` fields changed. Every other field—including statements, statuses, dependencies, assumptions and selected witnesses—is unchanged. Existing file references and evidence text are preserved; the six catalogue records now match their active records exactly. All six actions remain Open.

`check_receipts.py` independently verified that all eight protected file hashes equal the saved baseline, including frozen structure, layout positions, layout areas, header template, build script, toolchain, manifest and umbrella import. The coordinator's receipt records the actual blueprint rebuild as passing. This referee did not run another rebuild or claim a visual inspection. Results are saved in `referee-evidence-check.json` and `referee-receipt-check.json`.
