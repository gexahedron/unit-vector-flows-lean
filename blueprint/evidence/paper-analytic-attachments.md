# Paper-specific analytic attachments

**4 December 2026. Two further complete actions are formalized:** the actual nonlinear Cauchy–Riemann residuals on the remaining original graph-disc completions, and the original-weight error of the actual restored preglue equation at every ordinary stage. A third package constructs the literal cylindrical ordinary-count sections and a joint initial spectral weight, while preserving the Open status of the stronger family/comparison/homotopy action.

The current blueprint has **557 actions and 1180 arrows: 418 Formalized, 135 Open and 4 Conditional**. This contribution changes two statuses, preserves every action statement and input arrow, and reuses the frozen positions. The complete proof of Jain's conjecture remains open.

The [integration receipt](paper-analytic-attachments.json) binds all sources, strict commands, preserved logs, audit inventories and independent reviews. The earlier [geometric package](paper-geometric-attachments.md), now merged through PR #2, supplies the actual branes, full finite cylindrical chord carriers, literal all-stage preglues and native graph-disc tubes used here.

## 1. Actual nonlinear sections on the original graph-disc branches

The new graph package constructs the nonlinear section itself. On a constant-factor chart its expression reads the two Cartesian derivative slots of the original completed raw jet:

\[
\mathcal F(\xi)=D_y\xi-A(V\xi)D_x\xi.
\]

Here \(V\) is the original Morrey value reader and \(A\) is the actual almost complex structure pushed into the chosen geometric chart. The coefficient is evaluated only on a genuine chart neighbourhood. Smoothness follows from local superposition on the compact disc and bounded multiplication in the actual \(L^q\) target. On the represented dense smooth core, this completed expression equals the actual manifold Cauchy–Riemann residual almost everywhere.

For inactive triangle and antidiagonal factors, the construction obtains a real adapted chart from the actual totally real embedding. It constructs the physical tube and the residual together. Moving trine and hemisphere factors, and constant equator factors, use the existing concrete local constructions. The finite product has explicit continuous linear splitting and assembly on both the original source jets and the target \(L^q\) functions. The original vertex/stage coordinate regroupings act through genuine manifold derivatives; their complex-structure identities are proved explicitly.

The two final endpoints are:

- `exists_graphVertexNativeFibreSection` in `JainFirst/Floer/GraphVertexDiscSection.lean`;
- `exists_graphStageNativeFibreSection` in `JainFirst/Floer/GraphStageDiscSection.lean`.

For every point in the original native Maslov-two evaluation fibre, they retain its **full integral disc class**, **exact quotient point**, and **source mark 1**. The resulting `GraphDiscSection` carries one shared neighbourhood, represented core, map, frame and residual, with actual original off-shell boundary support, smoothness on the core, zero residual at the centre, and the physical residual identity. The exponent is finite and greater than two, as required by the Morrey construction.

This closes `round-minimal-disc-charts--remaining-nonlinear-residuals`. It does not assert that a newly constructed tube equals an arbitrary independently chosen existential tube. Instead, the tube and nonlinear section are constructed in one datum, so their identities are available for the same witness.

The larger `round-minimal-disc-charts--required-graph-regroupings` endpoint stays Open. Its boundary-frame compatibility, full and sliced Fredholm/index/surjectivity results, automorphism slice, nonlinear marked quotient chart and evaluation differential are still separate obligations. In particular, constructing the physical section does not by itself prove the whole round-disc regularity lemma from the manuscript.

## 2. The restored equation has the required preglue error

The new `OrdinaryStagePreglue*` sources attach the literal preglue to its actual completed nonlinear equation. The centre is allowed to be a smooth geometric preglue that does not solve the Floer equation. Its genuine first-jet background constructs the spatial coefficients, moving trace planes, tube and section on the original weighted completion.

The measured centre residual is restored to the equation. For each represented smooth core state, the resulting completed map is exactly

\[
\mathcal F_R(b)(s,t)=e^{\delta|s|}\,e_{R,b}(s,t)
\left(\partial_su_{R,b}+J_t(u_{R,b})
\bigl(\partial_tu_{R,b}-X_{H_t}(u_{R,b})\bigr)\right)
\]

almost everywhere, where \(e_{R,b}\) is the actual frame of that same tube. Thus \(\mathcal F_R(0)\) is the physical error of the preglue, with the original weight included. It is not made zero by subtracting an unrecorded centre term.

The final theorem is `exists_allStage_restoredPreglue_error` in `JainFirst/Pairwise/OrdinaryStagePreglueEquation.lean`. Its only construction inputs are the original `OrdinaryStageFamily`, its retained `StageWeight`, the actual stage and full chords, and the actual matching broken strips. It constructs the completed section and its offset; neither is an input premise.

For the given stage and chords, it chooses \(\kappa>0\) before the strips and neck parameter. For each fixed broken pair it then chooses \(K>0\), before \(R\), such that for every sufficiently large neck there is a literal restored preglue satisfying

\[
\|\mathcal F_R(0)\|_{L^4}\le K e^{-\kappa R}.
\]

The weight \(\delta\) is unchanged throughout. The constant may depend on the fixed broken pair; the theorem does not claim one constant for all strips.

At a height stage the stronger intermediate theorem also proves \(\delta<\kappa\). The base and combined all-stage theorem assert \(\kappa>0\), without claiming \(\delta<\kappa\) for an arbitrary retained `StageWeight`. The active right-inverse consumer asks for a norm bound uniform in \(R\), for which positive exponential decay is the relevant error input. Any future coupling to an inverse norm that grows with the neck, and the separate admissibility of full base end operators, still require their own proofs.

Two details are necessary for the complete construction:

**The frame comparison is uniform in the neck.** The middle-chart estimate is transported into the native section by a chart comparison fixed before the neck. The actual centre frame is a product of the original sphere rotations and has norm comparison exactly one. Consequently a tube whose radius or transport depends on \(R\) does not introduce an unproved \(R\)-dependent factor into the error bound.

**The empty stage is included.** The base Hamiltonian is written in the original full-dart coordinates by reindexing the existing local first-sphere heights. The new `base_height`, `base_chordFlow_block` and `base_chordFlow_local` prove exact identities for the original selected datum and its flow. They do not select a different Hamiltonian or compatible structure. Original local finite-energy strip tails give the full-dart first-jet profiles; these construct a bounded true background and the actual coefficient section at the same base preglue. The whole-product residual is bounded by the finite sum of its literal vertex-factor residuals. The positive constant `1 + sum` also covers an empty vertex index set. No simultaneous whole-product end nondegeneracy or new base spectral-weight premise is inserted.

The `RestoredPreglue` datum retains its original construction certificate: the actual selected middle-chord chart at a height stage, or the complete original `BasePregluePacket`. It also retains the map, geometric axes, transport, coefficient section and measured offset. The endpoint explicitly proves that the chart centre is that map and that **every state of the chart has the original entire exterior chord paths**. These assertions are explicit because the chord parameters of `SectionRealized` alone do not encode end values.

This closes `preglue-error--proper-stage`, including the protected empty stage; the disjoint final stage is vacuous. Uniform nonlinear remainder estimates, a uniform right inverse, the correction step, native recovery of zeros, uniqueness/coverage and the final collars remain separate actions. No uniform tube radius or jointly smooth choice of transports/backgrounds in the neck parameter is inferred from this error estimate.

## 3. Original cylindrical ordinary-count sections and one first weight

The cylindrical package constructs the geometric premises required by the existing native analytic theory for the literal retained `actualSharedData`.

The compact end embedding is the original `nativeTraceEndStageParam` followed by the actual ambient coordinate diffeomorphism. The retained endpoint nondegeneracy passes through the same Hamiltonian time-one flow and that coordinate derivative. The moved lower parametrization is pointwise identical across the retained reference family because their Hamiltonian flows coincide; their different almost complex structures are not identified.

At all three planar crossings, the upper tangent is proved equal to the tangent of an actual open horizontal end cylinder contained in the original trace brane. A smooth lift into the existing embedding gives tangent inclusion, and the Lagrangian dimensions give equality. This argument uses the original trace atlas and includes its polar points. The actual lower graph has nonzero slope, so its planar tangent is complementary to the horizontal line. Combining this with the retained compact complement gives the true full-brane tangent complement.

`outgoing_uniform_sections` and `incoming_uniform_sections` in `JainFirst/Pairwise/CylindricalGraphFredholm.lean` then construct native nonlinear sections, their same-tube reference Fredholm derivatives and small-weight families for **every strip in the full ordinary carrier**. Incoming strips between different components are included. Each analytic window is chosen before the strip.

`exists_joint_count_spectral_weight` in `JainFirst/Pairwise/CylindricalGraphFredholmWeight.lean` chooses one first weight by intersecting the compact spectral window with all outgoing and proper incoming analytic windows. The index sets of stages are finite. The same retained height, reference family, original compact chord carriers and gap realizations are preserved, and the one resulting positive weight is available before any strip is chosen.

This strengthens the existing compact spectral construction at the point of **initial selection**. It does not accept a previously fixed compact-only weight and silently replace it.

### Why the full cylindrical Fredholm action remains Open

The old compact-only selection does not itself control the planar cylindrical spectrum. At a negative graph slope \(m\), the planar constraint involves the positive angle \(-\arctan m\); a weight chosen using only compact gaps has no supplied comparison with that angle. The joint first-selector now resolves the simultaneous choice for the literal ordinary count problems.

Two broader attachments remain. A general admissible perturbation family still needs actual common chord coverage and frozen end coefficients. The manuscript's comparison and homotopy strips also have an \(s\)-dependent moving lower boundary. Its stated straightening by \(\Phi_{-(1-t)\rho(s)}\) produces an \(s\)-dependent equation. Formalizing those problems requires the actual section and linearization conjugation, the full limiting end paths and boundary-plane identifications, and a single initial weight that includes those windows as well.

Accordingly `cylindrical-test-curves--all-strip-fredholm` remains **Open**. The ordinary-count construction is recorded as supporting evidence, not as a proof of the larger family/comparison/homotopy statement.

## Verification and coordination

All **29 new Lean sources** passed strict local checking with Lean **4.36.0** and `-DwarningAsError=true`: **26 implementation origins and 3 audit modules**. The disjoint exhaustive inventories are:

| Package | Implementation origins | Declarations | Private declarations | Required exported heads |
| --- | ---: | ---: | ---: | ---: |
| Graph nonlinear residuals | 12 | 321 | 197 | 71 |
| Restored preglue equation and error | 9 | 305 | 200 | 63 |
| Original cylindrical count sections | 5 | 169 | 88 | 34 |
| **Total, disjoint owners** | **26** | **795** | **485** | **168** |

The audits inspect actual declaration origins, including generated/private declarations, and require the expected public heads to be exported from the correct owners. Recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

Successful commands, strict logs, source hashes and all five output companions are preserved. Direct imported artifacts are recorded before and after each final check and verified current. Configuration timing is stated exactly in each receipt: the cylindrical checks recorded the toolchain and dependency manifest after each compilation, and the Lake configuration at final verification. No unrecorded historical snapshot is claimed. Direct-runtime preglue checks additionally retain the compiler and explicit artifact-search configuration. This is scoped verification of the new sources and their recorded dependency boundary, not a fresh strict replay of the entire project.

Independent source and action-contract reviews confirm the original witnesses and the scopes above. Root independently reviews the complete preglue action, including the shared-authored generic offset helpers; the other review explicitly excludes its author's own helper contributions from independent coverage.

Every Lean source is additive. Previously verified geometric sources, Quadradot's sources, Claude's `StagePerturbation`/`StageRegularity` and selected-data sources, and the other Codex gluing/native-recovery sources are preserved. Current upstream coordination is included. No root umbrella or pinned dependency configuration is changed.

## Paper correspondence

The reviewed R45 passages agree with these constructions. The round-disc lemma concerns the actual triangle/equator/antidiagonal products used here. The ordinary cylindrical test curves and the subsequent moving-boundary straightening have the distinct scopes recorded above. The preglue estimate retains the selected physical data and original weight.

No manuscript correction was indicated by this focused review, so the manuscript is unchanged. The unformalized family, linearization, marked-chart and gluing statements remain explicit obligations; this review does not certify the full proof in the paper.

See the [paper correspondence review](paper-analytic-attachments/paper-analytic-correspondence-review.json), [cylindrical scope report](paper-analytic-attachments/cylindrical-fredholm-scope-report.json), and [complete integration receipt](paper-analytic-attachments.json) for exact sources and preserved evidence.
