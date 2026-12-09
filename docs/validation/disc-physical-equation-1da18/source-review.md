# Independent source and original-contract review: disc physical equation

## Review result and exact scope

**Source review passes for the five implementation/consumer files identified below. Compiler acceptance is pending.** This report is an independent mathematical and source-contract review by the `paper_review` agent. It is not a Lean compilation receipt, an axiom-audit result, an artifact-receiver result, or authorization to mark the construction of corrections complete.

The contribution owns exactly `face-pregluing--disc-coherent-physical-equation`: for the same supplied coherent correction family and retained original disc-face family `W`, its literal tube maps satisfy the original Hamiltonian-perturbed Cauchy–Riemann equation at every point of the open strip. Ordinary stages include the empty stage. The original local-S branch and both disc sides are included. Correction existence, smooth recovery, finite energy, inverses, and collars retain their separate obligations.

The reviewed base is main commit `692515f71cb2b06ae78c3241d69233c85cfc1c4d`. The root published the claim separately at `27dbde4d77b9fe476f7894dacd39f9ac148f1c79`. The files were reviewed as exact working-tree bytes and then independently read back through GitHub at saved proof commit `f5ae4461061a05d3c3dc7eb99e4c979bd2c10883` in draft PR #139. All six Lean files, including the audit, and the contribution manifest matched the reviewed local Git blob IDs. Their SHA256 values below are the binding for this report. A change to a reviewed file requires review of that change and an updated byte binding.

## Source inventory

All paths in this table are under `JainFirst/Unconditional/DiscPhysicalEquation/`.

| File | SHA256 | Public theorem heads reviewed |
| --- | --- | --- |
| `OrdinaryGeometry.lean` | `68c337654483a18c7712cfc4dec2dc26057384825e4c73cca453044dfea08d48` | `ordinary_tube_coefficient_domain`, `ordinary_tube_coordinate_smooth`, `ordinary_tube_background_smooth`, `ordinary_tube_pair_geometry` |
| `OrdinaryNative.lean` | `4e43901495365be24b7ac6e739d5ac5afe975b52b62dc2e0626ee17044f0bf8d` | `ordinary_native_zero_equation` |
| `Ordinary.lean` | `3859eea7b4d500754ba79a489e573252498013e78ba71f2a25e99741306ed528` | `ordinary_regional_zero_equation` |
| `Trine.lean` | `d7f90fa2a98ad679a0657760f6881433473e3d09c98a88af2fb45fd38854128c` | `localS_regional_zero_equation` |
| `Consumer.lean` | `5bed292ecdf0b800b332dadbd859db641d3c7484c7979ca4eab7bbead582eb8b` | `original_ordinary_correction_maps_equation`, `original_trine_correction_maps_equation`, `original_empty_stage_zero_equation` |

There are ten new public theorem heads. The local-S implementation deliberately reuses the established `RetainedJointOriginalDiscW.actual_trine_measured_zero_regular`; it does not claim that existing bootstrap as new work. The reused source is `JainFirst/Unconditional/DiscNonlinear/CompletedTrineFaceWMeasuredZeroRegularity.lean`, SHA256 `d10e52b075c55867dddc870ccc67db2579749e8337ebaf17624c6a1bd7991e77`.

The five reviewed files contain no `sorry`, `admit`, `axiom`, or `unsafe` declaration. This source inspection does not replace the required exhaustive recursive axiom audit of all actual originating declarations, including generated/private declarations and the credited existing local-S origin.

## Original action and inherited inputs

The original action states that the tube map of every correction zero, at every face in the complete original carrier and every positive scale in the family's range, satisfies the original equation at every interior point. Its assumptions require the literal maps of the same `C` and `W`, the smoothness supplied by the separate smooth-recovery action, and the original residual realization. Native `Strip` membership is expressly not an input; maps, weights, frames, or representatives may not be reselected.

The public ordinary theorem has precisely the relevant input shape: `W`, the original `StageWeight`, a stage and original face, node and positive scale, a state in that exact measured source, membership in its actual region, equality of its actual completed equation to zero, and closed-strip smoothness of its literal physical map. Its conclusion is

```lean
∀ z ∈ openStrip, stripResidual (P.data s) (Q.map d) z = 0
```

No coordinate smoothness, represented-core membership, desired pointwise equation, native-strip existence, finite-energy assumption, bound on a different norm, replacement Hamiltonian, or different source/target realization is added to that theorem.

The exact public smoothness interface was independently checked against PR #128 at immutable head `57df6d3ead188442dbffab30cd1df1678b668eab`. Its `DiscSmoothRecovery.ordinary_regional_zero_smooth` and `Consumer.original_ordinary_correction_maps_smooth` return `ContMDiffOn` on the closed strip for `stripMap (Q.map d)`. That is exactly the smoothness hypothesis in this contribution. The lower PR128 theorem also proves coordinate smoothness and the equation, but this contribution does not import that unpublished theorem or assume those extra conclusions.

## Ordinary proof examination

### The physical tube and the full coefficient domain

`ordinary_tube_coefficient_domain` derives the genuine finite coefficient-domain condition from the same tube's actual vertical frame. It combines injectivity of the sphere-product inclusion differential with the inverse frame carried by `S.tube_frame`. The second domain condition is supplied by the actual ambient inclusion of the same displaced tube point. This is a geometric derivation on the whole actual fibre ball, rather than a new domain hypothesis or a smaller substituted region.

`ordinary_tube_coordinate_smooth` then recovers smoothness of the same continuous completed coordinate from the supplied physical-map smoothness. It identifies the physical map's ambient inclusion with the actual finite tube formula, uses the retained smooth background, and applies the established parametric inverse-function readback with the actual Gram left inverse. Both closed-strip boundary edges are retained. The argument is the established `StageCollarSobolev.ordinary_actual_displaced_smooth` argument generalized from its coefficient-section packaging to the literal retained mixed-stage tube. It does not invoke elliptic regularity again or claim the separate smooth-recovery action.

### Retention of the nonzero preglue residual

`ordinary_tube_pair_geometry` uses the full `mixedStageCompatibleCoreSpatialZerothResidual` alongside the original principal coefficient. It proves smoothness on the actual fibre ball and equality with `S.pairPrincipalInFrame D` and `S.pairZerothResidualInFrame D`. No hypothesis asserts that the zeroth coefficient vanishes at the preglue centre, and no subtraction of the centre residual is silently dropped.

`ordinary_native_zero_equation` starts from the actual weighted weak identity

```lean
(u.val z).2.1 +
  S.pairPrincipalInFrame D z (S.fullBoundedValue u z) (u.val z).2.2 +
  Real.exp (δ * |z.1|) • S.pairZerothResidualInFrame D z (S.fullBoundedValue u z) = 0
```

almost everywhere in the original restricted open-strip measure. It derives coordinate smoothness, actual raw weighted jets and core membership. It substitutes the just-proved coefficient identities without changing the zeroth term. `isWeakCauchyRiemannOn_of_weighted_pair_zero` removes the positive exponential factor from the actual weak derivative slots. `NativePairedCompletedZero.weak_classicalEquation` then upgrades that same weak equation to a pointwise classical equation. Finally the exact frame identity and frame injectivity yield `stripResidual D (S.map u) = 0` at each interior point.

This route does not use `spatialSection_zero_stripResidual_of_contDiffOn`, whose zero-centre-residual hypothesis would be inappropriate for an arbitrary disc preglue. The new proof uses no stationary replacement and retains the actual inhomogeneous centre term throughout.

### Attachment to the original measured row

`ordinary_regional_zero_equation` reads `Q` directly from `W.ordinaryMeasured`. Its only state transport is the already specified `Q.sourceEquiv.symm`; `equation_eq_zero_iff_native` preserves zeros of the same original native chart. `Q.native.weak_section` supplies the exact weighted identity used above. `Q.native.map_eq` identifies the same tube map, and the stored row properties identify the actual planes and compact tube with the preselected transport.

The Hamiltonian readback uses `retainedNativeDiscAxes_hamiltonian`, followed explicitly by `mixedStageCompatibleCore_chordVectorField`. This latter step matters: the first theorem states equality of Hamiltonian fields, while the coefficient identification requires equality of their vector fields. The initial source candidate passed the first equality directly at the latter type; this source-level mismatch was reported, and the reviewed candidate contains the explicit established vector-field conversion. This repair changes no theorem statement or mathematical assumption.

The measured-to-native transport is used separately at each fixed positive scale. No uniform bound on the inverse measured/native source transport is claimed as the scale tends to zero. Such a bound is unnecessary for this pointwise equation result.

The actual selected axes are `retainedNativeDiscAxes ... s`. Their definition uses the original base axes at `s = ∅`, and the ordinary axes otherwise. The supporting Hamiltonian theorem handles both cases and uses the existing chord data when ruling out excluded terminal stages. No nonempty-stage premise is present. The explicit `original_empty_stage_zero_equation` consumer confirms the intended base specialization.

## Local-S and same-family consumers

`localS_regional_zero_equation` extracts only the equation conjunct of the existing `W.actual_trine_measured_zero_regular`, retaining its supplied original chord, side, marked disc, node, scale and measured state. That existing theorem already proves the physical equation for every regional zero. The new local-S wrapper therefore needs no additional smoothness premise and does not construct another tube or correction.

`Consumer.lean` fixes `W`, the entire node assignment, the scale upper bound and the entire dependent state family before specializing any face or scale. Its hypotheses and conclusion refer to exactly those state projections in exactly those measured rows. The ordinary smoothness family is exactly the separate inherited conclusion on those literal maps. The local-S consumer calls the credited established theorem on the same supplied states. There is no `Classical.choose` selecting new corrections and no existential replacement of states or geometry.

The consumer allows arbitrary `εC` and proves the assertion whenever `0 < ε ≤ εC`; it does not prove that such a positive range or coherent family exists. Every coherent family satisfying the original construction's region/zero clauses specializes this universal theorem. Positivity, uniqueness, estimates and continuity of that coherent family remain upstream obligations. The individual equation theorems work at every positive scale, which is stronger than the small-scale conclusion needed by the original action and does not weaken its quantifiers.

## Manuscript correspondence

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`. In its Floer foundations discussion, it fixes

\[
\iota_{X_H}\omega=-dH,\qquad u_s+J_{s,t}(u_t-X_{H_{s,t}})=0.
\]

It then uses genuine broken-strip and Maslov-two-disc ends in the finite boundary calculation for the curved differential identity. `NativeInterface.V2.stripResidual`, in `JainFirst/NativeInterface/V2/Strips.lean` (SHA256 `bc064ab1bd1f6c58aa83509d145fd857c97dc85dd0a2322deef5f023dfaf72b1`), is this same Hamiltonian convention and pointwise equation. The contribution's output is the needed actual equation for the constructed maps, conditional on their separately supplied existence and smoothness. No manuscript amendment is indicated by this reviewed contribution.

## Audit and contribution-manifest source review

**Audit and manifest source review passes; their execution remains pending.** `JainFirst/Unconditional/DiscPhysicalEquation/Audit.lean` has SHA256 `4e80a5de6399f8b8bbb9ed56c598a8c89eca2fd28b5775b0de6a6eeceb9ac0ef`. `ci/lean/contributions/disc-physical-equation-20261209-1da18.json` has SHA256 `f4012dee19ac9ad1ffd457c32845c8d1d2fa351bed7c0f5e96b0db246182cb6f`.

The manifest names exactly the original action and registers six implementation/consumer roots: the five new sources and the credited existing local-S regularity leaf. It separately registers the new Audit root, for seven fresh roots in total. This review does not permit any of those seven fresh checks to be replaced by an inherited output.

The audit directly imports all six actual origins both publicly and with `import all`, distinguishes the full and exported environments, verifies module availability and import modes, and rejects duplicate owners. It registers exactly the ten new theorem heads and the one credited existing local-S head. For each required public declaration it checks export status, absence of a private name, its actual originating module and declaration kind, and closure of the elaborated type: no metavariable, free variable or loose bound variable is accepted.

The audit requests `pp.all`, high depth/step ceilings and lossless JSON records containing the complete elaborated type, universe parameters and structural type fingerprint of every required head. The eventual receiver must inspect the actual captured records for completeness; this source setting alone is not evidence that a provider log or artifact is untruncated.

For every one of the six origins, the audit enumerates declarations by the environment's actual module index, rather than by a name prefix or a hand-selected theorem list. It records public, private and generated declarations alike, rejects empty inventories and duplicates, and calls `collectAxioms` recursively for each declaration. The only allowed recursive axiom names are `propext`, `Classical.choice` and `Quot.sound`; any additional axiom causes an error. Per-origin and total inventories are emitted. Thus required-public checks and exhaustive actual-origin checks are distinct, and the credited theorem's originating helper declarations are included.

No numerical count of successful declarations, checked private helpers, or actual observed axioms is asserted here. Those counts must come from the eventual complete fresh audit transcript and independently checked artifact. This review establishes that the current source inventory and intended audit scope agree, not that the intended audit has already run.

## Remaining acceptance boundary

At this review snapshot, the new proof sources have not been accepted by an exact fresh Lean run. Their elaborated complete public types, exhaustive actual-origin declarations, recursive axioms, output companions, input stability, and the untouched original compiler artifact must still be checked. The audit source and contribution manifest have received the separate source review recorded above.

Even after those executable gates pass, this action's application remains **Conditional** on the exact unchanged original correction and smooth-recovery prerequisites. Source review neither closes those prerequisites nor proves existence of a native strip or a disc collar. No peer source, peer claim, manuscript statement, selected witness, graph dependency, or frozen layout is changed by the five reviewed additive files.
