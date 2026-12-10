# Additional disc-value uniqueness retirement: independent source review

## Decision and immutable basis

Accept removal of the separate Open action `collar-coverage--disc-value-uniqueness` by applying already accepted general lemmas at its two actual consumers. The normalized inverse and coherent correction constructions remain Open with their full original contracts. This is a net reduction of **one Open action**, with no new action or weakened premise, once that removal and dependency substitution are applied. This review does not itself edit the active graph or claim a new Lean compilation.

Current immutable review basis: `95d1e5e249c084461e946c0e86252306ee8b9422`; `blueprint/milestones.json` Git blob `ae7d95d4cfda1dae6df55b04a857915ecfef56ab`. The target, all three direct prerequisites, the centre-residual prerequisite and both consumers are byte-for-byte equal as JSON records to the previously read `21ca3137619885117cfc1190e93abbbeec0471dd` graph. The four source files below were also fetched at the current immutable basis. No current contract is reconstructed from an earlier archive.

## Exact current action

**Statement:**

> There are one positive value tolerance and one later scale threshold, common to the complete face carrier, such that every zero y of the retained F_epsilon lying in its coordinate region and K_epsilon, with continuous values below that tolerance, equals the same correction x_epsilon of C. In particular its source norm is at most 2 M norm(F_epsilon(0)), with M the retained inverse bound.

**Assumptions:**

> Use exactly W, C and the retained normalization subspaces and inverses. The candidate y is not assumed to lie in the Newton norm ball. The absorption estimate must use W's actual completed norms and the value-dependent remainder estimate on the coordinate region. Only thresholds may be decreased.

**Original direct prerequisites, all retained at each consumer:**

- `face-pregluing--disc-coherent-corrections` — Open.
- `nonlinear-estimates--disc-completed-norm-estimate` — Proved.
- `face-pregluing--disc-slice-inverse` — Open.

The centre-residual producer is already an explicit prerequisite of the coherent-corrections action. It remains in the dependency closure; it must not be silently removed when transitive reduction is calculated.

## Literal measured-source argument

Fix the original W, one required pair and its complete finite face carrier, and the fixed assignment of attaching nodes chosen before scale. Retain the original coherent family C, its positive Newton radius rho and its scale cutoff epsilon_C. Retain the same normalized subspaces K_epsilon and their original inverses. There is no new selection of W, C, inverse, node, state, representative, datum, weight or map.

For each ordinary or local-S row put Q equal to the original `W.ordinaryMeasured` or `W.trineMeasured`. Write F = Q.equation, D = Q.derivative, V = Q.physicalValue and R(y) = remainder F D y. All norms are the original measured completed norms. V is a continuous linear map, and v(y) = norm(V y) is exactly the physical continuous-value supremum used by the accepted estimate.

### 1. Uniform value-dependent remainder

`RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_remainder` gives common r > 0 and K > 0, with r < W.radius, for every row, attaching node and 0 < epsilon <= 1. Its actual premises are u,v in Q.region and their original readValues in the physical r-ball on the closed strip. Its conclusion is

    norm(R(u) - R(v))
      <= K * ((v(u) + v(v)) * norm(u-v)
              + v(u-v) * (norm(u) + norm(v))).

There is no small completed-source-norm premise. This is the measured theorem, not the separate unscaled spatial-section specialization.

Choose

    nu = min (r/2) (1/(4*max(M,1)*K)),

where M >= 0 is the actual bound of the original normalized inverse. The denominator uses max(M,1), so nu > 0, nu <= r/2 < r and 4*M*K*nu <= 1, including when M=0. The original M remains the bound in the a priori estimate and the conclusion; no inverse constant is replaced.

For any candidate y in Q.region and K_epsilon with F y = 0 and v(y) <= nu, the existing `Q.norm_readValue_le_physicalValue_norm` gives the r-ball premise pointwise. The original closed rho-ball is contained in Q.region, so 0 belongs to Q.region. Linearity gives V(0)=0; definitionally R(0)=0. Apply the two-state estimate to (y,0) and simplify to obtain

    norm(R(y)) <= 2*K*v(y)*norm(y)
                <= (2*K)*nu*norm(y).

The inclusion of zero in the region and the pointwise physical-value control are existing inputs/readouts. Neither step adds a new admissibility hypothesis or a norm comparison.

### 2. Absorb using the same restricted inverse

The existing normalized inverse is an inverse of D restricted to K_epsilon, with norm bounded by M. For y in K_epsilon, applying this inverse to D y recovers y. The norm of the submodule element is its original ambient completed norm. Its operator bound therefore gives

    norm(y) <= M * norm(D y).

Apply the accepted general theorem

    JainFirst.Unconditional.Polygon.Close.norm_le_of_zero_of_apriori

with E equal to Q's actual measured source, F equal to its actual measured target, A=M, Gamma=0, kappa=2*K and value bound nu. Its hypotheses are precisely the preceding inverse estimate, F y=0, the remainder bound, and

    2*M*(2*K)*nu <= 1.

It follows that

    norm(y) <= 2*M*norm(F 0).

The source/target norms, derivative, zero and subspace are literal. In particular this application does not ask that y was already in the Newton ball.

### 3. Enter the original Newton ball and use original uniqueness

The accepted original centre-residual profile gives, for each fixed node,

    norm(F_epsilon 0)
      <= B * exp(delta*(abs(node)+1/4)) * sqrt(epsilon),

with convergence to zero as epsilon tends to zero through positive values. B is common to the complete original ordinary and local-S face carriers. For the fixed finite assignment of nodes choose one later epsilon_* > 0 such that

    epsilon_* <= epsilon_C,
    epsilon_* <= 1,
    2*M*norm(F_{f,epsilon} 0) <= rho

for every face and every 0 < epsilon <= epsilon_*. This is a finite minimum of positive thresholds. It does not assert a bound uniform over all unbounded attaching nodes. An empty face carrier causes no difficulty: the universal requirements are vacuous and a positive subthreshold of min(epsilon_C,1) suffices.

Consequently every candidate y lies in C's original closed rho-ball and the same K_epsilon, and is a zero of the same section. The uniqueness clause already required of C gives y = x_{f,epsilon}. The norm bound norm(y) <= 2*M*norm(F_epsilon(0)) was already obtained directly with the original inverse bound M, including M=0. C supplies uniqueness inside its original rho-ball; no separately named numerical bound of C is needed.

All subsequent readouts are unchanged because the states are equal in the original source; this is not an isomorphism to a different solution or an equality only of quotient classes.

## Exact accepted source heads and evidence

All file links below use the immutable current review basis.

1. [RetainedJointOriginalDiscWMeasuredRemainder.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95d1e5e249c084461e946c0e86252306ee8b9422/JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredRemainder.lean), theorem `JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_remainder`. Inputs include the same W, StageWeight, positive local parameter less than pi, and W.PhysicalDomains; it gives both ordinary and local-S branches. SHA256 `61892031c5f53d507579086643cd8b7f6e5b7e322a183394d57bc5f32a9cf580`; Git blob `96e617b4b5b430a10d79272506cd0f767cddd958`. Acceptance: `blueprint/evidence/joint-original-disc-completed-norm-remainder.json`, verified source commit `b5a05c1c8da45a0f73ac5069be4b417481fc4b6f`, exact matching source hash, warnings as errors and standard-three recursive axioms.
2. [CompletedFaceMeasuredPhysicalBall.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95d1e5e249c084461e946c0e86252306ee8b9422/JainFirst/Unconditional/DiscNonlinear/CompletedFaceMeasuredPhysicalBall.lean), `ConformalRetainedDiscSection.norm_readValue_le_physicalValue_norm` and `mem_region_iff_physicalValue_norm_lt`. These use Q's literal readValue, physicalValue and original tube radius. SHA256 `3d4bc175658d19cd333d0bfbbfe96fe010aab4838d97f1733902e910ac3d8f0d`; Git blob `296ef45d357d0eb2b1c3ee9805ffc004de8d2679`.
3. [SliceValueClose.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95d1e5e249c084461e946c0e86252306ee8b9422/JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean), general `Polygon.Close.norm_le_of_zero_of_apriori` (line 51). It assumes only real normed source/target spaces, a continuous linear D, A>=0, an a priori norm estimate, the literal zero equation, the value-dependent remainder bound, and the scalar absorption inequality. No fixed spatial tube is a hypothesis of this abstract section. SHA256 `95d16a2120fb93e93ec103e9d81cf4adedf070d326854155cabde17235dcc893`; Git blob `8bda55be0851fe06935272defc43ac15db62092f`. It is already the accepted absorption primitive consumed by the proved ordinary/trine collar-value uniqueness sources. The specialized `exists_spatialOffsetSection_zero_unique_of_value_le` is not asserted to apply directly to W.
4. [RetainedJointOriginalDiscWMeasuredCentreProfile.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/95d1e5e249c084461e946c0e86252306ee8b9422/JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredCentreProfile.lean), `RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile`, returning `RetainedJointMeasuredDiscCentreProfile W` with its literal ordinary/localS equation and actual centre readout. SHA256 `951316f2ccade7e70fde9624aaeaa256cc9e367390f3c506a66c19a157fb404e`; Git blob `3fd7ff321b85101bdea68792841c698beaff8f5d`. Acceptance: `blueprint/evidence/joint-original-disc-centre-residual.json`, verified source commit `0880e04ad7df880fbfcac550f0da1f3c88919b55`, exact matching source hash.

This review applies the accepted abstract lemma to the exact original upstream contracts. It supplies no new proof of the normalized inverse or coherent-family producer. No new compiler success, axiom audit, or named same-W adapter is claimed.

## Actual consumers and accounting

The only direct consumers are:

- `collar-coverage--disc-coverage`: slice closeness supplies literal zeros y_m in the original normalized sources, with retained scales tending to zero and small original continuous values. The argument above identifies them with the same selected correction states. Existing cofinal-collar readback then remains exactly the retained one.
- `collar-coverage--parameter-full-convergence`: apply the same identification where its existing argument requires the selected correction rather than an arbitrary small-valued sliced zero. Both directions of its full-convergence/parameter statement and its quantitative original-scale or exact reparametrization clauses remain required.

Substitute the target's three original prerequisites at both consumers; preserve all their other prerequisites, statements and assumptions. The centre-residual dependency remains through coherent corrections. No Conditional record points at the target in the reviewed graph.

Remove one Open record, add zero records, promote zero statuses, weaken zero contracts: **net -1 Open** upon migration. No source, weight, inverse, correction, map or topology is changed. The root's existing thirteen-action publication remains a separate reviewed change until this additional retirement is explicitly integrated.

## Audit appendix: compactification candidate rejected

The possible removal of `ordinary-low-dimensional-compactification` is not accepted in this bounded review.

The Lindelof issue is solved: `NativeInterface.V2.stripModuli_subtype_lindelof` in `JainFirst/Native/StripQuotientLindelof.lean` gives LindelofSpace for every subset of the actual original native translation quotient when the target is second countable. Its SHA256 is `37aaf75144a87da11bc8e65b993de0d5fd84f8302496cd9a073639362f3dbad5`, matching `blueprint/evidence/cylindrical-index-two-boundary-exterior-lindelof.json`. The original selected interior homeomorphisms and local-real charts also fit.

However, `FaceCollars.exists_compactification` additionally requires every original interior sequence to have a strictly increasing subsequence converging to one of the designated interior points or face buildings. The three index-two breaking actions explicitly cover concentration-free profiles. In the concentration branch, `allStage_lowDim_conservation_of_requiredIndex` supplies the retained profiles, OrderedLevelsAlong, SelectedDiscAlternative, energy conservation and class conservation. The `some` branch of SelectedDiscAlternative carries the actual physical first-bubble witness and its 2*pi disc, but it does not itself conclude native FullConverges to the designated marked-node face building.

The separate `disc-native-convergence` theorem reads physical convergence from an already supplied FullConverges premise. It cannot be used in reverse. `disc-raw-full-convergence` concerns the selected correction maps, not every arbitrary concentrating source sequence. Collar coverage likewise starts from designated FullConverges. The retained actual disc/body/node/gauge assembly that establishes this direction has not been supplied by an exact accepted source in this review. Removing the parent would hide that remaining requirement. No arbitrary-building exhaustion, disproved CompactificationFibreAcceptance, or stronger NativeEndGluingAcceptance is invoked.

Independent reviewer proof_elimination accepted the disc absorption deduction and confirmed this compactification exclusion. Both conclusions are source-contract reviews; they leave graph mutation and publication to the root.
