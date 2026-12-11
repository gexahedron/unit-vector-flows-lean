# Independent audit of atomic obligations and the local trine inverse

Inspected source: gexahedron/unit-vector-flows-lean, commit
a1f74cbc2ea4fdb5ff84fa174f6b5d8f3de3525d, on 11 December 2026.
This is a read-only mathematical/source audit. No Lean compilation, proof
acceptance, blueprint status promotion, or repository edit was performed.

## 1. Decisions supported by this audit

1. The two nonlinear-remainder actions retired in PR 313 still represent
   explicit formalization work. The supplied reports give paper arguments,
   including a new joint weighted Banach-space Hessian argument in the
   end-breaking case. They are not existing compiled theorem applications
   with all hypotheses already discharged. The proofs may be useful and
   mathematically sound, but retirement does not remove that work.
2. The proposed local trine extension of the ordinary-disc inverse
   obstruction has a coherent same-row proof route. I found exact source
   results for the principal-symbol identification and for the actual
   boundary-plane frames that remove two suspected geometric gaps. The
   specialization still has to be proved and checked; the ordinary theorem
   alone cannot be cited as its conclusion.
3. Selecting common cylindrical end data does not currently remove the
   compact-comparison action. The protected empty ordinary stage uses the
   special first-sphere Hamiltonian, and the protected disjoint final stage
   uses zero Hamiltonian; neither is literally the common generic height
   of the cylindrical EndFamily. Endpoint repairs would be new work.

The audit respects the current external claim restoring twelve other
single-statement actions, and the separate ownership of the four
index/energy deductions in #318. Neither scope was modified here.

## 2. What the nonlinear retirements actually require

The complete original records, including assumptions, frame-producer
contracts and consumer rewrites, are preserved verbatim in
nonlinear_retirement_original_contracts.json. Their source snapshot is
5540b7a7cd6707adc3952da36af914702e7d9579, as recorded by the prior referee.
The prior published report is preserved in nonlinear_retirement_prior_report.md.
Its source is blueprint/evidence/proof-reduction-20261211-b3c/agents/referee-nonlinear/.

### Composition remainder

Original action: continuation-homotopies--composition-nonlinear-remainder.

For every retained composition pair b and the unchanged uniform-frame
construction, find one rho > 0 and K >= 0 before the neck tau, such that
the closed rho-ball lies in the actual weight-delta coordinate region and

    N_tau(x) = F_tau(x) - F_tau(0) - DF_tau(0)x,
    ||N_tau(x)-N_tau(y)|| <= K (||x||+||y||) ||x-y||.

The source is the original completed source; the same relative parameter,
two comparison members, outer and intermediate full chords, preglue and
nonzero centre offset must be retained. No inverse or regularity can be
assumed. The original source snapshot has exactly three prerequisites:
composition-preglue, composition-preglue-error and composition-uniform-frames.

The retirement report constructs a finite bounded feature model of the
literal H-family by adding the bounded clocks b(s+tau), b(s-tau), the
round-trip shear clock, g(tau)=smoothTransition(tau), and
relativeScale(tau)=g(tau)exp(-tau). It then argues that the actual Hamiltonian
and natural readout yield common smooth coefficient maps on a compact
feature neighborhood. Only after this uncompiled family construction and
exact same-equation attachment does the report invoke
ContinuationBreakingNonlinear/Core.lean:exists_fixedRemainderConstants.

This is a useful proposed implementation: it avoids inventing another
analytic theorem for the state-only estimate. It is not zero new
formalization work. The exact bounded-feature Hamiltonian identity,
coefficient-domain restriction, actual first-jet attachment and same
completed-section identification must be established for the H-family.
Those statements must not be added as unexplained obligations inside the
uniform-frame producer's evidence while the original remainder action is
removed from the count.

### End-breaking joint remainder

Original action: continuation-homotopies--end-breaking-nonlinear-remainder.

For each retained e=(v,w,tau0), find rho > 0 and K >= 0 before the gluing
neck R, such that the closed rho-ball about (0,0) in X_(e,R) x Real lies in
the actual coordinate region and

    N_R(p) = F_R(p) - F_R(0) - DF_R(0)p,
    ||N_R(p)-N_R(q)|| <= K (||p||+||q||) ||p-q||.

The real variable sigma moves the genuine homotopy parameter tau0+sigma;
it is not fixed. The original nonzero centre residual, product source,
physical phase, weight, frame and parameter interval are retained. The
original prerequisites are end-breaking-preglue,
end-breaking-preglue-error and end-breaking-uniform-frames.

The report explicitly derives an additional joint estimate. It writes

    F_R(x,sigma) = e_R + A_s x + P_R(sigma,V_R x) A_t x
                    + B_R(sigma,V_R x) A_0 x + c_R(sigma),
    c_R(sigma)(s,t) = exp(delta |s|)
                      [f_R(sigma,s,t,0)-f_R(0,s,t,0)].

Here B_R is the fibre Hadamard factor, not division by the fibre variable.
The report uses the fixed physical support |s| <= L=|tau0|+3 of all
positive-order sigma derivatives to claim

    ||D^2 c_R(sigma)||_L4 <= C_f exp(delta L)(2L)^(1/4),

uniformly in R. It correctly identifies dominated differentiation in the
weighted L4 target as necessary. It then derives a bound for the full
joint Hessian of P_R(sigma,V_R x) A_t x and the analogous B_R term,
including the sigma-sigma and mixed state/sigma derivatives. Finally it
integrates on the convex original source ball and invokes
StripGluingNewton.lean:quadratic_estimate_of_derivative_bound.

These are real outstanding analytic deductions. The report itself says
that applying the state-only theorem to X_R x Real does not establish
them. No checked specialized theorem realizing this joint weighted
argument is supplied by the retirement report, which explicitly says that
no compilation was performed. Replacing the node by its frame ancestors
leaves the proof obligations necessary at its original consumers,
end-breaking-physical-jets and end-breaking-value-uniqueness.

### Accounting recommendation

Restore the two original Open actions, with their original mathematical
contracts and witness restrictions. Retain the retirement reports as
implementation plans and sources. A future exact checked specialization
could mark either action proved; a genuinely different proof avoiding the
estimate could remove it. Merely providing a paper derivation and moving
that derivation into ancestor or consumer evidence does neither.

The two records are independent of the twelve-action restoration claim
and the four index/energy deductions in #318. Restoring them would be an
honesty correction of +2 Open actions, not a simplification. No new proof
obligation is created by recognizing work that was already necessary.

## 3. Exact generic inverse-obstruction contract

The theorem
DiscSpliceCutoffLongNeckMeasuredRow.measuredDiscRow_no_bounded_inverse_of_native_neck
applies to a supplied actual ConformalRetainedDiscSection Q at node zero,
scale epsilon=exp(-3R), with its original FaceConformalW1p source and its
original Lp target for faceConformalMeasure. It requires:

- The exact almost-everywhere row identity
  D_R d = jet_s(d) + J_R jet_t(d) + Z_R jet_value(d).
- A fixed real complex structure J0, with J0(J0 v)=-v.
- A fixed covector ell and vector v with ell(v)>0.
- Uniform coefficient bounds ||J_R-J0|| <= eta and ||Z_R|| <= eta on the
  physical middle half-annulus exp(-2R) <= |z| <= exp(-R).
- On both angular edges, the actual boundary-plane estimate
  |ell(J0 w)| <= eta ||w|| for every w in Q.native.chart.planes.
- The explicit numerical inequality of the theorem.

It does not ask that v lie in the frozen boundary plane, or that that
plane be Lagrangian. In real dimension six a rank-three frozen plane
Lambda0 makes J0 Lambda0 a proper subspace, since J0 is invertible. Choose
a nonzero continuous linear functional annihilating J0 Lambda0, then choose
v with ell(v)>0. Finite-dimensional linear algebra supplies the covector
once the actual J0 and Lambda0 have been identified. No new compatibility
or Lagrangian theorem is necessary for this particular dual argument.

The compiled ordinary specialization cannot be substituted for a trine
specialization. The active local-S action quantifies over the local trine
row, and its coefficient/plane adapters must be proved for that row.

## 4. Local trine specialization: exact source bridges

All shortened filenames in this section lie in
JainFirst/Unconditional/DiscNonlinear/, unless explicitly prefixed Pairwise/.
Fix the same retained trine face b, original chord x, attaching side j,
datum F.data aL and transport selected in W before scale. Set

    Q_R = W.trineMeasured x j b 0 (exp(-3R)) hpos,
    f0 = TrineFace.preglue b 0 one_pos.

### Frozen finite features

RetainedNativeDiscTrineActualTransport defines the one fixed smooth lift
R.fixedLift on [0,1] x closedDisc. It supplies both actual matrix readback
and identity away from the cutoff. Although it has no field named
fixedLift_at_mark, that equality is derived directly: evaluate readback at
p=(node+1,t), use matrix_identity_off_cutoff and
discCoordinate_eq_one_of_far. Thus fixedLift(t,1)=Id for every t in [0,1].

Take the fixed smooth map

    F(t,zeta) = nativeTrineFeatureReadout (x.val chordStart)
                  (t, fun i => R.fixedLift i (t,zeta)).

CompletedTrineFacePositiveScaleFeatures.jointPositiveScaleTrineFeatures_eq_actual
identifies F(t,discCoordinate(...)) with the actual retained feature map.
DiscSpliceCutoffLongNeckFeatureJets.exists_discMiddleAnnulus_fixed_feature_freeze
therefore gives uniform O(exp(-R)) control of both the feature displacement
from k0=F(sideTime j,1) and its source-factor-scaled first derivative on the
physical middle annulus. The true source factor also obeys
a_R <= 2 exp(-R), by discAnnulus_faceSourceFactor_div_radius, exactly as
in the existing ordinary-symbol proof. Hence the full scaled background
approaches (0,(k0,(0,0))).

The limit k0 is an actual feature, not an arbitrary point in a closure:
jointPositiveScaleTrineFeatures_eq_exterior realizes it at epsilon=1 and
p=(1,sideTime j). This proves membership in the original coefficient
domain using W.PhysicalDomains. No enlarged fake domain is required.

### One fixed coefficient model and the exact row

TrineFace.preglue_spatial_midpoint_eq_original_chord fixes the only
f-dependent midpoint entering the finite ambient model. The same rewrite
is already implemented in
RetainedJointOriginalDiscWTrinePhysicalCoefficientReadback via
scaledTrineFaceCoefficients_eq_of_midpoint and
W.trinePhysicalEquation_ae_fixed_midpoint.

CompletedTrineFaceMeasuredScaledFiniteDerivative.
trine_measured_derivative_ae_scaled_finite_coefficients supplies the exact
almost-everywhere derivative on the original measured jets and measure.
Its supplied hypotheses are the literal S, hP, hSame and hTube from
(W.trine ...).property, together with the same range/domain data in
W.PhysicalDomains. The fixed-midpoint equation proof shows exactly how
these fields are extracted without replacing the selected row.

CompletedTrineFaceScaledCoefficients gives smooth principal and zeroth
maps on the true open Gram domain. At scale zero and both source jets
zero, scaledTrineFaceZeroth_exact gives zero for every vertical variable.
Its vertical derivative is therefore zero. Continuity of that derivative
and of the principal map on the original domain yields the required
coefficient freezing. A rate requires an explicit local derivative bound;
mere continuity is enough to rule out a uniform inverse bound.

### Actual frozen principal is a complex structure

The ordinary Strip-only result
Pairwise/TrineSpatialResidualPrincipalCenter.trineSpatialResidualPrincipal_at_center
would not be an adequate direct application, because the preglue is off
shell. There is, however, an exact off-shell theorem already available:

    CompletedTrineFaceIdentification.
      completedTrineFaceResidualPrincipal_eq_pair.

It takes arbitrary f, its actual transport T, the supplied literal tube S,
hTube, a closed-strip point, a fibre point in the true radius and the true
coefficient-domain membership. It does not assume the centre solves the
Floer equation. Evaluate it at the reference exterior point p=(1,sideTime j)
and vertical variable zero. The principal coefficient ignores source jets
and scale, so its frozen value is exactly S.pairPrincipalInFrame D p 0.
This is conjugation of the actual D.complexStructure by S.tube_frame.
Consequently J0^2=-Id follows by linear-equivalence cancellation and the
original almost-complex identity. The trine-specific paper argument needs
this explicit bridge; no extra geometric assumption is concealed here.

### Actual boundary-plane freezing

CompletedTrineFacePositiveScaleAxisFrame gives an explicit fixed-Hilbert-
space frame obtained from trineSpatialIndexAxisGram and the actual finite
features. Its theorems jointPositiveScaleTrineAxisFrame_eq_actual,
jointPositiveScaleTrineAxisFrame_range_and_injective and
jointPositiveScaleTrineAxisFrame_eq_exterior identify its range with the
same actual native plane and its exterior limit with one fixed injective
three-column map. Compose with the inverse of the one fixed Hilbert
equivalence to work in TrineArcFibre.

One can now apply the existing
DiscSpliceCutoffLongNeckTraceRank.eventually_small_on_constantRank_nativeTrace
on the image of actual attaching-edge features, as the ordinary proof
does. Alternatively, if A0 is the fixed injective three-column map, choose
m0>0 with ||A0 q||>=m0||q||. For ||A-A0||<=m0/2, every w=Aq satisfies

    |ell(J0 w)|
      = |ell(J0 (A-A0)q)|
      <= (2 ||ell o J0|| / m0) ||A-A0|| ||w||.

The finite Gram formula is smooth at the actual exterior feature, so the
feature-freezing estimate gives the needed uniform smallness. Finrank=3
alone would not prove this convergence; the exact frame/range results do.
DiscSpliceCutoffLongNeckPhysicalPolar.discNeckLogPolar_angular_edges proves
that both angular values 0 and pi lie on the same physical attaching side.
Thus only this one frozen plane is needed, not two unrelated end planes.

### Verdict on the candidate obstruction

The chain above gives a coherent same-row mathematical specialization of
the generic obstruction. The remaining feature, symbol, trace and final
assembly wrappers are explicit uncompiled proof work. No inspected source
already states the local trine no-uniform-inverse theorem, so this audit
does not certify such a Lean theorem or change the action's status.

Nevertheless the candidate identifies a serious consistency issue for
the still-open uniform inverse contract. Narrowing that contract from
ordinary discs to trine discs does not itself resolve the long-neck
mechanism. The relevant repair must be checked against the exact local
row, its target and its inherited source norm.

## 5. Weaker inverse growth is not yet a full gluing simplification

The separate quantitative review local_trine_inverse_review.md establishes
from the existing same-W residual and nonlinear constants that Newton
existence only needs M(epsilon)^2 sqrt(epsilon) -> 0. I checked the algebra:
with r=2 M e and a quadratic difference constant L, the Newton map has
Lipschitz constant at most 4 L M^2 e. Thus a polylogarithmic inverse loss
would be harmless for existence, if an actual upper bound were proved.

This condition does not give the present uniform small-value uniqueness
contract. The direct original-value absorption becomes

    ||y|| <= M e + 2 K M ||V y|| ||y||,

so it requires M||V y|| small. Unquantified value convergence cannot supply
that inequality for an unbounded M. Any corrected proof has to establish
a quantitative solution estimate or a sharper nonlinear composition
bound, or consistently replace the norm and all of its readback uses.
Such work cannot be silently moved into collar coverage. The generic
inverse lower bound also supplies no inverse upper bound.

## 6. Common end-tuple proposal: no honest action reduction yet

The existing CylindricalEndData/Selection/Main.lean theorems
endTupleResidual and exists_endTupleRegular_mem_ball already implement a
finite residual intersection. This supports choosing data jointly when
the exact same compatible family is available.

However CylindricalEndData/Interfaces.lean:EndFamily.sameHamiltonian binds
all ends to the same generic height H_a. OrdinaryStage/Interfaces.lean
protects the empty stage as vertexProductStripData with the special
first-sphere Hamiltonian H_epsilon and, in the disjoint case, the final
stage Hamiltonian as zero. HeightStage only covers the other stages.
The tempting identity ordinary stage = cylindrical end therefore fails
at the endpoints under the current contracts.

Aligning intermediate stages could reduce repeated choices, but it does
not remove the compact-comparison action types while both endpoint
comparisons remain. A proposed tiny-height perturbation of the final
stage would need its own disjointness and same-weight/readback proof; the
empty-stage base computation would still need repair. I do not recommend
counting this as a simplification until an exact replacement proof and
its complete net workload have been provided.

## 7. Additional atomicity flags, without registry edits

The active continuation-analysis--parameter-sections record should be
reviewed for the distinction between joint section smoothness and native
atlas/zero-correspondence/overlap construction in its assumptions and
evidence. The active face-pregluing--disc-slice-inverse record includes
normalization construction and continuity, a closed kernel, actual inverse
identification and the quantitative bound. If these are independent
unproved constructions, listing all of them under one action is not an
honest atomic count. This report does not propose a new split without
first preserving and reviewing the exact original contracts with their
current owners.

The recorded 24-Open frontier at revision 53 must not be presented as a
reduction in total formalization work merely because these and the prior
retired deductions were relocated into evidence. A valid future workload
comparison must account for the original mathematical conclusions,
the actual checked theorem applications replacing them, and all newly
required same-family adapters.
