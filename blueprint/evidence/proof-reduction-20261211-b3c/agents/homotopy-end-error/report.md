# Fixed-H homotopy end-breaking error: complete direct deduction

Target: continuation-homotopies--end-breaking-preglue-error.
Baseline: 5540b7a7cd6707adc3952da36af914702e7d9579.
Scope: source inspection and complete mathematical argument; no builds, edits to canonical files or subagents. This is a proposed direct deduction for independent review, not a fresh compiler or axiom receipt.

## Verdict

The PHYSICAL weight-delta L4 error contract is a direct consequence of existing generic theorems, with **zero new analytic precursor**. The crucial point is to instantiate the arbitrary ContinuationData K of the physical residual theorem with the literal H_(tau0,c*). Neither state regularity of K nor an identification of H with a selectedPaperK record is needed.

This is not a direct call to the existing paperResidualBounds wrapper: its PaperContinuation cases do not include the homotopy H, and negative_matchedEndJets/positive_matchedEndJets expect exact collars at 0/1. The proof below deliberately uses the universal endpoint supplier at the actual tail cutoffs, then the generic physical theorem. It does not manufacture those fixed-collar certificates.

The bound concerns the physical norm at the original datum, not an arbitrary unbounded changing frame realization. If F_(e,R)(0,0) denotes the original physical offset, its residual is exactly the one below. Any later restored frame readback is handled by its own original physical/readout clause; no uniform frame existence or bound is imported into this error action.

## Original objects and quantifier order

Retain every selected object in the original contract. Write:

* A = retainedData hQ W p s b, the same original autonomous endpoint datum.
* K1 = Kplus and K2 = Kminus, the two originally selected comparison families/members, with the original selected parameters bplus,bminus.
* H = translatedData Kplus.family Kminus.family bplus bminus tau0 c*, with tau0 > 0 fixed as part of the end-breaking configuration e and c* the single retained regular relative parameter.
* L0 = movingLowerTrack ... forward chordStart; L1 = (upperBrane edge h_rho s).support.
* lower_H = HomotopyTrack forward tau0; upper_H = constant L1.
* delta is the **already selected** common continuation weight, with the same OriginalPacketCylindricalWeight proof. No invocation of a weight selector occurs.
* C_x is precisely HomotopyEndBreakingPreglue.coordinates at the original full matched Hamiltonian chord x. This coordinate object is already selected before the component maps and neck R.
* U_e,R is the literal negativeBreakingPreglue or positiveBreakingPreglue in the original preglue action, with central map w fixed and only the autonomous representative v translated by +R or -R.
* i is the original physical ambient inclusion/readout of the edge-first target. The estimate below holds for any fixed smooth finite-dimensional embedding, hence in particular the original one (the full ambient embedding is cobordismFixedBoundary_fullAmbientInclusion). No target norm or embedding needs reselection.

The finite carrier E of actual end breakings is the original one from homotopy-count-finiteness and endpoint index-one finiteness. Constants below may depend on e until the final finite aggregation. They never depend on R.

## 1. Exact H tails, without equating H and K1/K2

HomotopyEndBreakingPreglue/Main.lean:134 and :153 prove negativeExactTail / positiveExactTail for the literal translatedData:

* H.ExactOnStripData A on s <= -tau0;
* H.ExactOnStripData A on s >= tau0+1;
* both boundary tails are L0,L1, including the compactified endpoints.

Their proof uses translatedData_exact_tails and the actual lowerTrack clock identities. It keeps tau0,c*,bplus,bminus fixed. It does not assert H is A in the middle or H equals a comparison member.

Main:195, paperHomotopyEndBreakingPreglues, gives both original BreakingPreglueAt certificates. The arbitrary-tail implementation in Generic.lean places the splice beyond the actual tail by R >= 2*tau0+4, and preserves exactly the original NegativeBreakingPreglueAt / PositiveBreakingPreglueAt conclusion.

In particular, at every sufficiently large R:

* negative support is |s+R/2| <= 1;
* positive support is |s-R/2| <= 1;
* off this window continuationNativeResidual H U_e,R is zero (the certificate's off_splice field);
* the entire buffered splice lies where H is exactly A (splice_exact);
* the map is smooth on the closed strip, and is the SAME chart/flow/cutoff formula as the published preglue.

No homotopy parameter derivative is involved: at the centre of the joint section the parameter displacement sigma is 0, so its physical equation is H_(tau0,c*). The independent neck R does not change tau0.

## 2. Original rates above delta for w and v

ContinuationPreglueResidual/EndJets.lean:41 defines EndpointRateSupplier A L0 L1 delta. It is universally quantified over:

  every K : ContinuationData,
  either end out : Bool,
  every real tail cutoff s0,
  exact coefficient and boundary tails at that cutoff,
  every native solution u of that K,
  and the original full Hamiltonian chord g.

It returns rate > 0, delta < rate and ContinuationEndJetsAt for those SAME maps/chords. It has NO regularity/index premise on the central K.

Obtain the supplier at the original delta from ContinuationPreglueResidual/Paper.lean:152, selectedMoving_rateSuppliers, applied to the original Kplus and the original outgoing/incoming EdgeMemberSpectralRateWeight fields of OriginalPacketCylindricalWeight. Use its FIRST component, corresponding to movingLowerTrack ... chordStart. Both H tails have that same boundary pair. Reading the weight package's stored outgoing/incoming witnesses is not selecting a new weight.

Now apply this one supplier as follows. In these source conventions out=true means the negative s-end; out=false means the positive s-end.

| e sign | central w end | supplier cutoff | autonomous v end |
|---|---|---|---|
| negative | w.true at s -> -infinity | s0=-tau0, with NegativeExactTail | v.toContinuation.false at s -> +infinity, exact ofStripData at s0=0 |
| positive | w.false at s -> +infinity | s0=tau0+1, with PositiveExactTail | v.toContinuation.true at s -> -infinity, exact ofStripData at s0=0 |

The exact coefficient rays are Iic(-tau0) and Ici(tau0+1); boundary equality follows directly from the tail records. The autonomous strip's ofStripData is exact on every ray by ContinuationChordEnds.ofStripData_exactOnStripData.

This yields the originally supplied positive rates lambda_w, lambda_v, each strictly greater than delta, and jets toward the SAME complete matched chord x.val. Set

  lambda_e = min(lambda_w,lambda_v).

Then lambda_e > delta and lambda_e > 0. EndJets.endJetsAt_mono_rate (:55) lowers the two jet estimates to this common rate; it changes no map/chord/datum/weight. This takes a minimum of existing rates, never an unproved stronger end rate.

## 3. Coordinate first jets retain that rate

Apply ContinuationPreglueResidual/CoordinateJets.lean:181, coordinate_endJets, to each map in the SAME C_x and original embedding i. The full chord smoothness is x.property.2.2.1, exactly as in the existing generic error proofs.

It gives constants B_w,B_v > 0 and eventual tail bounds for

  || C_x.chart(C_x.straight map(s,t)) ||
  + || D_within(C_x.chart o C_x.straight map)(s,t) ||
  <= B_map exp(-lambda_e |s|),

uniformly over t in [0,1], with chart membership. The genuine transverse derivative of the full chord is retained by this theorem; the chord is not replaced by a point.

Take B=B_w+B_v. On the positive tail exp(-lambda_e |s|)=exp(-lambda_e s); on the negative tail it is exp(lambda_e s). These are exactly the premises of the physical generic theorems.

## 4. Existing physical generic theorem applies to H itself

Use one of:

* ContinuationPreglueResidual/Compact.lean:171,
  exists_negative_ambient_residual_exp;
* Compact.lean:284,
  exists_positive_ambient_residual_exp.

Despite the file name "Compact", its statement does NOT assume CompactSpace M. It requires finite-dimensional chart/ambient spaces, a fixed smooth embedding i, the original BreakingPreglueAt certificate, and the two coordinate first-jet bounds. Its K is arbitrary, so instantiate K := H above. It has no requirement that w is regular as a fixed-parameter solution; w may have the original state index -1.

The inspected proof uses the preglue certificate's splice_exact to replace coefficients by A ONLY on the actual splice window and hgood's actual germ/formula to identify the native residual. The Hamiltonian flow term cancels with the Hamiltonian in A before taking norms (Core.lean:66). It never replaces H away from that window.

Consequently, for some M_e>0 and all R>=S_e,

  || E_e,R(s,t) || <= M_e exp(-lambda_e R/2)

on the corresponding width-two window, where the SAME physical residual is

  E_e,R(z) =
    d i|_(U_e,R(z)) [ continuationNativeResidual H U_e,R z ].

By off_splice, this vector is zero for |s +/- R/2|>1 in the open strip. All constants are chosen before R. The original component representatives are unchanged.

## 5. Original weight and L4 norm, with no frame precursor

Let c_e,R be -R/2 for negative gluing or +R/2 for positive gluing, and take R>=0. Then |c_e,R|=R/2. Define the actual weighted physical vector

  Q_e,R(s,t) = exp(delta |s|) E_e,R(s,t)

on the original strip, with its original restricted Lebesgue measure. Delta>0 is unchanged, and the weight is still centred at s=0.

ContinuationPreglueResidual/Window.lean proves:

* measure_residualWindow: the width-two window has measure 2;
* weighted_window_decay: on that window, |s|<=R/2+1, hence
  exp(delta |s|) M_e exp(-lambda_e R/2)
  <= M_e exp(delta) exp(-((lambda_e-delta)/2)R);
* norm_weighted_residual_le: the resulting L4 norm estimate has factor 2^(1/4).

The physical residual vector is smooth/continuous on the open strip from the actual smooth preglue and smooth H coefficients. It is therefore measurable. The displayed finite bound and its support in a finite-measure window imply Q_e,R belongs to L4. Equivalently, integrate the fourth power of the displayed bound over the window; this also constructs the canonical L4 class without assuming any completed preglue frame family.

Thus

  || Q_e,R ||_L4
    <= C_e exp(-kappa_e R),
  C_e = M_e exp(delta) 2^(1/4),
  kappa_e = (lambda_e-delta)/2 > 0,

for every R >= R_e := max(0,S_e, original preglue threshold).

This is the actual physical norm in the original ambient target realization. The designated edge-first inclusion is a product of the identity on the planar factor and genuine round-sphere inclusions. CobordismFixedBoundaryAmbientFrame.lean supplies cobordismFixedBoundary_prodDerivative (:68), the exact planar tangent (:153), the sphere inclusion (:163), and its use of norm_mvfderiv_unitSphere_coe (:173); the full inclusion is CobordismFixedBoundaryActualChart.lean:51. Thus one can read the original product physical tangent norm factor by factor through the original inclusion; this does not replace it by an arbitrary chart norm. An arbitrary changing tube-frame norm is NOT silently identified with this physical norm. If a reader instead chooses the sum-of-squares presentation of the same finite product physical norm, its comparison with the source product norm is bounded by the fixed square root of the number of physical factors (independent of e and R), which can be absorbed in C without changing the requested norm.

At sigma=0 the joint section's centre is precisely this H residual; there is no extra term proportional to dH/dtau. This proof asserts no parameter derivative estimate, frame bound, correction or zero.

## 6. Uniformity over the complete finite carrier

If E is empty, choose kappa=1, C=0 and R0=0.

Otherwise choose, after the original finite carrier and its fixed component representatives, but before R,

  kappa = min_{e in E} kappa_e > 0,
  C = max_{e in E} C_e >= 0,
  R0 = max(0, max_{e in E} R_e).

For every original e and every R>=R0, R>=0 and kappa<=kappa_e, so

  ||Q_e,R||_L4 <= C_e exp(-kappa_e R)
              <= C exp(-kappa R).

This covers both signs, all complete original chord carriers and every proper stage including the empty stage. If aggregating over stages, the stage/sign carrier is itself finite for the fixed finite graph, so the same finite minimum/maximum construction applies. It introduces no bound over an infinite family or unbounded attaching-node assignment.

## Dependency and integration ledger

The direct deduction retains all five original Open-record prerequisites:

1. continuation-homotopies--end-breaking-preglue;
2. continuation-homotopies--parameter-limit-classes;
3. continuation-homotopies--parameter-chain-index-identity;
4. continuation-homotopies--bubble-negative-index;
5. continuation-homotopies--parameter-unbroken-convergence.

The actual estimate additionally reads the already supplied original common-weight/rate/end-jet infrastructure; these are proved suppliers, not a new Open action. If any of the above nodes has been retired in this campaign, expand it to its original preserved prerequisites exactly as the coordinator/referees require.

Consumers are end-breaking-uniform-frames and end-breaking-nonlinear-remainder. They must retain the complete original residual conclusion, same H,tau0,c*,R,map,weight/chords and finite carrier. Do not mark the frames, inverse, remainder, or parameter atlas complete from this estimate.

No final named homotopy wrapper theorem was added or compiled in this audit. Acceptance basis proposed here is the complete mathematical deduction from the actual existing generic source statements and proof bodies. If the project requires a fresh compiled final application for this direct deduction, that operational acceptance remains to be done by the coordinator; it does not change the mathematical precursor count.

## Traps ruled out by the source audit

* The scalar exists_eventually_preglue_defect_le_exp alone is not being promoted to a physical estimate.
* H is not equated with selectedPaperK or either selected comparison member.
* The wrappers requiring exact Iic0/Ici1 collars are not applied to H.
* Neither the central map w nor the weight is translated to manufacture those collars.
* A fixed-parameter regularity hypothesis on w is not used.
* Original delta is not shrunk, and a rate larger than an original supplied rate is not chosen.
* The physical residual is zero outside the actual splice by the preglue certificate, not by an unsupported coefficient-support claim.
* No frame family, inverse, parameter-section smoothness or correction is assumed to prove the physical error bound.

