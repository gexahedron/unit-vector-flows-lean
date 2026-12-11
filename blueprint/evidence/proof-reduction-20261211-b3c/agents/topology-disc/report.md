# Topology and original local-S disc coverage audit

Baseline: 5540b7a7cd6707adc3952da36af914702e7d9579, 660 active nodes, 608 Formalized and 52 Open. Read-only source audit on 11 December 2026 by topology-disc. No Lean compilation, canonical edit, cache operation, commit, push or external-model consultation was performed. Raw source ranges and SHA256 bindings are in raw-source-types.md and source-bindings.json; complete baseline contracts are in original-contracts.json.

## Candidate TD1: retire collar-coverage--disc-coverage

**UNDER REVIEW.** Proposed net change: remove one Open action; add zero mathematical adapter actions. Do not mark any inverse, physical-jet, normalization or proper-ray producer proved. The sole direct consumer is target. Forward all nine original direct needs to target and preserve the ENTIRE original evidence/assumptions, especially the inherited signed-labelled-class premise and original physical-scale bound. This is a deduction on the original supplied objects, not a new unconditional geometry theorem or a newly compiled native wrapper.

The original coverage statement is: for the SAME originally selected S = F.data aL, each actual minimal-disc face and EVERY positive bound on its retained physical gluing scale, every original native strip sequence FullConverging to that designated face is eventually represented by the SAME chosen disc gluing collar below that bound.

### Fixed data and source types

Fix the original local-S packet, weight delta, W, full original face carrier and fixed node assignment, physical normalizations, K, actual restricted inverses, and the ONE previously chosen C. All thresholds below are later restrictions of that C, with no second selection of zeros. Include the inverse of D_e|K_e into the original measured source to obtain Q_e. Then D_e Q_e = id, range(Q_e) = K_e and ||Q_e|| <= M. These are elementary consequences of the unchanged Open normalized-inverse contract, not additional hypotheses.

Use the existing original measured source/target, not the native unmeasured norm. ConformalRetainedDiscSection.physicalValue is exactly the native tube fullBoundedValue composed with sourceEquiv.symm (RetainedNativeDiscMeasuredData.lean:96). The norm in DiscSliceCoordinates.Consumer is therefore the SAME physicalValue norm used by measured remainder and absorption.

Existing heads actually read:

- DiscCollarPreglueCloseness/PaperApplication.lean:116, trineWholeSquareClose_of_suppliedReading, accepts an arbitrary SUPPLIED StripDiscReading at the original fibreDisc and returns whole-compactified-square distance tending to zero at that reading's original scale. It does not choose a new reading or assume a collar.
- DiscSliceCoordinates/Consumer.lean:45, retained_joint_coordinates_original_contract, returns one eta>0 and C>0 before the full original carrier and all nodes/scales 0<epsilon<=1; it produces a state b in Q.region, literal Q.map b=w.map and ||physicalValue b||<=C dist(w.map,preglue).
- DiscSliceCoordinates/Inverse.lean:138, exists_trine_smooth_inverse_fields, produces the actual C-infinity inverse coordinate field xi of every sufficiently close smooth map.
- DiscSliceCoordinates/Completion.lean:123, exists_conformal_state_of_exp_decay, constructs b in the original FaceConformalW1p with Q.readValue b=xi on the closed strip, exact compactified-map equality, and the value bound. This supplies the same returned b, not a separately asserted smoother state.
- SpatialStripClassicalEquation.lean:84, mem_core_of_fullBoundedValue_contDiffOn, gives actual native-core membership from regionality, delta>=0 and smoothness of that state's fullBoundedValue.
- RetainedNativeDiscMeasuredOperator.lean:81, equation_core_ae_actual_physical, identifies Q.equation b on a core state with the prescribed conformal factor, original weight, actual frame and the physical residual of Q.map b.
- RetainedJointOriginalDiscWMeasuredRemainder.lean:42, exists_actual_uniform_measured_value_remainder, is a two-state estimate throughout the original regional source when physical values lie in one smaller fibre ball. It has NO small-source-norm premise.
- Polygon/Close/SliceValueClose.lean:92, eq_of_zero_mem_range_of_remainder_value, identifies small-valued slice zeros with the original Newton zero by absorption into the original closed ball. The absorption precursor is norm_le_of_zero_mem_range at line70.

### Complete coverage deduction

1. Start with the original native configuration sequence and its given FullConverges to this original designated face. The proved disc-native-convergence supplier reads it as the original nonstationary strips, with full original ends, same marked fibreDisc and physical translations/scales. This reading is not applied in reverse.

2. The unchanged OPEN disc-slice-normalization producer supplies one retained sequence of translations and positive scales epsilon_m->0 with vanishing ORIGINAL physical normalization, and preserves convergence to the same stationary component and marked disc. Keep that entire selected reading. Its purpose is precisely to make the physical normalization vanish in the retained coordinates; no transversality, normalization existence, or scale choice is inferred here.

3. Apply trineWholeSquareClose_of_suppliedReading to that supplied normalized reading at the fixed original attaching node. The translated strip map w'_m and the published preglue at epsilon_m have distance d_m->0 on the ENTIRE compactified square. This accepted theorem includes insertion-neck and both-tail control, and accepts separately supplied normalized readings.

4. For m sufficiently large, epsilon_m<=1 and d_m<eta. Apply retained_joint_coordinates_original_contract to obtain y_m in the SAME original measured completed source and Q_m.region, with Q_m.map y_m=w'_m.map and v_m:=||Q_m.physicalValue y_m||<=C_coord d_m->0. The native inverse-coordinate construction is pointwise injective in its actual fibre ball. Thus its y_m is the pullback of w'_m under the original tube chart. The normalization output in step2 and the original inverse contract's identity K_m=the pullback vanishing-normalization kernel give y_m in K_m=range(Q_m). This uses the EXISTING physical-pullback clause; do not silently replace it by an unrelated linear functional on a different state.

5. The coordinate theorem's source construction explicitly has a smooth field xi_m with Q_m.readValue y_m=xi_m on the closed strip. Equivalently, one can retain the displayed witness in Completion.lean while applying Main.lean's proof. Since fullBoundedValue of sourceEquiv.symm y_m agrees with xi_m there, it is ContDiffOn on the closed strip. The original positive delta follows from Q_m.native.realized. SpatialStripClassicalEquation.mem_core_of_fullBoundedValue_contDiffOn gives y_m in Q_m.core, using native.core_eq. Now equation_core_ae_actual_physical plus the LITERAL map equality and the original strip w'_m.equation give Q_m.equation y_m=0 by Lp ext. No smooth-zero regularity theorem is run backwards; the core is supplied by the actual inverse-coordinate field. No zero equation at the preglue centre is asserted.

6. Apply the accepted two-state measured remainder estimate with u=y_m and v=0. Zero belongs to the original region and has zero physical values. Choose the value tolerance below its uniform fibre radius r so that all y_m values lie strictly in that ball. Since R_m(0)=0 and physicalValue is linear, the resulting estimate is

   ||R_m(y_m)|| <= 2 K v_m ||y_m||.

   There is no assumption that ||y_m|| is small. Put A=M, kappa=2K and choose one positive nu<=r/2 with 4 M K nu<=1; e.g. nu=min(r/2,1/(4 max(M,1) K)) when K>0 (the supplied K is positive). Eventually v_m<=nu. The original finite-node centre-residual estimate and epsilon_m->0 also give 2 M ||F_m(0)||<=rho_C eventually. Apply eq_of_zero_mem_range_of_remainder_value in the ORIGINAL measured norm, with x=C_m and r=rho_C. Its huniq is exactly the original C's closed-ball/kernel uniqueness, and its hdefect follows from the original residual decay. It yields y_m=C_m. This is precisely the already reviewed retired disc-value-uniqueness deduction from proof-reduction-abd9, instantiated with the accepted coordinate state; it adds no replacement action.

7. Consequently the original native quotient point is the same C's raw gluing point at epsilon_m. Translations affect only the already prescribed autonomous quotient. Since epsilon_m->0, for EVERY b>0 it is eventually represented by those same raw corrections at an original physical epsilon below b. A fixed sufficiently small collar-image inclusion would be weaker; this proves all original physical tails.

8. Use the SAME already selected cofinal gamma/theta collar family from the still-required proper-ray supplier; do not choose a new collar after seeing this sequence or bound. Write its original raw curve as c(t)=g(epsilon_0/(t+1)). The existing exact contract gives gamma((n,infinity))=c((t_n,infinity)), gamma(r)=c(theta(r)), t_n>=n, and the slab readback. Given an original physical scale bound b>0, choose n so large that epsilon_0/(t_n+1)<b. Step7 at the bound epsilon_0/(t_n+1) puts the original sequence eventually in this strict old tail; strict-tail equality puts it in gamma((n,infinity)). Its actual chosen collar parameter is identified by injectivity of gamma. For r>n, the reader-slab/integer clauses give theta(r)>=t_n, hence the original scale attached to the chosen collar lift is below b (increase n for a strict margin if desired). Thus even if old raw scales have repeated values, the chosen collar's OWN C(theta(r)) lift obeys the required original physical bound. No injectivity of old epsilon, continuity of theta, equality between independently found old scales, or replacement of original epsilon by the new reciprocal collar coordinate is used.

This completes the precise original coverage conclusion, conditional only on its unchanged paid producers. Every action independent of this direct assembly, including disc physical jets, actual slice inverse, disc-slice normalization and proper ray, retains its Open status.

### Consumer rewrite and accounting

The sole direct consumer of collar-coverage--disc-coverage is target. At target recursively replace this edge by these exact nine prerequisites, deduplicating only repeated IDs:

1. collar-coverage--disc-physical-jets
2. ordinary-low-dimensional-compactification--boundary-interior-identity
3. ordinary-low-dimensional-compactification--boundary-interior-charts
4. ordinary-low-dimensional-compactification--limit-uniqueness
5. generic-topology--proper-ray
6. generic-topology--escape-from-unique-limits
7. collar-coverage--disc-slice-normalization
8. collar-coverage--disc-slice-preglue-closeness
9. collar-coverage--disc-slice-coordinates

Keep the entire inherited raw-convergence premise from coverage.evidence at target: original P/W/delta/C/common range/fixed nodes; full closed-half-plane and root spatial jets of the same corrected maps; and SEPARATE original full signed boundary-labelled hclass/classAddition on the common range, stationary root plus same original face disc/side/node/mark. Class equality does not follow from jets or finite energy. Keep coverage.assumptions verbatim or in an exact archived-to-consumer transfer. No field of the complete Jain target statement, hypothesis, selected witness or weight changes.

Candidate expected graph counts if adopted alone: 659 nodes, 608 Formalized, 51 Open. This is one fewer Open after zero new mathematical adapters; it does not count passive acceptance of source-only proper-ray work. A small Lean assembly wrapper remains implementation work, as in the repository's previously accepted application retirements; no fresh wrapper receipt is claimed.

## Other perspectives and failed routes

### P1: sequential compactness/contradiction without a proper ray

No additional cut. Compact native subsequences contradict the original designated-limit uniqueness and give escape; that exact generic escape action is already Formalized. Escape alone supplies neither an injective collar coordinate nor every-tail image equality. For disc coverage, an original FullConverges sequence can be reconstructed by the above normalization/coordinate route without a ray, but the chosen collar and its endpoint criterion still use the full proper-ray supplier. Removing that supplier would leave at least one unpaid collar/end-coordinate adapter, so its saving is not counted.

### P2: 1-manifold/arc classification instead of the full ray contract

No new cut. The baseline ALREADY contains source-complete own proper-ray implementation, JainFirst/Topology/ProperRay.lean:238 exists_exactProperRay:

  (hloc : LocallyReal Y) (c : HalfRay -> Y)
  (hc : Continuous c) (he : EscapesCompacts c) -> Nonempty (ExactProperRay c),

under TopologicalSpace Y and T2Space Y. ExactProperRay contains continuous/injective/proper gamma, its positive open embedding, times_step, strict_tails, reader_value, reader_integer/slab, prefix boundedness, reader_tends_to_infinity and reader_sequence_iff. The source commit is e77e6c1140ae6b4f03dbceb2a999f2207f4b9e21, message: 'Prove the proper native ray with exact cofinal tails. Refs #270. Scope the named Lean validation without changing the blueprint.' Manifest ci/lean/contributions/proper-ray-270.json lists six implementation roots and ProperRayAudit. I found no dedicated validation acceptance packet, so I claim neither accepted formalization nor a new mathematical pruning credit. The current Open node is not evidence that the source theorem is absent.

A classification donor has no stronger payoff than this existing exact implementation and would still need same-image/exact-tail/reader adapters; mere homeomorphism of an ambient connected component with R does not preserve the original c tails. External reuse agent independently confirmed source leads but none is imported/audited here.

### P3: generic collar/IFT constructors already provide transport or physical jets

Coverage is the successful application TD1. The inverse, normalization and physical-jet actions do not disappear. SliceCoverage.sliceRightInverse_spec and eq_of_ker_of_finrank_two require the actual geometric kernel frame/normalizations. They are not geometric constructions on W. The source-complete ray theorem constructs no normalized zero or map jets.

For physical jets, HigherConvergenceLocal:36 upgrades pointwise convergence using explicit local eventual bounds on EVERY derivative. HigherJetHalfPlaneCoordinates:48 propagates higher jets from compact image and an explicit INITIAL GRADIENT bound. It does not derive that initial bound from C0 convergence. TrineSemilinearTailJets:237 is stronger from C0 values but assumes a fixed global principal symbol, a fixed F with F(0)=0, homogeneous reflecting boundary and smooth solutions on the same half-plane window. These are tail equations, not the original moving, rescaled physical marked-disc equation. Identifying that equation, its boundary and all coefficient limits with the fixed-principal hypotheses would be a substantive native adapter. No physical-jet cut is earned by substituting the corrected maps into these theorem names.

### P4: uniformity only over the finite selected carrier

No additional cut. Existing W.exists_joint_original_uniform_frames already supplies the common radius/bounds on the complete original finite carrier, at all admitted nodes/scales, and the coordinate theorem supplies a single physical tolerance. The inverse action remains uniform before epsilon->0 for a FIXED finite node assignment. Finiteness of faces allows minima/maxima of face constants; it does not make the punctured scale interval compact or bound an inverse whose norm blows up as epsilon->0. No bound before all unbounded nodes, source-norm equivalence, or weighted-translation isometry is inferred.

### P5: contraction/literal equality needs only final-consumed convergence

One profitable part is precisely TD1: literal coordinate reconstruction plus absorption gives equality with the same correction without small weighted norm, new representative or subsequence. It cannot remove physical jets solely because C0 coordinate values tend to zero. The accepted raw FullConverges theorem still consumes all-order root and closed-half-plane jets plus the independent full signed class equality. Replacing it by a weaker topology would change the original compactification/convergence contract and require new uniqueness/assembly adapters.

### P6: choose a different normalization so disc convergence is automatically sliced

No cut. A translation/positive-dilation action on the marked-disc parametrization is two-dimensional. A finite-dimensional IFT might normalize a separately designed pair of transverse evaluation functionals, but the original inverse and correction C already use one retained physical normalization. The current inverse statement alone does not provide an already proved two-parameter physical group-action IFT on that normalization. Replacing it by an easier functional and identifying kernels/selected corrections would require new geometric adapters, not a free deduction. Keep disc-slice-normalization Open.

## Review limits

TD1 is a complete source-backed mathematical application proposal pending independent referee. Its delicate checks are (a) exact physical normalization pullback to K on the same coordinates, (b) source-core/zero readback through the smooth inverse field rather than running zero-regularity backwards, (c) preservation of the entire signed class premise, and (d) control of the physical scale of the chosen gamma/theta collar lift even when the old raw scale is not injective. All four are addressed above. No other fresh net cut is established by this audit.
