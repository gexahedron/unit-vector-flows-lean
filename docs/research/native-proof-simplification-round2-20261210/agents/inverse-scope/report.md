# Inverse scope and controlled nonuniform correction

## Provenance and verdict

Author: `/root/frontier_review`, inverse-scope source audit. Reviewed commit: `1d8a17ec916043f8c7684540c8d99a6339b47725`, branch `codex/native-proof-simplification-round2-20261210`. Baseline: 615 Formalized, 146 Open, 10 Conditional. This is a read-only mathematical/source review, followed only by writing this report. No builds, cache copies, jobs, subagents, model consultations, canonical edits, commits or pushes were performed. Prior context: `docs/research/native-proof-simplification-20261210/agents/frontier-review/supplement.md`.

**Verdict:** `uniform-right-inverse` is redundant as a separate intermediate for the chosen fixed-node proof. Its all-node uniformity is a stronger unused requirement, not a consequence of the fixed-node normalized inverse. It can be pruned while retaining all genuine normalization, inverse and transport work in `face-pregluing--disc-slice-inverse`. This is not a proof of the old uniform inverse claim, and it does not repair the fixed-node obstruction for the literal unsubtracted measured W row.

A controlled nonuniform inverse can suffice for forward Newton existence. It is **not currently sufficient for the full correction-and-coverage route**: the actual upper bound remains unproved, and the existing coverage/uniqueness contracts require uniform value tolerances absent from that argument. No additional Open action is discharged by the nonuniform proposal.

## 1. Quantifiers and the unused intermediate

The only direct consumers of `uniform-right-inverse` are:

1. `face-pregluing--disc-slice-inverse`, whose assumptions currently prescribe using its seed inverses;
2. `face-pregluing--disc-corrections`, whose coherent corrections already use the normalized inverses through `face-pregluing--disc-coherent-corrections`.

The full inverse record's evidence explicitly retains uniformity over the scale and the unbounded node. In contrast:

- `face-pregluing--disc-scale-continuous-frames` fixes the node before varying the positive scale;
- `face-pregluing--disc-centre-residual` fixes a finite node assignment before the correction scale;
- `face-pregluing--disc-coherent-corrections` explicitly quantifies over each fixed assignment before choosing common constants over its finite face carrier.

Thus the required correction quantifiers have the form

    for every fixed node assignment n,
      there exist M(n), rho(n), epsilon_C(n) > 0,
        for every face and every 0 < epsilon <= epsilon_C(n), ...

They do not require one M before all node assignments. The existing nodal constructor has exactly the former order: `DiscRightInverse/Canonical.lean:423` chooses one disc chart per face before the nodes, then for every node assignment supplies a bound common over the finite carrier. `DiscRightInverse/Selection.lean:61` retains that order simultaneously for proper stages, the base and local S on the original selected packet.

Let D be the same actual derivative, K a closed subspace of its actual source W with the inherited norm, and B an inverse of D restricted to K. Then the inclusion i gives

    D (i (B y)) = y,    ||i o B|| <= ||B||.

This proves a full right inverse with the same bound at the same fixed assignment. It does not exchange the quantifiers above to obtain a node-uniform bound.

**Recommended dependency correction:** remove the full inverse as a seed premise, and pass its actual prerequisites—face pregluing, mixed regularity and the three nodal inverse actions—directly into the normalized inverse construction where needed. Keep the existing scale-continuous identifications. The normalized inverse construction must itself prove the physical normalizations, the actual kernel/transversality statements, the restricted inverse, its bounds and its continuity. The abstract `sliceRightInverse_spec` (`Gluing/SliceCoverage.lean:56`) assumes a right inverse and complete kernel normalization data; it does not supply these geometric facts.

## 2. Coverage, normalization and the original weighted norms

The chosen disc faces may use one initial fixed node assignment. The required normalization action must take every supplied disc-convergent sequence into that same retained physical normalization and K_epsilon. This remains the existing Open task `collar-coverage--disc-slice-normalization`; it is not supplied merely by saying that strips are taken modulo translation.

In particular, longitudinal translation is not silently treated as an isometry of the original exponential-weight norm. The proof must use the actual normalized maps and the original weight. The accepted coordinate theorem supplies completed-source membership and a supremum-value bound for the same W; it does not supply source-norm smallness or the missing normalization. See `blueprint/evidence/disc-slice-coordinates56/proof-report.md:44–50,94–95,124–130`.

Current downstream contracts retain these distinct obligations:

- `disc-slice-normalization`: choose translations and scales retaining the same stationary component and marked representative;
- `disc-slice-coordinates`: represent the normalized physical strip in the same completed source, with value control;
- `disc-slice-closeness`: its coordinate values tend to zero, without a rate or a small-source-norm hypothesis;
- `disc-value-uniqueness`: one positive value tolerance, common before the small scale and finite carrier, identifies every sliced zero in the coordinate region with the retained correction, even outside the Newton norm ball;
- `disc-coverage`: combine those facts to cover all sufficiently close native strips.

No consumer independently needs the discarded all-node uniformity. However, the normalization must really land in the chosen assignment; the pruning cannot allow an epsilon-dependent unbounded node to enter constants declared fixed earlier.

## 3. What controlled nonuniform inverses actually imply

The accepted source-ball remainder theorem is uniform on the original measured rows: `RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean:59` gives one positive source radius and a constant K such that

    ||N_epsilon(x) - N_epsilon(y)||
      <= K (||x|| + ||y||) ||x-y||.

The actual centre profile is explicit (`RetainedJointOriginalDiscWMeasuredCentreProfile.lean:70–85`):

    ||F_epsilon(0)|| <= C exp(delta (|node| + 1/4)) sqrt(epsilon).

For a fixed finite node assignment this is b(epsilon) <= C_n sqrt(epsilon), with one C_n across the carrier.

The Newton conditions are already visible in `StageGluing/Nonlinear/ConsumerFit.lean:39–46`:

    4 M_epsilon K r_epsilon <= 1,
    M_epsilon b(epsilon) <= r_epsilon / 2.

Consequently a sufficient condition for shrinking Newton balls is

    M_epsilon^2 b(epsilon) -> 0.

For example, choose r_epsilon below both the original source radius and 1/(8 K M_epsilon). Then the two conditions hold eventually when M_epsilon^2 b(epsilon) tends to zero, and

    ||x_epsilon|| <= 2 M_epsilon b(epsilon) -> 0.

With the accepted sqrt(epsilon) residual, a hypothetical bound

    M_epsilon = O(epsilon^(-alpha) |log epsilon|^q)

works for alpha < 1/4. Polynomial losses in |log epsilon| therefore work for forward existence. The weaker inequality alpha < 1/2 only makes the correction norm vanish; it does not ensure Newton contraction. At the endpoint alpha = 1/4 the actual logarithmic factor and constants must be checked, rather than counted as automatically small.

Finite carriers permit taking maxima of bounds and minima of eventual thresholds. This introduces no node-uniform assertion. Local continuity at each positive base scale can be pursued through the existing local source/target identifications and local inverse stability; it does not require bounded inverses as epsilon tends to zero. The actual restricted inverse and these local identifications must still be constructed.

### Why this does not establish the present coherent/coverage contracts

The current coherent-correction action promises common positive M and a fixed norm ball with uniqueness. Nonuniform Newton gives uniqueness only on its shrinking ball. The current value-uniqueness action separately promises a fixed value tolerance. Its absorption mechanism requires a condition of the form

    2 M_epsilon kappa nu <= 1.

This dependence is explicit in `Polygon/Close/SliceValueClose.lean:51,72,91`. Meanwhile `disc-slice-closeness` gives only nu_m -> 0, with no comparison to M(epsilon_m). Even for logarithmic inverse growth, nu_m -> 0 does not imply M(epsilon_m) nu_m -> 0.

This is a genuine missing inference, not just a missing notation. For 0 < alpha < 1/4, the scalar family

    f_epsilon(x) = epsilon^alpha x - x^2 - sqrt(epsilon)

has inverse centre derivative norm M_epsilon = epsilon^(-alpha), uniform quadratic remainder, and M_epsilon^2 sqrt(epsilon) -> 0. Nevertheless it has two real roots for sufficiently small epsilon: one of order epsilon^(1/2-alpha), the other of order epsilon^alpha. Both tend to zero. Thus these hypotheses alone imply neither uniqueness in a common norm ball nor uniqueness below a common value tolerance. This is an abstract counterexample to the proposed implication, not a claim about solutions of the geometric PDE.

A sufficient full replacement route therefore still needs one of the following actual estimates: quantitative normalized closeness fast enough to enter the shrinking uniqueness region, or a separate uniform value/quotient coercivity estimate that selects the same branch. Neither is provided by the present convergence/coordinate contracts. Changing the inverse norm without paying this coverage cost is not a complete simplification.

## 4. The fixed-node obstruction is on the actual measured row

The tracked theorem `DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean:48`, `ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face`, uses the SAME W, an actual ordinary face c, StageWeight, W.PhysicalDomains and a nonempty dart set. At node 0 and epsilon = exp(-3R), it rules out every proposed scale-uniform bound B for right inverses of the actual measured derivative as R tends to infinity. Its conclusion does not assert non-surjectivity, and its input includes an existing face rather than constructing one.

The physical-domain hypothesis is not a replacement unrelated to the selected family: `RetainedJointOriginalDiscWExistenceWithDomains.lean:41` constructs W and W.PhysicalDomains from the original packet and StageWeight. The measured derivative is the literal conjugate of the same original native derivative (`RetainedNativeDiscMeasuredOperator.lean:65–74`), with the original physical residual readback at lines 76–94.

The norm is specific. `CompletedTrineFaceConformalTarget.lean:74` uses the conformal density a^(-2), while `CompletedTrineFaceConformalMeasuredJets.lean:43` reads the three slots as the unsubtracted value and the a-scaled derivative slots. `RetainedNativeDiscMeasuredData.lean:108–111` defines the equation and derivative through the actual fixed-scale source/target transports. Their bounded equivalence at each positive scale is not a scale-uniform norm comparison.

A uniform normalized inverse K_epsilon -> Y_epsilon with K carrying the inherited measured source norm would, by inclusion, contradict this theorem on an existing ordinary face. Fixing node 0 does not evade it. Therefore:

- **FALSE on this row:** a scale-uniform full right-inverse bound, or an inherited-norm normalized inverse implying it;
- **not ruled out by this theorem:** pointwise inverses with a diverging bound;
- **GAP:** an actual useful upper bound M_epsilon, or even the required surjectivity/physical normalization on every scale;
- **not established:** a logarithmic rate, either upper or lower. The theorem proves divergence against every fixed B, not a quantitative rate.

This does not disprove geometric disc gluing in another consistently constructed geometric completion. Such a choice would require actual physical readout, operator and nonlinear/coverage estimates in that same completion; it cannot be an arbitrary norm rescaling or an implicit switch away from the retained W. Projecting away a troublesome target mode would also leave the omitted physical equation to solve.

## 5. Representative, source and frame costs remain explicit

The nodal inverses are genuine accepted component results. They retain the same selected packet, weight, base charts and relative evidence. They are not yet inverses of the published preglue operator.

`DiscRightInverse/DiscChart.lean:63–83` packages a chart with a chosen marked disc representative. `DiscRightInverse/Disc.lean:77,87,100` constructs some such representative. `Canonical.lean:249` and `Coherence.lean:100` relate it to the published fibre representative by a disc automorphism carrying the mark to the mark. These statements do not construct the required bounded completed-source/operator transport. Choosing a chart at the published representative at the outset would require a theorem for that prescribed representative; the cited existence results do not assert it.

There is useful newer partial source progress, which should be retained and credited:

- `ProperReferenceZeroInverseFrame.lean:41,60` bounds the actual supplied reference tube's inverse frame, including every physical node.
- `DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauPullback.lean:121` proves a fixed-automorphism derivative pullback estimate on an auxiliary plateau support. Its constant is chosen after that scale/support, and its stated scope excludes the insertion transition.
- `DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLinearWithSource.lean:63` retains a smooth-generator linear map with source readbacks; it explicitly does not supply the full bounded extension.
- `DiscSpliceCutoffLongNeckPhysicalReaderCoreBinding.lean:120` supplies actual core jets but keeps agreement with the intended UD lift as an explicit equality premise; it does not prove that agreement or density.

Even granting their existing acceptance, these statements do not supply a complete bounded lift/extension on the old disc completion, the same full cut/patch operators through the transition, or the norm-small commutator on the actual retained source and target. The splice theorem itself keeps all those as hypotheses: `Native/GluingNodalMatchingNorm.lean:130–147` requires cut and patch bounds, an exact partition and convergence to zero of the actual operator commutator. No such input is discharged by merely applying its abstract conclusion.

For a fixed finite face carrier, each automorphism can be fixed once, so this need not become uniformity over all disc automorphisms. Nevertheless the actual pullback, trace/marked-slice readbacks, operator equivariance, completed extension and frame comparison must be proved on those fixed representatives. Preserving the old finite choices avoids new selections; it does not eliminate these estimates. PR #214 concerns continuation phase/plateau modules and supplies no disc splice inverse theorem.

The paper's use of minimal-disc boundary gluing is at `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:782–805`; its fixed exponential weight is at lines 2804–2812. Those passages do not prescribe the problematic conformal completion or state an all-node uniform operator estimate. The source norm obstruction therefore does not, by itself, establish a defect in that geometric manuscript assertion.

## 6. Honest ledger and recommendation

**Safe structural proposal:** prune only `uniform-right-inverse` as an unused stronger intermediate, preserve its original record/history, remove the seed-inverse premise, and retain every actual inverse/normalization/splice/transport obligation in the existing normalized inverse lane. Replace its two consumer arrows with the appropriate existing prerequisites; do not mark the discarded all-node contract proved.

If adopted alone, the node ledger changes from 615/146/10 to **615/145/10**, with one fewer Open record and no new Open node. This is **zero completed geometric inverse constructions**. In particular the current fixed-node measured-row obstruction is not resolved, and the surviving normalized inverse cannot be falsely credited in that norm.

**Controlled nonuniform route:** no additional justified deletion or promotion under the current contracts. It offers a forward-existence route after a useful actual M_epsilon estimate is proved, but adopting it changes the common-M/common-ball correction statement and leaves an essential uniform uniqueness/coverage estimate unpaid. Do not count those contract changes as a completed route or hide them in a producer.

The next substantive geometric decision is the same one before pruning: obtain actual coercivity and normalization on a physically valid retained completion, with enough value control for coverage. A successful nonuniform estimate alone is not that full decision.

## Source fingerprint bindings

These fingerprints bind the cited current source, not a new compiler or acceptance claim.

- `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean`: `1086f9c806c8c5d4f87ec750da424a3705d5fa26868fe4fb4531a346d9438888`
- `JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWExistenceWithDomains.lean`: `866ce5461de12d1315e17481c74ab7645b561676e4cec4e299af28e3b6c3101b`
- `JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean`: `221cfaed0f2ba4429cadbaefdd3761f41b8071d588f43fbc50564a898c78e0f9`
- `JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredCentreProfile.lean`: `951316f2ccade7e70fde9624aaeaa256cc9e367390f3c506a66c19a157fb404e`
- `JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean`: `95d16a2120fb93e93ec103e9d81cf4adedf070d326854155cabde17235dcc893`
- `JainFirst/Unconditional/DiscRightInverse/Canonical.lean`: `7f4077ab348fc03e31a3e0e1e59878362a74ae4719ffdafd7587ebca78fe7dfb`
- `JainFirst/Unconditional/DiscRightInverse/Selection.lean`: `964ee26c5ccd1a7365313eda14214cecfdf7dbe9be7555662a53b3f067a48c57`
- `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckPhysicalReaderCoreBinding.lean`: `3aa7e61a15ef3f44ec2f3daf04d76574c611206ea2c6abdb7999018b7b51e901`
- `JainFirst/Native/GluingNodalMatchingNorm.lean`: `5099e1d01cdc87d0676b11cc21810e0f1adc6aa6b17b0a641491c763ad09b45c`
- `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`: `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`
