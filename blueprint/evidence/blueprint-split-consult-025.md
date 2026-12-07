# Consult 025: review of the decomposition of the bundled Open actions

Tracked copies of the coordinator's decisions and of the five replies of GPT Astra 6 (the `research/` folder is not tracked). Sources are named above each part.


---

## Consult 025 — coordinator's decisions

Source: `research/agents/weight_actions/blueprintsplit/consult-025-actions.md`

## Consult 025 — coordinator's decisions (7 Dec 2026)

Question: review of the decomposition of the bundled Open actions (request `consult-025-request.md`, one request per cluster `consult-025A…E-request.md`). Five replies of GPT Astra 6 (maximum reasoning effort, read-only): `consult-025A-reply.md` … `consult-025E-reply.md`. Every reply ended in a machine-readable block; the blocks were applied by `research/agents/blueprint_split/apply_review.py`, the points where two or three replies changed the same record by `build_overrides.py` (texts are taken from the replies, not retyped).

### Result

175 new Open actions under 22 parents. The drafts had 181 records under 23 parents; the reviews dropped or merged 21 of them and added 21; one parent with its 6 records was then left out because another session claimed it during the review (see Not applied).

| cluster | drafted | published | parents (children) |
|---|---|---|---|
| A — minimal-disc faces | 25 | 29 | `nonlinear-estimates` (5), `face-pregluing--disc-corrections` (8), `collar-coverage--disc-collar` (9), `collar-coverage--disc-coverage` (7) |
| B — broken-strip collars and boundary ends | 24 | 12 | `collar-coverage--collar-coherence` (0), `collar-coverage--parameter-full-convergence` (4), `collar-coverage--sobolev-frame-realizations` (3), `strip-gluing` (2), `face-list` (3) |
| C — ordinary compactification | 16 | 14 | `ordinary-low-dimensional-compactification` (12), `ordinary-low-dimensional-compactification--boundary-topology` (2) |
| D — continuation maps | 46 | 47 | `continuation-analysis--endpoint-compactness` (1), `continuation-maps--zero-dimensional-compactness` (11), `continuation-maps--one-dimensional-compactification` (4), `continuation-maps--boundary-gluing` (26), `capped-weights--continuation-broken-class` (3), `transverse-test-image--independent-weighted-map` (2) |
| E — continuation homotopies and comparison | 70 | 73 | `continuation-analysis--parameter-regularity` (3), `continuation-homotopies--parameter-compactification` (15), `continuation-homotopies--parameter-gluing` (23), `continuation-homotopies--weighted-boundary` (30), `cylindrical-comparison--identify-triangular-complex` (2) |

Records are filed under the action they feed: the interior end-breaking records of the homotopy family are under `continuation-homotopies--weighted-boundary` (reply E, G1), not under the identity/composition gluing parent.

### Applied as the replies state

- **A.** No record commits to the conformal or to an unscaled completion: one retained family W of completed face sections is fixed and every estimate is stated on W. Source identifications are merged into the local scale trivialization and the prescribed phase covectors into the normalized inverse. Added: the completed-norm estimate, the physical jets of the recoveries, and four separate obligations that the draft hid in disc slice closeness (normalization, whole-strip closeness, converse boundary traces, weighted coordinates).
- **B.** The four collar separation/escape records are dropped (they follow from limit uniqueness and the common topology assembly of C, or from tail coverage and injectivity of the same collar). `collar-coverage--collar-coherence` is one topological statement and only gains the proved local-S quotient coverage as an input. The two end-acceptance records are narrowed to the same-collar transport into the native class fibre.
- **C.** Three drafted records are dropped because published theorems already contain them, and with them B's base bubble-shape record (checked on main: `base_indexTwo_sequence_selected_profiles_critical`, `base_criticalBoundaryProfile_of_selected`, `allStage_lowDim_selected_conservation_of_requiredIndex`, `physicalFirstDisc_full_conservation`, `trineNativeBoundaryDisc_area_eq_two_pi_iff`, `physicalFirstBubble_compact_body` exist). One stationary-disc building assignment serves B and C. Added: the attachment of the compactness caps to the one initial selection. The first parent keeps its compact-space contract: collars, coverage, the convergence identity, finite faces, unique limits and the interior identity are its inputs; the second parent adds the one-manifold structure on the same space.
- **D.** Only the selected endpoints of the chosen proof are counted. Added: actual bubble extraction, limit uniqueness, and five separate obligations hidden in slice closeness. Compact escape and the downstream fibre-topology record are dropped; the two frame-continuity steps are merged into equation continuity. The compactification is assembled from the collars (`FaceCollars.exists_compactification`), as in the ordinary programme: `continuation-maps--one-dimensional-compactification` now needs `continuation-maps--boundary-gluing`, not the reverse.
- **E.** The interior end-breaking programme (needed for dh + hd) stays but feeds `weighted-boundary`; the identity/composition parent is not widened. Added: limit energy, the convergence topology, and the passage from nearby strips to completed zeros for both face types. Composition local fullness and end-breaking compact escape are absorbed into their collar records; half-closed collar domains are corrected to open rays.

### Reconciliation where replies overlap

- `nonlinear-estimates--disc-face-sections` — 025A prohibition: no check description may identify scaleFactor as the selected source metric.
- `nonlinear-estimates--disc-value-control` — 025A prohibition: neutral check descriptions.
- `face-pregluing--disc-centre-residual` — 025A prohibition: neutral check descriptions.
- `collar-coverage--disc-physical-jets` — Replies A, B and C each add this shared record. Kept once, under collar-coverage--disc-collar, with reply A's statement in the physical insertion coordinate (replies A and C agree on that form); inputs: union of A's and C's.
- `collar-coverage--disc-recovery-physical-jets` — Reply C's name for the same shared record.
- `collar-coverage--disc-collar-full-convergence` — Replies A, B and C revise this record of cluster B. Reply B's text (owning cluster); inputs: B's and the punctured-level clauses named by C; the gauge passage that reply B put into its version of the jet record is stated here, because the kept jet record is in physical coordinates.
- `collar-coverage--disc-collar-sobolev-realization` — Replies A and B revise this record of cluster B: reply B's version (owning cluster; same content).
- `collar-coverage--disc-injectivity` — Reply B's input list names a record that reply A merged away; reply A's list (owning cluster) already contains the shared jet record.
- `ordinary-low-dimensional-compactification--disc-face-buildings` — Replies B and C both repair the marked representative; reply C's version (owning cluster).
- `face-list--disc-limits` — Reply B's record (owning cluster); the three inputs that reply C shows to be published theorems are replaced by the proved actions that contain them.
- `face-list--face-building-injectivity` — Reply B's input list (owning cluster; contains reply C's).
- `strip-gluing--disc-end-acceptance` — Reply B narrowed this record; its input list belongs to the narrowed statement (reply C's list was written for the draft).
- `capped-weights--continuation-moving-track-labels` — Replies C, D and E revise this record of cluster D with the same intent (cover H_tau; the larger label is a coefficient label only). Reply D's concrete statement (owning cluster); inputs of C and E (they add the relative homotopy data).
- `capped-weights--continuation-parameter-class-addition` — Replies C, D and E agree (identity, composition and interior end-breaking collars; actual recoveries as inputs). Reply D's text; union of the three input lists.
- `cylindrical-comparison--autonomous-continuation-weights` — Reply E's input list (owning cluster): the weight identity does not wait for a count.
- `cylindrical-comparison--comparison-chain-maps` — Reply D owns the fixed-K boundary cancellation and drops the separate fibre-topology record; this record reads that one cancellation as the two matrix equations (reply D's inputs, with the triangular order kept from the draft and reply E).
- `continuation-maps--central-removable-singularities` — Reply E generalizes this record to every fixed limit equation (central, endpoint and H_tau levels) and replies D and E's duplicates are dropped; reply D's same-map sentence is appended (its compact confinement hypothesis is already in reply E's statement).
- `continuation-maps--central-level-chord-ends` — Reply E generalizes this record to every fixed limit equation (central, endpoint and H_tau levels) and replies D and E's duplicates are dropped; reply D's same-map sentence is appended (its compact confinement hypothesis is already in reply E's statement).
- `continuation-homotopies--parameter-limit-classes` — Replies C, D and E give the same input list.
- `continuation-homotopies--parameter-weight-constancy` — Replies C, D and E give the same input list.
- The interior end-breaking records of the homotopy family — Reply E (G1): filed under `continuation-homotopies--weighted-boundary`.
- Fixed-limit removable singularities and chord-end completion: one shared pair of records (`continuation-maps--central-removable-singularities`, `continuation-maps--central-level-chord-ends`) for central, endpoint and H_tau levels (reply E); the endpoint and homotopy duplicates are dropped.

### Existing arrows changed (all on parents of this decomposition)

- `collar-coverage--collar-coherence` gains the existing action(s) `varying-vertex-data--native-quotient-coverage`.
- `strip-gluing` no longer lists `strip-compactness` as a direct input.
- `strip-gluing` gains the existing action(s) `ordinary-low-dimensional-compactification--boundary-topology`.
- `face-list` gains the existing action(s) `energy-equality`, `class-stabilization`.
- `ordinary-low-dimensional-compactification` gains the existing action(s) `equation-convergence--physical-data`, `ordinary-stage-data--round-boundary-data`, `varying-vertex-data--round-time-boundary`, `capped-weights--proper-stage-disc-profile`, `capped-weights--proper-stage-body`, `capped-weights--proper-stage-node`, `capped-weights--proper-stage-controls`, `ordinary-index-two-bubble-control--critical-shape`, `ordinary-index-two-bubble-control--critical-source-energy`, `ordinary-index-two-bubble-control--critical-disc-witness`, `no-neck--critical-marked-node`, `class-stabilization--critical-source-class`, `collar-coverage--broken-collar`, `collar-coverage--disc-collar`, `collar-coverage--disc-coverage`, `collar-coverage--parameter-full-convergence`, `ordinary-index-two-bubble-control--critical-disc-witness--disc-area`, `ordinary-index-two-bubble-control--critical-disc-witness--full-footprint-mass`, `no-neck--critical-exterior-mass`.
- `ordinary-low-dimensional-compactification--boundary-topology` gains the existing action(s) `collar-coverage`, `collar-coverage--broken-collar`, `collar-coverage--disc-collar`, `collar-coverage--disc-coverage`, `collar-coverage--parameter-full-convergence`.
- `continuation-analysis--endpoint-compactness` no longer lists `ordinary-low-dimensional-compactification` as a direct input.
- `continuation-analysis--endpoint-compactness` gains the existing action(s) `strip-compactness`, `end-blocks`.
- `continuation-maps--one-dimensional-compactification` gains the existing action(s) `continuation-maps--boundary-gluing`.
- `continuation-maps--boundary-gluing` no longer lists `continuation-maps--one-dimensional-compactification` as a direct input.
- `transverse-test-image--independent-weighted-map` no longer lists `capped-weights--continuation-broken-class` as a direct input.
- `transverse-test-image--independent-weighted-map` gains the existing action(s) `canonical-stage-count`, `end-blocks`.
- `continuation-homotopies--weighted-boundary` gains the existing action(s) `continuation-maps`.
- `cylindrical-comparison--identify-triangular-complex` no longer lists `transverse-test-image--independent-weighted-map` as a direct input.
- `cylindrical-comparison--identify-triangular-complex` gains the existing action(s) `continuation-maps`.

Reasons for the removals: `strip-gluing` — finiteness of all faces is the new `…--finite-faces` record, which has `strip-compactness` as its own input (B); `continuation-analysis--endpoint-compactness` — the continuation arguments use rigid autonomous end fibres (`strip-compactness`, `end-blocks`), not the ordinary index-two compactification (D and E); `continuation-maps--boundary-gluing` — see D above; `transverse-test-image--independent-weighted-map` — it uses the fixed-K class addition through the boundary-count record and need not wait for the H_tau class addition (D); `cylindrical-comparison--identify-triangular-complex` — the compact independent-data comparison belongs to `identify-end-complexes` (D and E).

### Not applied

- `collar-coverage--stage-slice-closeness` was claimed by Quadradot during the review, for a proof of the action as it stands, with the request to leave it out: the parent and its six reviewed records (neck confinement, phase normalization, preglue closeness, boundary traces, coordinates, equation) are not published. Reply B's findings on them remain in its reply below for that session's use.
- `pair-square--disc-boundary-weight` (Codex `cbf0f`) and `collar-coverage--trine-slice-closeness` (Quadradot) are held by other sessions and are not touched; `uniform-right-inverse` and the other held actions are inputs only.
- Reply A's proposed alignment of the held inverse lane with the face sections is recorded in the assumptions of `nonlinear-estimates--disc-face-sections` only; the held action is not edited.
- Composition and end-breaking frame continuity / source identifications of the homotopy family stay separate records (reply E, owning cluster), although replies A and D would merge them as in their own clusters.

### Prohibitions observed

No new action is Formalized. No parent id, title, statement or status changes. No held action is edited. No record selects a new datum, weight, witness, representative or norm. Stale sentences in the parents that called now-Formalized actions Open are corrected.

### Dropped or merged drafted records

`collar-coverage--broken-collar-separation`, `collar-coverage--broken-convergence-escape`, `collar-coverage--disc-collar-separation`, `collar-coverage--disc-convergence-escape`, `continuation-analysis--end-level-chord-ends`, `continuation-analysis--end-level-removable-singularities`, `continuation-homotopies--composition-local-fullness`, `continuation-homotopies--end-breaking-compact-escape`, `continuation-homotopies--parameter-level-chord-ends`, `continuation-homotopies--parameter-removable-singularities`, `continuation-maps--breaking-compact-escape`, `continuation-maps--breaking-neck-continuous-frames`, `continuation-maps--breaking-source-identifications`, `face-list--base-stage-bubble-control`, `face-list--stationary-face-buildings`, `face-pregluing--disc-phase-slices`, `face-pregluing--disc-source-identifications`, `ordinary-low-dimensional-compactification--base-disc-limits`, `ordinary-low-dimensional-compactification--trine-critical-body`, `ordinary-low-dimensional-compactification--trine-critical-disc-maslov`, `transverse-test-image--continuation-fibre-topology`

### Records added by the reviews

`collar-coverage--disc-physical-jets`, `collar-coverage--disc-slice-boundary-traces`, `collar-coverage--disc-slice-coordinates`, `collar-coverage--disc-slice-normalization`, `collar-coverage--disc-slice-preglue-closeness`, `continuation-homotopies--composition-converse-equation`, `continuation-homotopies--composition-coordinates`, `continuation-homotopies--end-breaking-converse-equation`, `continuation-homotopies--end-breaking-coordinates`, `continuation-homotopies--end-breaking-preglue-closeness`, `continuation-homotopies--parameter-convergence-topology`, `continuation-homotopies--parameter-limit-energy`, `continuation-maps--breaking-boundary-traces`, `continuation-maps--breaking-limit-uniqueness`, `continuation-maps--breaking-native-zero-readback`, `continuation-maps--breaking-nearby-coordinates`, `continuation-maps--breaking-phase-normalization`, `continuation-maps--breaking-preglue-closeness`, `continuation-maps--bubble-extraction`, `nonlinear-estimates--disc-completed-norm-estimate`, `ordinary-low-dimensional-compactification--trine-compactness-selection`


---

## Consult 025A — reply of GPT Astra 6

Source: `research/agents/weight_actions/blueprintsplit/consult-025A-reply.md`

Do not publish A unchanged. The main divergence is its commitment to a conformal completion, followed by phase and inverse constructions that have not been established on that completion. The published raw-derivative obstruction does **not** rule out every unscaled argument.

The fixed-strip \(W^{1,4}_\delta\) paragraph does not settle the degenerating face norm. Likewise, [BC13, Remark 7.1.1](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf#page=42) concerns finite coefficients, not a particular gluing norm. Keep the norm explicit in one retained family, but leave its formula undecided.

I recommend **29 A children: 5 + 8 + 9 + 7**. Two merges remove implementation-specific splits; six additions expose missing completed-norm, physical-jet and coverage obligations. Class, energy, nonstationarity and recovered index remain separate conclusions.

The smoothing-index theorem does not establish the kernel dimension at the preglue. The proposed scale-independent, exactly normalized covectors are also unsupported. Neither assertion should survive as an assumed fact.

Current main is `94e1e10c756196b90885a378b4a63f79aa4fbd12`. Unlike the reports’ snapshots, it marks `energy-equality` and `class-stabilization` Formalized. The disc-boundary weight action remains reserved by `cbf0f`; its draft arrow must not be applied here.

Below, parent `needs_add`/`needs_remove` are **deltas to the proposed additions**. The two B entries repair interfaces with A. `accept_all_others` applies only to cluster A. Decisions about the remaining B–E records are recorded under `doubts`, not blanket acceptance. Referenced identifiers and new-record declarations were checked; the proposed dependency changes are acyclic. No files or Lean were written.

```json
{
  "children": [
    {
      "id": "nonlinear-estimates--disc-face-sections",
      "verdict": "revise",
      "fields": {
        "statement": "For each required pair Q, construct one retained family W of completed C1 face sections F_{f,s0,epsilon}: U_{f,s0,epsilon} subset X_{f,s0,epsilon} to Y_{f,s0,epsilon}, for every face f of its complete finite carrier, every attaching node s0 and every sufficiently small positive epsilon. The centre is exactly the published fibre preglue of f at s0 and epsilon. W specifies the source completion, moving boundary traces, target measure, source frame, exponential end weight of rate delta, tube and physical residual realization. The source and target have Sobolev exponents W^{1,4} and L^4. Every regional state's literal tube map has the original branes and both full ends z; F is its original Hamiltonian-corrected residual in the specified target realization, and DF(0) is its actual linearization. This same W is retained by all subsequent face estimates and constructions.",
        "assumptions": "Q is S = F.data aL or P(s), including s = empty, on one common witness of selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices, retaining its original local packet, positive delta, local relative-chain law, StageWeight and base product charts. Faces are OrdinaryFaceCarrier or TrineFaceCarrier, with the original representative fibreDisc a. The construction must specify actual norms; this record prescribes neither the conformal formula nor an unscaled formula. Properties subsequently proved of W must concern this same family. A chart-selected disc representative cannot replace fibreDisc a without an explicit physical and completed-operator transport.",
        "evidence": "Open. The centres are compactifiedMap in JainFirst/Native/NativeDiscFacePreglueCompactification.lean and ordinaryPreglue/trineFibrePreglue in the corresponding Ordinary and TrineFibre modules. CoefficientSection and exists_coefficientSection_of_jetBackground in JainFirst/Pairwise/OrdinaryStagePreglueSection.lean provide existing unscaled interfaces. DiscNonlinear/Scale.lean supplies scalar estimates, not a completed face chart or a uniquely mandated norm. The actual family, completed residual realization and derivative identity remain to be constructed."
      },
      "reason": "The manuscript and published Lean do not select the draft's conformal completion. Fix the physical centre and one family while leaving the analytic norm to the actual construction."
    },
    {
      "id": "nonlinear-estimates--disc-uniform-frames",
      "verdict": "revise",
      "fields": {
        "title": "Control the retained disc-face tubes and frames uniformly",
        "statement": "For the retained family W of nonlinear-estimates--disc-face-sections, there are a positive tube radius and common bounds, chosen before the face, node and sufficiently small scale, controlling the tube and inverse fibre coordinates, their boundary-compatible frames and all background and connection coefficients entering the actual face equation in W's specified source frame. These bounds include comparison of the target frame with the datum metric on the residual support and place the coefficient features in one compact subset of their domain.",
        "assumptions": "Use exactly Q, delta, the complete carrier, fibreDisc representatives and W of nonlinear-estimates--disc-face-sections. All bounds are in W's actual norms and source frame. This is a property of that retained family, not a universal assertion about arbitrary tubes satisfying an incomplete list of first-jet bounds. Node uniformity is not discarded.",
        "evidence": "Open. exists_scaleFactor_mul_fderiv_le and not_uniform_fderiv_discCoordinate in JainFirst/Unconditional/DiscNonlinear/Scale.lean, and exists_scaled_compactified_firstJet_bound in PhysicalJets.lean, provide support for a rescaled construction. They neither construct the required frames nor bound their inverses, tube derivatives or connection coefficients. The missing uniform control must be proved for the actual W."
      },
      "reason": "Bounds on the insertion's first jet do not control arbitrary coordinate tubes; the rescaled frame is not yet fixed."
    },
    {
      "id": "nonlinear-estimates--disc-value-control",
      "verdict": "revise",
      "fields": {
        "statement": "For the retained family W there is C > 0, chosen before the face, node and sufficiently small scale, such that every source state has its specified continuous value representative and its supremum norm is at most C times its norm in X_{f,s0,epsilon}.",
        "assumptions": "Use the same W, source norms, moving traces and original positive end-weight rate delta as nonlinear-estimates--disc-face-sections. Uniformity concerns the complete required face carrier and the stated node and scale range, not all independently chosen admissible sections.",
        "evidence": "Open. exists_uniform_spatialStripTube_value_norm in JainFirst/Floer/V4/PairExistence/SpatialStripUniformValue.lean supplies this estimate for its actual StripW1p sources. Its application or counterpart for W remains to be established. Positivity of scaleFactor at each fixed epsilon does not provide a scale-uniform comparison of source norms."
      },
      "reason": "Retain the necessary value estimate without selecting a new completion or quantifying over unrelated sections."
    },
    {
      "id": "nonlinear-estimates--disc-physical-coefficients",
      "verdict": "revise",
      "fields": {
        "statement": "Express the original Hamiltonian-corrected residual in the retained tube W as a first-order coefficient expression Pi(f,x) applied to the source-frame derivative of x plus Z(f,x), where Pi and Z are smooth on a neighbourhood of one compact background-feature range and one fixed fibre ball. Applying W's specified weighted target realization to this pointwise expression gives exactly F_{f,s0,epsilon}(x) for every regional state. The features include every frame, connection and source-frame term actually appearing in this identity.",
        "assumptions": "Use exactly the retained W and uniform controls of nonlinear-estimates--disc-uniform-frames. The coefficient maps may depend on this retained tube construction. No particular conformal source frame, scale-factor feature list or coefficient formula is imposed in advance.",
        "evidence": "Open. exists_spatialSplice_fibre_lipschitz_of_compact in JainFirst/Floer/V4/PairExistence/SpatialSpliceCompactQuadratic.lean supplies coefficient bounds once the actual representation and compact feature range are proved. framedFibreLipschitz in JainFirst/Unconditional/StageGluing/Nonlinear/Lipschitz/Main.lean is a broken-strip specialization. The corresponding exact identity for W is missing."
      },
      "reason": "The draft specifies an unproved rescaled formula and incorrectly makes its coefficient maps independent of arbitrary tube choices."
    },
    {
      "id": "face-pregluing--disc-centre-residual",
      "verdict": "revise",
      "fields": {
        "statement": "For the retained family W, bound the actual target norm of F_{f,s0,epsilon}(0) by a function b_Q(s0,epsilon), common to the complete face carrier, such that b_Q(s0,epsilon) tends to zero as epsilon tends to zero for each fixed node s0. The value is exactly the retained target realization of the original physical residual of the published fibre preglue.",
        "assumptions": "Use W and its actual target norm from nonlinear-estimates--disc-face-sections, with the same datum, weight and representative. A fixed finite assignment of nodes is chosen before the correction scale. No rate in a different target norm is asserted without the required comparison.",
        "evidence": "Open. ResidualControl and exists_stripLp_frame_residual in JainFirst/Unconditional/DiscResidual/Main.lean provide the datum-metric residual estimate and its bounded-frame unscaled target consequence. conformal_fourthPower_le in JainFirst/Unconditional/DiscNonlinear/Scale.lean is only a target-density comparison. Measurability, frame comparison and identification in W's actual target remain required."
      },
      "reason": "The existing square-root rate cannot be transferred to an unspecified completed target by declaration."
    },
    {
      "id": "face-pregluing--disc-scale-continuous-frames",
      "verdict": "revise",
      "fields": {
        "title": "Trivialize the retained face sections locally in scale",
        "statement": "For the same retained W, at every face, fixed node and positive base scale epsilon1, construct local bounded linear source and target identifications g_{epsilon1,epsilon} and h_{epsilon1,epsilon}, equal to the identity at epsilon1, under which W's tubes and physical value realizations vary continuously with epsilon. The identifications preserve the actual boundary traces and completed source and target structures, and their operator norms and inverse norms are locally bounded. Retain these identifications for every subsequent equation and correction statement.",
        "assumptions": "Use the W already fixed by nonlinear-estimates--disc-face-sections and controlled by nonlinear-estimates--disc-uniform-frames. This constructs local trivializations of that family, not a second choice of sections. No uniform equivalence as epsilon tends to zero is inferred from local equivalence at a positive base scale.",
        "evidence": "Open. The disc preglue has its explicit parameter formula in JainFirst/Native/NativeDiscFacePreglueCutoff.lean and NativeDiscFacePreglueCompactification.lean. These formulas alone do not supply a locally trivial completed family with continuous physical realization. The local source and target identifications and their compatibility with W remain to be constructed."
      },
      "reason": "Frame continuity and source identification are parts of one local trivialization here; the draft's later reselection is unsafe."
    },
    {
      "id": "face-pregluing--disc-source-identifications",
      "verdict": "merge",
      "into": "face-pregluing--disc-scale-continuous-frames",
      "reason": "The identifications define the relevant continuity for this varying completed family. They have no independent mathematical target requiring a second selected construction."
    },
    {
      "id": "face-pregluing--disc-equation-continuity",
      "verdict": "revise",
      "fields": {
        "statement": "For each face, fixed node and positive base scale, the equations h_{epsilon1,epsilon}^{-1} composed with F_epsilon composed with g_{epsilon1,epsilon} of the retained W vary continuously in the C1 topology on one sufficiently small fixed source ball throughout a neighbourhood of that base scale.",
        "assumptions": "Use exactly W and the local identifications of face-pregluing--disc-scale-continuous-frames. The equation is the original residual, including its nonzero centre value. This is local continuity at positive scales; it does not assert convergence of equations on a fixed Banach space at epsilon = 0.",
        "needs": [
          "face-pregluing--disc-scale-continuous-frames",
          "nonlinear-estimates--disc-physical-coefficients"
        ],
        "evidence": "Open. exists_uniformC1_allStagePulledRestoredEquation in JainFirst/Pairwise/NativeOrdinaryTwistedEquationContinuity.lean is the analogous broken-strip result. The corresponding statement for W's actual equations and retained local identifications is missing."
      },
      "reason": "Rewire the merged trivialization and remove the conformal-completion commitment."
    },
    {
      "id": "face-pregluing--disc-phase-slices",
      "verdict": "merge",
      "into": "face-pregluing--disc-slice-inverse",
      "reason": "Retain the normalization needed for the correction inverse, but drop the prescribed scale-independent covectors and exact normalization against preglue derivatives. No consumer requires that particular phase formula."
    },
    {
      "id": "face-pregluing--disc-slice-inverse",
      "verdict": "revise",
      "fields": {
        "title": "Construct uniformly bounded normalized face inverses",
        "statement": "For the retained W, construct one family of physical normalizations of attaching position and scale whose pullback to tube coordinates has a closed linear kernel K_{f,epsilon}, together with inverses of DF_{f,epsilon}(0) restricted to K_{f,epsilon}. These restricted operators are isomorphisms onto W's actual targets, with one inverse bound before the sufficiently small scale and the complete finite face carrier. The normalizations and subspaces vary continuously under the retained local identifications. The same normalizations, K and inverses are used for corrections and coverage.",
        "assumptions": "Use W, its local trivializations and seed inverses supplied by uniform-right-inverse for these exact derivatives and norms. Nodes are fixed before the correction scale; this does not discharge or weaken the held action's separate node-uniform contract. No kernel dimension at the preglue follows from local-index-gluing--disc-face-index. Any kernel or transversality argument needed for this construction must be proved here, rather than assumed. The physical normalization may depend on epsilon.",
        "needs": [
          "face-pregluing--disc-scale-continuous-frames",
          "uniform-right-inverse"
        ],
        "evidence": "Open. sliceRightInverse_spec and eq_of_ker_of_finrank_two in JainFirst/Unconditional/Gluing/SliceCoverage.lean are conditional linear tools, not proofs of the required disc kernel or normalization. eventually_exists_uniform_rightInverse_of_nodal_splice in JainFirst/Native/GluingNodalMatchingNorm.lean also requires actual splice inputs. The normalized inverse construction on W is missing."
      },
      "reason": "A normalized inverse is a genuine prerequisite. The particular two-covector route and unproved preglue-index identification are not fixed by the manuscript."
    },
    {
      "id": "face-pregluing--disc-coherent-corrections",
      "verdict": "revise",
      "fields": {
        "statement": "For each required Q and a fixed assignment of nodes to its complete face carrier, construct one retained coherent correction family C: common positive constants rho, M and epsilon_C, and zeros x_{f,epsilon} of the same F_{f,epsilon}, lying in K_{f,epsilon} and the closed rho-ball, for every 0 < epsilon <= epsilon_C. Each zero is the unique zero in that ball and K, satisfies norm(x_{f,epsilon}) <= 2 M norm(F_{f,epsilon}(0)), and varies continuously under the retained local source identifications.",
        "assumptions": "Use the same W, local identifications, physical normalizations and normalized inverses of the preceding children. The closed rho-ball is contained in the actual coordinate region. Select C once; every later restriction decreases its parameter range without replacing its zeros. Here g_{f,epsilon} denotes only the literal tube map of x_{f,epsilon}; native Strip membership is assembled after smoothness, equation and finite energy are established.",
        "evidence": "Open. StageCoherentCorrectionFamily in JainFirst/Unconditional/StageCoherentCorrections/Interfaces.lean is an analogous retained-family interface. exists_zero_of_remainderEstimateAt in JainFirst/Unconditional/StageGluing/Nonlinear/ConsumerFit.lean and continuousAt_symm_sliceZero in JainFirst/Unconditional/TrineCoherentCorrections/Newton.lean provide support on their stated spaces. Their application to W, or the required same-norm argument, remains to be proved from the centre residual, normalized inverse and nonlinear estimates."
      },
      "reason": "Retain one continuous solution family and avoid assuming its native-strip recovery before proving the recovery children."
    },
    {
      "id": "face-pregluing--disc-coherent-smooth-recovery",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use exactly W and C of face-pregluing--disc-coherent-corrections, with their original datum, positive weight, face representative and literal tube maps g. Do not assume g is already a native Strip. Boundary and full-end values are supplied by the face-section construction; smoothness, the pointwise equation and finite energy are separate conclusions.",
        "evidence": "Open. smoothRecoveryAt in JainFirst/Unconditional/StageGluing/Recovery/General.lean is the analogous broken-strip recovery. Elliptic regularity up to both boundary lines must be established for the literal zeros of W in its actual completed coordinates. A conformal coordinate construction is not assumed."
      },
      "reason": "Remove the circular native-strip premise and the prescribed rescaled completion."
    },
    {
      "id": "face-pregluing--disc-coherent-physical-equation",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the literal tube maps of the same C and W, now smooth by face-pregluing--disc-coherent-smooth-recovery. The residual realization is that of nonlinear-estimates--disc-face-sections for the original datum and Hamiltonian. Native Strip membership is not a premise; no map, weight, frame or representative is reselected."
      },
      "reason": "The equation is a separate necessary conclusion, but its draft assumptions already call the maps native strips."
    },
    {
      "id": "face-pregluing--disc-coherent-finite-energy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same literal tube maps of C, with the smoothness and original physical equation supplied by the two recovery children, the original positive end-weight rate and both full chord paths. Integrability is for the original stripDensity. Native Strip membership, finite energy and a different completion are not additional premises."
      },
      "reason": "Keep the energy obligation separate and remove circular recovery assumptions."
    },
    {
      "id": "collar-coverage--disc-recovery-smoothing",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the native strips assembled by face-pregluing--disc-corrections from exactly W and C, at their fixed nodes and actual scales. Compare their literal compactified maps with ordinaryPreglue or trineFibrePreglue using the same fibreDisc representative. Thresholds may be decreased without reselection. The value estimate is in W's actual norm; no change of representative or uniform comparison with an unscaled norm is implicit."
      },
      "reason": "C0 smoothing is necessary, but it must use the norm-neutral retained family and the published physical centre."
    },
    {
      "id": "collar-coverage--disc-class-addition",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use exactly the native recoveries of C and the genuine-smoothing comparison of collar-coverage--disc-recovery-smoothing. Keep the original signed labelled classes, side, full chord z, fibreDisc representative and node. Apply the published class-neighbourhood theorem after a common finite-carrier threshold; no new family or norm is selected."
      },
      "reason": "Keep this distinct class conclusion and its consumers, while removing the unsupported claim that node uniformity is unnecessary."
    },
    {
      "id": "collar-coverage--disc-total-energy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use exactly the native recoveries of C and their class identity from collar-coverage--disc-class-addition. Energy means the original energy of Q. The complete input and output chord paths coincide, so the Hamiltonian end terms cancel. No convergence of energy densities, alternative norm or new correction family is assumed."
      },
      "reason": "Exact total energy is a separate useful conclusion; its proof does not choose the analytic norm."
    },
    {
      "id": "collar-coverage--disc-nonstationarity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same native recoveries of C after the threshold of collar-coverage--disc-total-energy. Nonstationarity is in the original translation action. Restrict this family without reselection; no assertion about the kernel of the preglue derivative is used."
      },
      "reason": "Retain the positive-energy consequence needed to enter the native nonstationary quotient."
    },
    {
      "id": "collar-coverage--disc-recovered-index-two",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same genuine smoothings from collar-coverage--disc-recovery-smoothing on the initial selected data of nonlinear-estimates--disc-face-sections. Retain the proper-stage selectedSection index, the registered base product-chart index, and TrineNativeIndexTwo at the original delta and local relative-chain cap. This conclusion concerns genuine recovered strips, not the derivative at the preglue. No translation is subtracted."
      },
      "reason": "The recovered index has a valid published route and separate consumers; it must not be used as an unproved preglue-index theorem."
    },
    {
      "id": "collar-coverage--disc-native-continuity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same W, C and native recoveries, with the physical value realizations and local identifications of face-pregluing--disc-scale-continuous-frames. Continuity concerns the literal compactified maps in the original compact-open topology. No independently chosen frame family or change of source norm is permitted.",
        "needs": [
          "face-pregluing--disc-coherent-corrections",
          "face-pregluing--disc-scale-continuous-frames",
          "face-pregluing--disc-corrections",
          "nonlinear-estimates--disc-value-control"
        ]
      },
      "reason": "Rewire the merged local trivialization and include the actual continuous-value control."
    },
    {
      "id": "collar-coverage--disc-injectivity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same C, W and retained physical normalization of face-pregluing--disc-slice-inverse. Compare the original translation classes of the actual recovered strips. Prove that equality of those classes forces equality of the gluing scales; do not identify this with uniqueness in one fixed source slice. No particular dilation readout or scale-independent covector formula is prescribed.",
        "needs": [
          "face-pregluing--disc-coherent-corrections",
          "face-pregluing--disc-slice-inverse",
          "collar-coverage--disc-nonstationarity",
          "collar-coverage--disc-physical-jets",
          "face-pregluing--disc-corrections"
        ],
        "evidence": "Open. stripTranslation in JainFirst/Floer/StripCore.lean is the actual equivalence relation. The broken-strip hypothesis hInjective used by exists_collarFamily in JainFirst/Pairwise/NativeOrdinaryCoherentCollar.lean illustrates the distinct required conclusion. Neither C0 smoothing nor Newton uniqueness proves scale injectivity; the disc argument on the retained maps remains required."
      },
      "reason": "Remove an invented calibration route and expose the shared physical-jet prerequisite without claiming that jets alone establish injectivity."
    },
    {
      "id": "collar-coverage--disc-local-fullness",
      "verdict": "revise",
      "fields": {
        "statement": "For every required pair and face, after one common restriction below the correction, injectivity, nonstationarity and recovered-index thresholds, every open parameter interval J containing epsilon has recovered translation classes containing a neighbourhood of the class of g_epsilon in the original native quotient.",
        "assumptions": "Use exactly the same recovered C and the original quotient charts: mixed-regularity--native-quotient-coverage for nonempty stages, mixed-regularity--base-native-quotient-coverage at the base, and varying-vertex-data--native-quotient-coverage for S. The scale restriction retains all witnesses. This is local openness at positive scales, not coverage of arbitrary disc-convergent sequences or convergence at the missing endpoint."
      },
      "reason": "The original epsilon_inj need not already lie below the recovered-index threshold. Make the common restriction explicit."
    },
    {
      "id": "collar-coverage--disc-native-convergence",
      "verdict": "revise",
      "fields": {
        "statement": "For the actual unary realization of each required Q and the designated building of a face f = (z, side, a), a sequence of native unary configurations with those full external ends that FullConverges to that building can, after discarding a finite prefix, be read as nonstationary native strips w_m from z to z. There are nodes c_m and positive scales epsilon_m tending to zero such that the translated maps converge to the stationary strip away from the node and their side-coordinate rescalings converge to the same fibreDisc a in the marked half-plane coordinate. Both convergences are C-infinity on compact subsets of the smooth loci, including boundary portions away from nodes; the energies tend to 2 pi. The representatives, nodes, scales and subsequence are retained together.",
        "assumptions": "Use the same original Q, full chords and face carrier as nonlinear-estimates--disc-face-sections, together with the actual unary native-geometry bridge and designated face building. Reading general building gauges as physical strip translations and disc rescalings is part of the conclusion, not an assumed identification. This action neither re-extracts a different disc nor asserts the converse along a collar.",
        "needs": [
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "face-pregluing"
        ],
        "evidence": "Open. FullConverges and ParametrizedConverges in JainFirst/NativeInterface/V2/Boundary.lean already include smooth convergence and energy accounting in their building gauges. The missing work is their readback through the actual unary strip realization and compatible marked-disc gauges. discCoordinate in JainFirst/Native/NativeDiscFacePreglueCutoff.lean fixes the insertion convention. Arbitrary initial terms of a convergent sequence need not be nonstationary."
      },
      "reason": "The draft omits the native-geometry bridge, weakens available smooth convergence, and incorrectly requires nonstationarity at every initial term."
    },
    {
      "id": "collar-coverage--disc-slice-closeness",
      "verdict": "revise",
      "fields": {
        "statement": "Every native strip sequence converging to a face in the precise strip-level sense of collar-coverage--disc-native-convergence is eventually, after the retained normalization of node and scale, the literal tube map of a state y_m in the coordinate region and normalization subspace K_{epsilon_m} of the same W, with epsilon_m tending to zero, F_{epsilon_m}(y_m) = 0 and supremum norm of the continuous values of y_m tending to zero.",
        "assumptions": "Use the one W and the normalizations of face-pregluing--disc-slice-inverse. Use the same normalized positions and scales in preglue closeness and coordinate recovery. Source-norm smallness is not assumed. The converse equation follows from the exact residual realization in nonlinear-estimates--disc-face-sections and the original equation of the native strip.",
        "needs": [
          "collar-coverage--disc-slice-normalization",
          "collar-coverage--disc-slice-preglue-closeness",
          "collar-coverage--disc-slice-coordinates",
          "nonlinear-estimates--disc-face-sections"
        ],
        "evidence": "Open. SliceCloseness in JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean is the analogous broken-strip conclusion. For disc faces, normalization, whole-map closeness and actual weighted coordinate recovery are separate missing inputs. With those inputs, this action assembles the sliced zero using the exact physical residual identity."
      },
      "reason": "The draft hides several independent geometric and completed-source obligations inside one child."
    },
    {
      "id": "collar-coverage--disc-value-uniqueness",
      "verdict": "revise",
      "fields": {
        "statement": "There are one positive value tolerance and one later scale threshold, common to the complete face carrier, such that every zero y of the retained F_epsilon lying in its coordinate region and K_epsilon, with continuous values below that tolerance, equals the same correction x_epsilon of C. In particular its source norm is at most 2 M norm(F_epsilon(0)), with M the retained inverse bound.",
        "assumptions": "Use exactly W, C and the retained normalization subspaces and inverses. The candidate y is not assumed to lie in the Newton norm ball. The absorption estimate must use W's actual completed norms and the value-dependent remainder estimate on the coordinate region. Only thresholds may be decreased.",
        "needs": [
          "face-pregluing--disc-coherent-corrections",
          "nonlinear-estimates--disc-completed-norm-estimate",
          "face-pregluing--disc-slice-inverse"
        ],
        "evidence": "Open. exists_spatialOffsetSection_zero_unique_of_value_le in JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean proves the required mechanism for its actual unscaled sources. For W, the value-dependent completed-norm estimate and inverse must justify absorption before Newton-ball uniqueness can be applied. A quadratic estimate restricted to a small norm ball is insufficient by itself."
      },
      "reason": "State the actual a priori uniqueness obligation without silently transferring the unscaled theorem."
    },
    {
      "id": "collar-coverage--disc-collar-full-convergence",
      "verdict": "revise",
      "fields": {
        "needs": [
          "collar-coverage--disc-collar",
          "collar-coverage--disc-physical-jets",
          "collar-coverage--disc-class-addition",
          "collar-coverage--disc-total-energy",
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "ordinary-low-dimensional-compactification--disc-gauge-clauses",
          "equation-convergence--disc-window-data"
        ],
        "evidence": "Open. ParametrizedConverges in JainFirst/NativeInterface/V2/Boundary.lean requires actual smooth map convergence, compatible collapsing gauges, equation convergence, energy convergence and eventual integral-class equality. Use the same corrected family C and the physical-jet, class and energy conclusions from A. Conversion of its physical rescalings to the native building gauges must be proved; C0 smoothing alone supplies neither the smooth clauses nor the full convergence package."
      },
      "reason": "Cross-cluster repair: consume shared A conclusions instead of leaving physical jets and conservation hidden inside B's forward-convergence child."
    },
    {
      "id": "collar-coverage--disc-collar-sobolev-realization",
      "verdict": "revise",
      "fields": {
        "statement": "For every point of the same disc collar, realize its literal corrected native map by SobolevRealization with the original exponent 4, weight rate delta, actual end gaps and boundary labels. Transport W's actual source frame, measure and weight to the unary polygon domain and identify the corresponding completed source and target. The bundle frame must be a frame along the corrected map, obtained from the retained tube with a proved boundary-tangent realization, rather than merely the frame along the preglue. The retained analytic estimates must be in these realized norms; any different norm used in transferring them requires the actual applicable uniform comparison.",
        "assumptions": "Use the same Q, W, C, unary native realization and corrected maps throughout. A scale-dependent interior source frame is not prohibited merely because the ends are cylindrical, but SobolevData.Valid and CylindricalOnEnds must hold literally for the chosen data. Taking the two bundle frames equal does not establish a comparison between different source frames or measures.",
        "needs": [
          "collar-coverage--disc-collar",
          "face-pregluing--disc-corrections",
          "nonlinear-estimates--disc-face-sections",
          "face-pregluing--disc-scale-continuous-frames",
          "ordinary-low-dimensional-compactification--native-geometry"
        ],
        "evidence": "Open. SobolevRealization and BoundaryFrameRealization in JainFirst/NativeInterface/V2/Sobolev.lean concern actual tangent fibres along the corrected map. SobolevData.Valid and CylindricalOnEnds in JainFirst/NativeInterface/Sobolev.lean specify the source geometry. frameJetChange in JainFirst/NativeInterface/V2/Gluing.lean compares two bundle frames under one common source frame; it cannot conceal a source-metric change."
      },
      "reason": "Cross-cluster repair: a preglue frame and a corrected-map frame are different objects, and identical bundle frames do not settle the disputed source norm."
    }
  ],
  "accept_all_others": true,
  "parents": [
    {
      "id": "nonlinear-estimates",
      "add_children": [
        {
          "id": "nonlinear-estimates--disc-completed-norm-estimate",
          "title": "Lift face coefficient bounds to the completed norms",
          "statement": "For the same retained family W, put R_epsilon(x) = F_epsilon(x) - F_epsilon(0) - DF_epsilon(0)x and v_epsilon(x) = the supremum norm of its continuous values. There are a fixed positive fibre radius and K, before the face, node and sufficiently small scale, such that for regional states x,y with values in that fibre ball, norm(R_epsilon(x)-R_epsilon(y)) in Y is at most K times ((v_epsilon(x)+v_epsilon(y)) norm(x-y) in X + v_epsilon(x-y) (norm(x) in X + norm(y) in X)).",
          "assumptions": "Use W's literal completions, target measure, source frame, weight and derivative, with the exact coefficient representation and uniform feature bounds. No source-norm smallness is assumed beyond membership in the stated coordinate region. All constants are for the complete required face carrier in these same norms.",
          "needs": [
            "nonlinear-estimates--disc-uniform-frames",
            "nonlinear-estimates--disc-value-control",
            "nonlinear-estimates--disc-physical-coefficients"
          ],
          "evidence": "Open. spatialOffsetSection_quadratic_of_subBall in JainFirst/Unconditional/StageGluing/Nonlinear/Estimate/SubBall.lean and exists_spatialOffsetSection_zero_unique_of_value_le in JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean exhibit the completed-norm estimates needed by Newton correction and value absorption on their actual StripW1p/StripLp spaces. The coefficient-to-norm argument for W is not supplied merely by reading these theorems in another completion.",
          "files": [
            "JainFirst/Unconditional/StageGluing/Nonlinear/Estimate/SubBall.lean",
            "JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean"
          ],
          "checks": [
            [
              "JainFirst/Unconditional/StageGluing/Nonlinear/Estimate/SubBall.lean",
              "spatialOffsetSection_quadratic_of_subBall",
              "Existing completed-source specialization; its source and target types must be respected."
            ],
            [
              "JainFirst/Unconditional/Polygon/Close/SliceValueClose.lean",
              "exists_spatialOffsetSection_zero_unique_of_value_le",
              "Existing value-absorption consumer, which needs a value-dependent remainder estimate before norm-ball uniqueness."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square; the nonlinear correction and uniqueness in the disc-end gluing argument. The precise outstanding norm transfer is identified in blueprint/evidence/disc-nonlinear-scale-handoff.md.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "nonlinear-estimates--disc-completed-norm-estimate"
      ],
      "needs_remove": [],
      "parent_note": "The actual uniform quadratic remainder follows by combining the retained completed-norm estimate with the uniform value estimate on one common source ball; every term uses the same W and actual derivative.",
      "reason": "The four proposed inputs do not alone justify applying a StripW1p theorem in a new completion. The added estimate makes the parent an actual assembly and also supports value uniqueness."
    },
    {
      "id": "face-pregluing--disc-corrections",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [],
      "parent_note": "The coherent correction, smooth-recovery, original-equation and finite-energy inputs assemble the literal tube maps of one retained W and C into native strips; the coherent construction uses the retained local trivializations and normalized inverses.",
      "reason": "The four proposed direct parent inputs are correct. After the two merges there are eight children, with no second section selection and no native-strip premise in its own recovery fields."
    },
    {
      "id": "collar-coverage--disc-collar",
      "add_children": [
        {
          "id": "collar-coverage--disc-physical-jets",
          "title": "Converge the physical jets of the disc recoveries",
          "statement": "For each face and fixed node, the same native recoveries g_epsilon converge as epsilon tends to zero in C-infinity on compact subsets away from the node to the stationary strip, and their physical side-coordinate rescalings at that node and scale converge in C-infinity on compact subsets of the closed half-plane to the same marked representative fibreDisc a in the insertion coordinate. Boundary portions away from the node are included, and the same scales and representatives are used in both readings.",
          "assumptions": "Use the literal native recoveries of C, the original Q and boundary structures, and the C0 smoothing comparison with the published preglue. This is spatial-jet convergence, not differentiation with respect to the gluing parameter, injectivity, or full-building convergence.",
          "needs": [
            "collar-coverage--disc-recovery-smoothing",
            "face-pregluing--disc-coherent-physical-equation"
          ],
          "evidence": "Open. discCoordinate_rescaled_core in JainFirst/Native/NativeDiscFacePreglueCutoff.lean identifies the preglue's rescaled core. ParametrizedConverges in JainFirst/NativeInterface/V2/Boundary.lean requires all spatial derivative orders on smooth component loci. C0-smallness of the correction does not itself supply those derivative conclusions; the original equation and boundary elliptic estimates must do so.",
          "files": [
            "JainFirst/Native/NativeDiscFacePreglueCutoff.lean",
            "JainFirst/NativeInterface/V2/Boundary.lean"
          ],
          "checks": [
            [
              "JainFirst/Native/NativeDiscFacePreglueCutoff.lean",
              "discCoordinate_rescaled_core",
              "Exact rescaled insertion coordinate for the published preglue."
            ],
            [
              "JainFirst/NativeInterface/V2/Boundary.lean",
              "ParametrizedConverges",
              "The native consumer includes all spatial derivative orders, not only C0 convergence."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square and the identification of minimal-disc ends; smooth convergence on components in the standard compactness and gluing argument.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [],
      "needs_remove": [],
      "parent_note": "The same recovered family gives the punctured native quotient collar by continuity, injectivity and local fullness after one common threshold restriction, with its proved class, energy, nonstationarity and recovered index; physical-jet convergence is a shared upstream input, while endpoint full convergence, coverage and Sobolev realization remain separate.",
      "reason": "The seven proposed direct inputs remain correct. Physical jets enter through injectivity and are also consumed by B. Compact escape is not an additional prerequisite for this punctured open collar."
    },
    {
      "id": "collar-coverage--disc-coverage",
      "add_children": [
        {
          "id": "collar-coverage--disc-slice-normalization",
          "title": "Normalize the node and scale of disc-convergent strips",
          "statement": "For every sequence with the strip-level disc convergence of collar-coverage--disc-native-convergence, choose one sequence of translations and positive scales tending to zero for which the retained physical normalization of face-pregluing--disc-slice-inverse vanishes and the translated and rescaled maps still converge to the same stationary component and marked representative. These choices are retained in every subsequent closeness and coordinate statement.",
          "assumptions": "Use exactly W and its retained position-and-scale normalization, the fixed face representative and the supplied disc-convergent sequence. No small completed-source norm or existence of a sliced source state is assumed.",
          "needs": [
            "collar-coverage--disc-native-convergence",
            "face-pregluing--disc-slice-inverse"
          ],
          "evidence": "Open. nonempty_allStagePhysicalPhaseSlices in JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesAllStages.lean illustrates retained physical normalizations for broken strips. SliceCloseness in JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean requires actual normalization of the nearby maps. Neither theorem provides the disc node-and-scale normalization.",
          "files": [
            "JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesAllStages.lean",
            "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlicesAllStages.lean",
              "nonempty_allStagePhysicalPhaseSlices",
              "Broken-strip template only; not a disc-normalization theorem."
            ],
            [
              "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean",
              "SliceCloseness",
              "Normalization is required on the same maps subsequently represented in the source."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square; surjectivity of the minimal-disc gluing chart modulo strip translation.",
          "basis": "consult 025"
        },
        {
          "id": "collar-coverage--disc-slice-preglue-closeness",
          "title": "Control disc convergence over the whole preglued strip",
          "statement": "For a sequence converging at strip level to the fixed face, in its retained translations and rescalings, the supremum distance on the compactified square from the translated strip map to the published preglue at the same fixed node and corresponding scale tends to zero. This includes the insertion neck and both infinite tails.",
          "assumptions": "Use the same disc, nodes, scales and original native strips as the supplied convergence. Apply the statement also to the normalized choices of collar-coverage--disc-slice-normalization. Local convergence on the principal and rescaled components is not substituted for the asserted global distance bound.",
          "needs": [
            "collar-coverage--disc-native-convergence",
            "face-pregluing",
            "height-mixed-decay"
          ],
          "evidence": "Open. exists_neck_control in JainFirst/Unconditional/DiscClassSurgery/Controls.lean controls the explicit published preglue. It does not control an arbitrary strip merely from componentwise C0 convergence. The corresponding no-neck and tail confinement for the given native strip sequence, using its energy accounting and original end estimates, remains required.",
          "files": [
            "JainFirst/Unconditional/DiscClassSurgery/Controls.lean",
            "JainFirst/Native/NativeDiscFacePreglueCutoff.lean"
          ],
          "checks": [
            [
              "JainFirst/Unconditional/DiscClassSurgery/Controls.lean",
              "exists_neck_control",
              "Control of the explicit preglue; the arbitrary nearby-strip conclusion remains open."
            ],
            [
              "JainFirst/Native/NativeDiscFacePreglueCutoff.lean",
              "discCoordinate_rescaled_core",
              "The core comparison uses the same scale and marked representative."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square; no-neck control in the inverse to minimal-disc gluing.",
          "basis": "consult 025"
        },
        {
          "id": "collar-coverage--disc-slice-boundary-traces",
          "title": "Recover the exact boundary traces in the face tubes",
          "statement": "On one uniform positive fibre neighbourhood of the retained W, inverse tube coordinates of points on either original brane belong exactly to the corresponding retained trace plane at that boundary point, uniformly over the complete face carrier and sufficiently small scales.",
          "assumptions": "Use the actual retained tubes and inverse fibre coordinates controlled by nonlinear-estimates--disc-uniform-frames. The forward fact that trace-plane vectors map into a brane does not replace this converse. No new tube or trace plane is selected.",
          "needs": [
            "nonlinear-estimates--disc-uniform-frames"
          ],
          "evidence": "Open. exists_trineSpatialRecovery_boundary_radius in JainFirst/Pairwise/TrineSpatialReverseTrace.lean proves a converse trace statement for its specified trine tube. A corresponding statement for the actual disc-face family W is still needed.",
          "files": [
            "JainFirst/Pairwise/TrineSpatialReverseTrace.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/TrineSpatialReverseTrace.lean",
              "exists_trineSpatialRecovery_boundary_radius",
              "Existing converse-trace template with an explicit same-tube hypothesis."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square; boundary-compatible inverse coordinates in the disc gluing chart.",
          "basis": "consult 025"
        },
        {
          "id": "collar-coverage--disc-slice-coordinates",
          "title": "Recover weighted face coordinates of nearby native strips",
          "statement": "There are a uniform positive physical-distance tolerance and C such that every same-ended native strip sufficiently close on the compactified square to a retained face preglue has a state y in that preglue's actual completed source and coordinate region whose literal tube map is that strip, with supremum value norm at most C times the physical supremum distance. This holds throughout the sufficiently small scale range and complete face carrier.",
          "assumptions": "Use the same W, inverse tube coordinates and exact boundary traces, the original full ends and positive weight delta below the retained end-decay rates. Prove completed-source membership using the actual first jets and end decay; small source norm is not a premise or conclusion. At S use the retained original local packet's end estimates, and at every stage use the corresponding original weighted end estimates.",
          "needs": [
            "nonlinear-estimates--disc-uniform-frames",
            "collar-coverage--disc-slice-boundary-traces",
            "height-mixed-decay"
          ],
          "evidence": "Open. exists_regional_state_of_exp_decay in JainFirst/Floer/V4/PairExistence/SpatialStripDecayingState.lean gives weighted regional membership from a smooth coordinate field, exact traces and first-jet decay in its actual StripW1p source. The coordinates, uniform physical-value bound and applicable completion argument for W remain to be proved.",
          "files": [
            "JainFirst/Floer/V4/PairExistence/SpatialStripDecayingState.lean"
          ],
          "checks": [
            [
              "JainFirst/Floer/V4/PairExistence/SpatialStripDecayingState.lean",
              "exists_regional_state_of_exp_decay",
              "Membership requires exact traces and decay of the coordinate first jet above the original weight."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, sec:intersection, eq:pair-square; recovery of nearby strips in the retained weighted disc-face chart.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [],
      "needs_remove": [],
      "parent_note": "Native convergence, the assembled sliced-coordinate conclusion and value uniqueness identify every sufficiently close strip with the same correction family and hence its disc collar; normalization, global closeness, reverse traces and weighted membership are explicit upstream obligations.",
      "reason": "The original three direct parent inputs remain correct, but slice closeness was under-split. No separate converse-equation child is necessary once the exact residual identity is part of the face-section construction."
    },
    {
      "id": "pair-square--disc-boundary-weight",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [
        "class-stabilization"
      ],
      "reason": "Do not apply DRAFT-A's proposed arrow: this action is explicitly claimed by cbf0f and is absent from REVIEW-A. Current main already proves class-stabilization, but identifying every actual boundary with the same retained limiting disc is not supplied by that arrow alone. Preserve the existing record for its owner."
    }
  ],
  "doubts": [
    {
      "cluster": "A",
      "doubt": "General scope and shared selection",
      "decision": "Keep one statement per joint covering S, proper stages and the base, with their distinct retained index and chart interpretations explicit. Do not split merely for naming symmetry. Instantiate the initial datum, weight and all nodal-inverse scopes on one witness; independently invoking existential selectors does not establish equality."
    },
    {
      "cluster": "A",
      "doubt": "Fixed node versus node-uniform bounds",
      "decision": "A fixed node per face suffices for the correction family after choosing the translation normalization. It does not erase the existing uniform-right-inverse contract. The weighted norm is not translation invariant, so translation symmetry alone is not a proof of node-uniform analytic estimates."
    },
    {
      "cluster": "A",
      "doubt": "Conformal versus unscaled norm",
      "decision": "Stay neutral at the record level by requiring W to specify its actual completion and by stating every estimate on W. The raw derivative obstruction rules out a uniformly bounded raw coordinate-jet argument, not every unscaled nonlinear argument. Neither a branch proposal nor a scalar density inequality fixes or identifies the completed norms."
    },
    {
      "cluster": "A",
      "doubt": "Nonlinear 1(a): completed-norm engine",
      "decision": "This is a genuine missing obligation. Add nonlinear-estimates--disc-completed-norm-estimate. The parent then derives its quadratic estimate from that result and value control instead of pretending an unscaled theorem already applies."
    },
    {
      "cluster": "A",
      "doubt": "Nonlinear 1(b): universal bounded-frame statements",
      "decision": "Replace them by properties of one retained W. The draft's feature bounds do not control every arbitrary admissible tube, its inverse or its nonlinear derivatives."
    },
    {
      "cluster": "A",
      "doubt": "Nonlinear 1(c): held inverse interface",
      "decision": "The inverse must invert exactly DF(0) for W in W's norms. Record this as an interface requirement now. Do not mutate the held uniform-right-inverse action; its owner must explicitly reconcile the section dependency and representative transport when publishing its implementation."
    },
    {
      "cluster": "A",
      "doubt": "Corrections 2(a,b): two phases and kernel dimension",
      "decision": "Do not accept the prescribed scale-independent covectors or derive a preglue kernel dimension from the genuine-smoothing index theorem. Merge normalization into the normalized inverse construction; prove whatever kernel and transversality facts that actual construction uses."
    },
    {
      "cluster": "A",
      "doubt": "Corrections 2(c): frames versus identifications",
      "decision": "Merge source identifications into local scale trivialization. Keep equation continuity separate because it is a property of the original nonlinear residual in those identifications."
    },
    {
      "cluster": "A",
      "doubt": "Corrections 2(d): native Strip fields",
      "decision": "Keep smoothness, the original pointwise equation and finite energy separate. They are independent conclusions even though Strip packages them together. Their premises must refer to literal tube maps rather than already constructed native strips."
    },
    {
      "cluster": "A",
      "doubt": "Collar 3(a): class, energy, nonstationarity and index",
      "decision": "Keep these separate applications on the same recoveries. Their consumers differ, and a short proof does not make distinct conclusions one obligation. Do not add a separate compact-escape prerequisite to the punctured collar."
    },
    {
      "cluster": "A",
      "doubt": "Collar 3(b): physical jets",
      "decision": "Add one shared physical-jet child in A and use it in B's forward FullConverges action. It is not identical to C0 smoothing. Spatial jets also do not by themselves prove scale injectivity or derivatives with respect to the scale."
    },
    {
      "cluster": "A",
      "doubt": "Coverage 4: unscaled engines and native reading",
      "decision": "Prove value absorption in the actual W norms, then use ordinary equality and quotient assembly for coverage. Add the actual unary native-geometry and face-building inputs to native reading. Reverse traces and weighted membership cannot be hidden in that reading."
    },
    {
      "cluster": "A",
      "doubt": "Weight 5(a): ownership",
      "decision": "The explicit cbf0f claim includes pair-square--disc-boundary-weight. Exclude its proposed record modification; a regex matching only the first claimed id is not an ownership decision."
    },
    {
      "cluster": "A",
      "doubt": "Weight 5(b,c): route and broad conservation",
      "decision": "Do not choose a second weight-attachment route in this split. Current main proves class-stabilization including the base stage, so the report's missing-base premise is stale. The gluing class theorem remains a reusable fact for the owner's chosen boundary attachment."
    },
    {
      "cluster": "A",
      "doubt": "Weight 5(d,e): S scope and actual boundaries",
      "decision": "physicalFirstDisc_source_nativeWeight applies to its retained critical profile and disc witness, not automatically to every abstract boundary point. The owner still needs the actual boundary-to-retained-face identification from compactification and end acceptance. Neither a broad conservation arrow nor a potential formula supplies that identification."
    },
    {
      "cluster": "B",
      "doubt": "Stage slice 1(a-e)",
      "decision": "Keep reverse traces distinct from weighted coordinate recovery, but do not add another child merely for the inverse-function proof inside recovery. Keep the claimed S lane untouched. Use the coefficient/native-chart state identification explicitly. A theorem's location under ordered-levels does not make the entire ordered-level construction a prerequisite; cite the actual end-gap result and retained base packet rather than inventing new end estimates."
    },
    {
      "cluster": "B",
      "doubt": "Collar coherence 2(a-c)",
      "decision": "Only topological compatibility is required by the cited native interface. Distinct-face separation and escape must be coordinated with C's limit uniqueness and interior identity; do not repeat their proofs or add a stage escape node solely for symmetry. When deducing escape from C, restrict to the same required index-two class fibres rather than silently using C's conclusion for arbitrary quotient sequences."
    },
    {
      "cluster": "B",
      "doubt": "Parameter convergence 3(a-c)",
      "decision": "Use A's one shared physical-jet, class and energy conclusions in disc forward convergence. Use C's actual unary geometry bridge. Keep reverse parameter convergence separate, and retain extension of the same family beyond the chosen far collar endpoint; continuity only on an open interval does not prevent escape through that endpoint."
    },
    {
      "cluster": "B",
      "doubt": "Sobolev realizations 4(a-c)",
      "decision": "One actual Sobolev realization per genuinely different tube family is appropriate; do not split its defining clauses into eight nodes. Keep the stage statement all-stage with the base cap explicit. The S realization is outside the claimed slice-closeness task. The disc realization must use A's actual source data and a frame along the corrected map."
    },
    {
      "cluster": "B",
      "doubt": "End acceptance 5(a,b)",
      "decision": "Keep broken and disc acceptance as separate assemblies with the literal class-fibre and native-configuration transports. Face-building injectivity should have one owner and be consumed by both face classification and multiplicity assembly; it is not Newton uniqueness."
    },
    {
      "cluster": "B",
      "doubt": "Face list 6(a-d)",
      "decision": "Deduplicate face-list--stationary-face-buildings against ordinary-low-dimensional-compactification--disc-face-buildings, retaining the latter's representative-independence conclusion and rewiring both consumers. Coordinate base bubble shape with C's base-disc-limits rather than proving it twice. Conservation and shape are different conclusions. Classification of an already supplied FullConverges limit need not depend on the complete compactification parent."
    },
    {
      "cluster": "C",
      "doubt": "D1: compact space versus sequential extraction",
      "decision": "Do not reinterpret the unchanged compact-space parent as only sequential extraction. Assemble its actual compact topology from extraction, interior identity and collars, then let boundary-topology add the one-manifold assertion. Put the relevant collar and topology prerequisites at the stage where that topology is first claimed; avoid a parent cycle."
    },
    {
      "cluster": "C",
      "doubt": "D2: native geometry choice",
      "decision": "Construct the actual unary bridge for the geometry used by downstream counts, preserving its original labels and datum. Do not impose a new global two-label Floer geometry with unneeded reverse-pair or higher-arity choices. Prove the Maslov identification actually needed for the same disc class; do not call it definitional without checking."
    },
    {
      "cluster": "C",
      "doubt": "D3(a-c): base limits and conservation",
      "decision": "Keep the established vertex-product base route. Separate genuinely missing transfer conclusions if needed, but reuse one base shape statement with B. Current main already proves the original all-stage energy and class conservation on retained witnesses, so those are inputs, not new base-conservation obligations."
    },
    {
      "cluster": "C",
      "doubt": "D4: proper-stage waiting on base conservation",
      "decision": "The reported blocking status is stale: energy-equality and class-stabilization are Formalized on current main. Retain a dependency only for the precise conservation conclusion used, with its same-witness hypotheses."
    },
    {
      "cluster": "C",
      "doubt": "D5: local caps, classified witnesses and energy cutoff",
      "decision": "Keep these attachments Open until proved for the initial retained delta and the same critical witness. A theorem assuming energy strictly below 2 pi does not cover every index-two sequence, in particular the minimal-disc energy case. Do not repair this by reselecting a smaller weight, a new datum or an independently classified disc."
    },
    {
      "cluster": "C",
      "doubt": "D6: local-S small-energy input",
      "decision": "Require an actual S equation-passage proof. Either derive the needed estimate from the literal product realization or prove its S specialization within that action; membership in the same ambient product is not an automatic transfer."
    },
    {
      "cluster": "C",
      "doubt": "D7: affine bubbles and native windows",
      "decision": "The gauge-conversion assertion must remain an explicit Open obligation. Do not assume a fixed limiting disc automorphism suffices. Prove convergence of the actual coordinate changes and TimeCollapses for those same gauges, or use the published windows after a proved conversion."
    },
    {
      "cluster": "C",
      "doubt": "D8: map clauses versus gauge clauses",
      "decision": "Keep analytic map/jet convergence separate from domain and node-collapse geometry. These have different hypotheses and independent consumers, including B's disc forward convergence."
    },
    {
      "cluster": "C",
      "doubt": "D9: cross-cluster overlap",
      "decision": "Use one designated disc-building construction, preferably C's representative-independent record. A's native-to-strip reading is the converse direction and should remain separate. Limit uniqueness for sequences does not by itself prove injectivity for unrealized face buildings; retain or prove the unconditional face-building identification needed by the interface. Coordinate escape consequences with B."
    },
    {
      "cluster": "C",
      "doubt": "D10: finite faces",
      "decision": "Use the already proved complete carrier finiteness, including OrdinaryFaceCarrier and TrineFaceCarrier from DiscResidual/Faces.lean. Do not turn potential cancellation into an artificial prerequisite merely because a finiteness lemma appears in its files."
    },
    {
      "cluster": "C",
      "doubt": "D11: reparametrization assembly",
      "decision": "Keep the short one-level/interior and two-level/positive-face identifications inside assembly, provided they identify the literal retained maps, classes and full ends. They do not need independent proof-history nodes."
    },
    {
      "cluster": "C",
      "doubt": "D12-D13: interval charts and end gaps",
      "decision": "The one-dimensional native-chart conclusion must be established for S and the base using their actual regular charts and retained index laws. Use the initial selection's registered relative law and actual end gaps; do not add a new selector or regard the mere presence of stageNondegenerate in a file as an ordered-level dependency."
    },
    {
      "cluster": "C",
      "doubt": "D14-D15: manuscript granularity and stale evidence",
      "decision": "Uniqueness, finite faces and the interior topology identity are legitimate prerequisites of the published compactification interface despite the manuscript's compressed exposition. Their exact hypotheses, rather than analogy counts, determine granularity. Remove stale prose calling the base quotient coverage and current conservation actions Open."
    },
    {
      "cluster": "D",
      "doubt": "Endpoint E1, seed endpoints and ordinary compactification",
      "decision": "Share the end-window theorem with H_tau only through the exact end-collar hypothesis for the same selected endpoint. Restrict required problems to the endpoints actually used by the chosen proof; seed constructors are not automatically additional counted problems. Do not require index-two ordinary compactification where only rigid end-fibre compactness is used."
    },
    {
      "cluster": "D",
      "doubt": "Zero-dimensional Z8, Z1/Z2 and Z7",
      "decision": "Reuse fixed-K extraction for fixed-K limits and common autonomous end statements; retain the genuinely varying H_tau passage separately. Require actual index attachment for every included compact or cylindrical problem instead of extending a differently scoped action by interpretation. Add the moving-track label input to class conservation."
    },
    {
      "cluster": "D",
      "doubt": "D15, D10 and breaking-carrier finiteness",
      "decision": "An unchanged claim of an actual compactification cannot be discharged by attaching a set of formal breakings without its topology and gluing incidence. Separate extraction from topological assembly to remove the existing parent cycle. Strip-level convergence is adequate if the required continuation consumer is formulated there; do not import NativeEndGluingAcceptance machinery solely for analogy. Boundary-carrier finiteness legitimately uses the finite continuation counts."
    },
    {
      "cluster": "D",
      "doubt": "D3-D5 and common carrier",
      "decision": "Keep a single inverse statement across end data when the same continuation interface is used, with actual regularity and chart-transfer hypotheses for every endpoint. Fix the entire weight function, frames and completions in one retained preglue family, not just the number delta. Keep smoothness, equation and energy separate. The common-family construction needs the finite required breaking carrier, not a presumed finite set of all constructors."
    },
    {
      "cluster": "D",
      "doubt": "D6-D7 and gluing granularity",
      "decision": "Keep energy convergence, not exact energy addition. On the drafted area-plus-curvature route, retain the class-addition dependency at the recovery level. Linear index transport is permissible only with actual operator and chart identifications proved; sliced invertibility is not automatically an index theorem for another chart. As in A, merge neck-continuous frame selection and source identification into one retained local trivialization, while keeping equation continuity separate."
    },
    {
      "cluster": "D",
      "doubt": "D11-D12: H_tau classes and moving labels",
      "decision": "Keep one H_tau class-addition obligation in capped-weights--continuation-parameter-class-addition, covering composition and interior end-breaking collars as well as the identity specialization. Depend on E's literal recovery children, not its completed gluing parent. Prove the actual moving-track inclusion and full-dart relabelling; a similarly named cylinder label is insufficient."
    },
    {
      "cluster": "D",
      "doubt": "D1-D2, chosen common image and D16",
      "decision": "Use the selected common-image Q(p*) and selected moving comparisons required by the manuscript proof; do not enlarge the task to unregularized seed data. Keep the compact independent weighted-map action in its stated scope. E's comparison-chain-maps supplies the moving comparison identity using the shared topology and class-constancy children. Preserve held actions; include their actual contracts as dependencies where used."
    },
    {
      "cluster": "E",
      "doubt": "R-1, R-2 and R-3",
      "decision": "Interior universal onto-ness may be stated for tau > 0; the identity collar separately requires a genuine smooth relative chart at tau = 0. Transfer regularity between the actual cylindrical and continuation weights by a proved common-weight or operator argument, not an assumed equality. Use the same two-sided translated family fixed by the current manuscript and parameter-data contract; do not switch to selectedData during the regularity argument."
    },
    {
      "cluster": "E",
      "doubt": "C-1 and C-2",
      "decision": "Retain the required uniform confinement application unless the final held parameter-data contract explicitly supplies it; existing constructor theorems are reusable evidence. Place homotopy-count finiteness once and let both the homotopy and weighted-boundary consumers use it. Moving it between those consumers does not justify a duplicate."
    },
    {
      "cluster": "E",
      "doubt": "C-3 and C-4",
      "decision": "Keep index-minus-one compactness and index-zero boundary classification separate. Extend the single moving-track label transport in D to the same H_tau family and use it in parameter-limit-classes and parameter-weight-constancy."
    },
    {
      "cluster": "E",
      "doubt": "G1: interior end-breaking collars",
      "decision": "These collars are genuinely required for d h + h d. Do not silently interpret an unchanged parent statement mentioning only identity/composition configurations as including a different boundary type. Give the interior end-breaking programme its own assembly parent feeding the homotopy boundary topology; retain its necessary children under that parent."
    },
    {
      "cluster": "E",
      "doubt": "G2-G3: class ownership and energy",
      "decision": "Use D's single H_tau class-addition child for the same composition and end-breaking recoveries. Keep energy convergence rather than exact addition. Spatial convergence alone does not exclude neck-energy loss: either use class plus curvature control or prove the needed global energy control in the energy child. Rewire class addition to recoveries before adding energy dependencies so no collar-level cycle is introduced."
    },
    {
      "cluster": "E",
      "doubt": "G4-G5: convergence interface and copied joints",
      "decision": "Do not add polygon-native readback or Sobolev acceptance solely by analogy if the continuation consumer uses the defined strip-level topology. Merge each composition/end-breaking neck-continuous frame and source-identification pair into one retained local trivialization; keep equation continuity as a separate analytic conclusion."
    },
    {
      "cluster": "E",
      "doubt": "G6-G7: identity and two ends",
      "decision": "The identity collar is the relative implicit-function collar, not a gluing programme. Its boundary fibre must later be identified with the stationary solutions and unit weights. One end-breaking statement can cover input and output ends when both literal endpoint attachments are explicit."
    },
    {
      "cluster": "E",
      "doubt": "W-1 and W-2",
      "decision": "Place full boundary topology downstream of extraction and all three boundary types' collars, without creating a gluing/compactification cycle. Identity-fibre classification and the stationary unit-weight formula should be distinguished: reuse the published stationary-weight formula in assembly rather than making it a second unidentified fibre condition."
    },
    {
      "cluster": "E",
      "doubt": "T-1, T-2 and T-3",
      "decision": "Use D's continuation-fibre-topology and continuation-class-local-constancy directly for the moving comparison chain maps. Remove an independent-weighted-map dependency from triangular identification if it supplies only the separate endpoint comparison. The autonomous weight identification must concern the actual cylindrical continuation count weight; stageContinuationWeight is not a substitute without an explicit same-label identification."
    },
    {
      "cluster": "E",
      "doubt": "General: round trips, shared extraction and held data",
      "decision": "Retain only the round trip required for the chosen ChainRetract proof. Share truly generic end extraction and label transport with D, while keeping varying-window central equations and escaping-neck classification specific to H_tau. Preserve the same selected comparison members and all held data contracts; no new baseline comparisons, fresh weights or selectors may enter through the decomposition."
    }
  ],
  "prohibitions": [
    "Do not prescribe the conformal metric or an unscaled completion before the actual retained W and its inverse, nonlinear, recovery and native-realization interfaces have been reconciled.",
    "Do not infer uniform Sobolev equivalence from scaleFactor positivity, target-density domination, fixed-scale equivalence or identity of two bundle frames.",
    "Do not replace fibreDisc or the published fibre preglue with an independently selected chart representative without the actual physical and completed-operator transport.",
    "Do not reselect the initial datum, positive weight, face sections, correction zeros, disc witness, subsequence, nodes or scales to prove a later property.",
    "Do not use the index of a genuine recovered smoothing as the unproved index or kernel dimension of the derivative at its preglue.",
    "Do not treat Newton uniqueness in one fixed slice as injectivity in scale, local fullness, or coverage of arbitrary disc-convergent strips.",
    "Do not treat C0 smoothing as physical-jet convergence or FullConverges; retain the gauge, equation, energy and class clauses on the same witnesses.",
    "Do not assume native Strip membership inside the children proving its smoothness, equation or finite-energy fields.",
    "Do not weaken the held uniform-right-inverse node contract or edit the claimed pair-square--disc-boundary-weight action through this split.",
    "Do not publish duplicate disc-building, H_tau class-addition, base bubble-shape or shared end-extraction obligations across clusters.",
    "Do not silently weaken a parent claiming an actual compact space or actual boundary to a statement about extracted sequences or a formally attached boundary set.",
    "Do not retain obsolete check descriptions that identify scaleFactor as the selected source metric; update evidence/check descriptions to match the reviewed statements.",
    "Do not mark any new child Formalized solely because its template declaration exists or because syntactic dependency validation passes.",
    "Do not count this A review or accept_all_others as independent acceptance of the unreviewed B-E records."
  ]
}
```


---

## Consult 025B — reply of GPT Astra 6

Source: `research/agents/weight_actions/blueprintsplit/consult-025B-reply.md`

Cluster B needs revision before publication. I recommend **20 children instead of 24**: drop four separation/escape actions, share C’s stationary-disc construction, and add one corrected-disc physical-jet convergence action.

The six ordinary slice-closeness children are justified. Their main corrections are the boundary radius, dependency scope, and evidence: the phase derivative and continuous small-shift machinery already exist. Neither global weighted smallness nor a new selection is needed.

Collar coherence is topological compatibility of charts on the same quotient. Hausdorff separation belongs to C’s limit-uniqueness/topology construction. Both reverse parameter implications follow from arbitrarily small-tail coverage and collar injectivity; continuity at an excluded far endpoint is unnecessary.

A must remain neutral about the disc completion. C must construct an actual compact topology, retain the original caps and witnesses, and fix its marked-disc attachment. D/E’s larger gluing programmes are not excessive merely by count, but E’s interior end-breaking programme belongs under the weighted-boundary obligation, not the unchanged identity/composition parent.

The Sobolev actions need actual norm transport. Native strips’ raw exponential weight and the polygon interface’s smooth, end-normalized norm data are not identified by using the same bundle frame. The manuscript’s [RS01 reference](https://ems.press/content/serial-article-files/17481) supplies exponential-decay analysis, not a choice of disc completion.

Below, each parent’s `needs_add` **replaces the union of its proposed addition lists**; retain main’s existing inputs except `needs_remove`. Three cross-cluster child patches make the shared dependencies concrete. `accept_all_others` applies only to the remaining REVIEW-B children. The revised dependency graph was checked for unresolved references and cycles; no files or Lean were changed.

```json
{
  "children": [
    {
      "id": "collar-coverage--stage-slice-neck-confinement",
      "verdict": "revise",
      "fields": {
        "needs": [
          "no-neck",
          "ordinary-stage-data--chord-finiteness",
          "small-energy",
          "equation-convergence"
        ],
        "evidence": "Open. StripBrokenConverges is defined in JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean. The remaining assertion is uniform confinement on the three complementary regions of the SAME two-window convergence. Derive exhaustion of the energy by the two windows from their convergence and the total-energy limit; apply the small-energy and no-neck controls and identify the three chords from the prescribed component ends. The stage nondegeneracy lemma in the OrderedLevels sources is supporting evidence, not a reason to require an ordered-level extraction. No new subsequence, profiles, index restriction, tube or weight is introduced."
      },
      "reason": "The confinement statement is needed, but ordered-level extraction is not. Dependencies must express mathematical prerequisites rather than ownership of a supporting source file."
    },
    {
      "id": "collar-coverage--stage-slice-phase-normalization",
      "verdict": "revise",
      "fields": {
        "evidence": "Open. The normalized physical phase kernels and their continuous shift derivatives are already supplied by exists_original_test_kernel in JainFirst/Pairwise/NativeOrdinaryPhasePosition.lean. The same file applies exists_continuous_unique_small_shift from JainFirst/Analysis/ContinuousShiftRoot.lean; its published ordinary-phase consequences retain uniqueness and domain control. What remains here is to instantiate the continuous root construction for the two converging translated maps, for the supplied source identifications and physical phases, and obtain shifts tending to zero. This yields p_m = c_m - sigma_m + o(1) and q_m = c_m + sigma_m + o(1). It does not require a new phase, derivative theorem or selected family."
      },
      "reason": "The draft incorrectly lists the phase derivative and its local positivity as missing."
    },
    {
      "id": "collar-coverage--stage-slice-boundary-traces",
      "verdict": "revise",
      "fields": {
        "statement": "For every ordinary-stage member P and every member b of its complete broken-pair carrier, there exist a neck N and a radius r > 0, with r no larger than half the retained tube radius, such that for every R >= N, every longitudinal coordinate a and each side t in {0,1}, the coefficient tube of the retained restored preglue at R maps a vector xi with norm less than r into the original boundary brane on that side if and only if xi belongs to stagePlanes at (a,t). The same N and r work for every R >= N.",
        "assumptions": "Use the original ordinary-stage datum, weight and complete carrier, including the base stage, and the SAME retained framed preglue family used by the coherent corrections. The tube and planes are stageTube and stagePlanes of JainFirst/Unconditional/CollarValueUniqueness/Consumer.lean. Only the tested fibre ball is restricted; no tube, frame or plane is reselected. The forward boundary inclusion is already part of the retained tube. The new assertion is its converse on some uniform positive radius.",
        "needs": [
          "strip-gluing--stage-uniform-frames"
        ],
        "evidence": "Open. The retained tubes give the forward boundary inclusion and fibrewise injectivity. Compact control of their frame data is available in JainFirst/Unconditional/StageGluing/Nonlinear/Lipschitz/CompactClass.lean. The fixed-tube model is exists_trineSpatialRecovery_boundary_radius in JainFirst/Pairwise/TrineSpatialReverseTrace.lean. A reverse boundary inclusion on a positive radius uniform in R remains to be established for the retained ordinary-stage tubes. None of these facts specifies that the radius is exactly half the original radius."
      },
      "reason": "The fixed half-radius assertion is stronger than the required recovery statement and is not supplied by the cited results. The nonlinear remainder theorem is not a prerequisite of this tube property."
    },
    {
      "id": "collar-coverage--stage-slice-coordinates",
      "verdict": "revise",
      "fields": {
        "needs": [
          "collar-coverage--stage-slice-boundary-traces",
          "strip-gluing--stage-uniform-frames",
          "strip-gluing--stage-preglue",
          "mixed-regularity--selected-end-jets",
          "mixed-regularity--base-stage"
        ],
        "evidence": "Open. The regional-state constructions exists_regional_state_of_exp_decay and map_eq_of_smooth_representative in JainFirst/Floer/V4/PairExistence/SpatialStripDecayingState.lean, together with exists_stripW1p_of_coordinateJet_bound in JainFirst/Native/StripAnalysis/CoordinateJetControl.lean, apply to the actual recovered coordinate field. Proper-stage end jets are available from the selected-end-jets input. At the base stage use baseStage_ambientQuotientEndJets_of_originalLocalPacket in JainFirst/Pairwise/NativeBaseStagePacketAmbientEndJets.lean for the same original packet. What remains is a uniform local inverse and value estimate for the retained tubes, the reverse trace property, and the chain-rule/end-decay verification placing the coordinate field in the original weighted source. No bound of its weighted norm or first derivative by its C0 distance is asserted. The base quotient-coverage theorem and the nonlinear remainder theorem are not needed merely because supporting lemmas occur in their sources."
      },
      "reason": "Keep the inverse-coordinate argument inside this recovery statement. Separate uniform C0 control from weighted membership; do not introduce a false uniform derivative estimate from C0 closeness."
    },
    {
      "id": "collar-coverage--broken-collar-separation",
      "verdict": "drop",
      "fields": {},
      "reason": "Not an additional obligation of compatibility with the native quotient atlas. Separation in the compactification is a consequence of ordinary-low-dimensional-compactification--limit-uniqueness, the face-convergence identities and FaceCollars.exists_compactification. Retaining this special case duplicates that route."
    },
    {
      "id": "collar-coverage--disc-collar-separation",
      "verdict": "drop",
      "fields": {},
      "reason": "As for broken-collar-separation: use ordinary-low-dimensional-compactification--limit-uniqueness and the common topology assembly. No additional collar-level separation action is needed."
    },
    {
      "id": "collar-coverage--broken-collar-full-convergence",
      "verdict": "revise",
      "fields": {
        "assumptions": "Q is the originally selected S or P(s), including the base stage. Use its native geometry and unary strip identification from ordinary-low-dimensional-compactification--native-geometry, the SAME chosen broken collar, coherent recoveries, full chords and component representatives. The target is the published positive face building of that very pair. This action proves only parameter tending to zero implies FullConverges.",
        "needs": [
          "collar-coverage--broken-collar",
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--chain-native-convergence",
          "gluing-convergence--stage-coherent-physical-jets",
          "gluing-convergence--trine-coherent-physical-jets",
          "gluing-convergence--stage-coherent-total-energy",
          "gluing-convergence--trine-coherent-total-energy",
          "strip-gluing--stage-coherent-class-addition",
          "strip-gluing--trine-coherent-class-addition"
        ],
        "evidence": "Open. Apply the shared strip-chain/native-convergence bridge to the coherent physical jets, separating shifts, exact total energies and class additions. fullConverges_stripChain_of_stripJet in JainFirst/Unconditional/Extraction/StripChainExtraction.lean and unaryComponentStable_of_markedStripData in JainFirst/Unconditional/Extraction/UnaryStability.lean supply the generic machinery. The remaining application must use the actual native geometry of Q and identify the resulting two-level chain with its designated positiveFaceBuilding. Do not construct a second generic extraction bridge."
      },
      "reason": "The native geometry was previously assumed without an input, and the generic chain bridge should be shared with C."
    },
    {
      "id": "collar-coverage--broken-convergence-escape",
      "verdict": "drop",
      "fields": {},
      "reason": "Unnecessary on the retained route. The reverse parameter implication follows directly from coverage at every prescribed neck bound and injectivity of the SAME collar. Compactification separation is handled by C's interior identity and limit uniqueness."
    },
    {
      "id": "collar-coverage--broken-collar-parameter-limit",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the SAME chosen broken collar and its reciprocal-neck parameter t = 1/R. Coverage is the quantitative coverage obtained from SliceCloseness: for every prescribed lower neck bound, a sequence converging to this face is eventually represented by the same coherent gluing family beyond that bound. The collar is injective on its parameter interval. No extension to the excluded far endpoint is assumed.",
        "needs": [
          "collar-coverage--broken-collar",
          "collar-coverage"
        ],
        "evidence": "Open. stage_stripCover and trine_stripCover_selected in JainFirst/Unconditional/CollarValueUniqueness/Consumer.lean, followed by moduliCover_of_stripCover in JainFirst/Unconditional/Gluing/M1Reduction.lean, provide eventual coverage beyond every prescribed neck bound once the slice-closeness inputs are supplied. For a sequence already in the SAME collar, injectivity identifies its actual neck with the covering neck. Hence its neck tends to infinity and its reciprocal parameter tends to zero. No compact-escape lemma or far-end continuity is used."
      },
      "reason": "This proves the exact converse without the extra endpoint-extension hypothesis or a separate escape action."
    },
    {
      "id": "collar-coverage--disc-collar-full-convergence",
      "verdict": "revise",
      "fields": {
        "assumptions": "Q is the originally selected S or P(s), including the base stage, with the native geometry of ordinary-low-dimensional-compactification--native-geometry. Use the SAME corrected maps, face, retained node and marked-disc representative as the disc collar. Its target is the common building of ordinary-low-dimensional-compactification--disc-face-buildings, with the actual disc mark or its explicitly normalized representative. No new representative, norm or limiting subsequence is selected.",
        "needs": [
          "collar-coverage--disc-collar",
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "collar-coverage--disc-physical-jets",
          "collar-coverage--disc-class-addition",
          "collar-coverage--disc-total-energy",
          "ordinary-low-dimensional-compactification--disc-gauge-clauses",
          "equation-convergence--physical-data",
          "equation-convergence--disc-window-data"
        ],
        "evidence": "Open. Assemble the corrected-map physical jets, the shared domain/landing/node/end gauge clauses, the original root and disc-window equation clauses, the exact total energy and the eventual original class into ParametrizedConverges, hence FullConverges. NativeDiscFacePreglueConvergence.lean supplies C0 convergence of preglues, not this assertion about all derivatives of corrected maps. No correction norm controlling every derivative is assumed; the missing derivative convergence is the separate collar-coverage--disc-physical-jets action."
      },
      "reason": "The draft bundles a genuinely missing analytic convergence theorem with already separately drafted class, energy and gauge obligations."
    },
    {
      "id": "collar-coverage--disc-convergence-escape",
      "verdict": "drop",
      "fields": {},
      "reason": "Unnecessary for the reverse parameter implication after using arbitrarily small-scale coverage and injectivity. Its compactification role is already covered by C's interior identity and limit uniqueness."
    },
    {
      "id": "collar-coverage--disc-collar-parameter-limit",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the SAME chosen disc collar and its recorded scale parameter, or its recorded reparametrization tending to zero exactly when that scale does. Disc coverage is quantitative: for every positive scale bound, a sequence FullConverging to this face is eventually represented by the same coherent correction family below that bound, after the allowed strip translation. The collar is injective in the native quotient. No extension to the far endpoint is assumed.",
        "needs": [
          "collar-coverage--disc-collar",
          "collar-coverage--disc-coverage"
        ],
        "evidence": "Open. Combine collar-coverage--disc-native-convergence, the arbitrary-scale-bound conclusion of collar-coverage--disc-slice-closeness and collar-coverage--disc-value-uniqueness. Each sufficiently late configuration is represented by the SAME gluing family at an arbitrarily small scale. Injectivity identifies this scale with its actual collar parameter. This proves convergence to zero without compact escape or continuity at an excluded endpoint."
      },
      "reason": "The draft's extra far-end continuity is neither supplied nor necessary."
    },
    {
      "id": "collar-coverage--stage-collar-sobolev-realization",
      "verdict": "revise",
      "fields": {
        "statement": "For every originally selected ordinary-stage member P, every member b of its complete broken-pair carrier and every neck R in its chosen collar, construct SobolevRealization for the unary native configuration of the coherent recovery, at exponent 4 and the original positive weight delta below an actual end gap. Use the coefficient-tube frame of the retained restored preglue at the coefficient state corresponding to the coherent correction under literalCoefficientState, and use that tube's stagePlanes. Transport these data to the unary polygon domain and explicitly identify its polygon jet completion with the retained original strip source, tracking the actual source directions, measure, weight, raw jets and norm bounds. The map is the literal coherent recovery.",
        "needs": [
          "collar-coverage--broken-collar",
          "gluing-smoothness--proper-stage-spliced-source-identifications",
          "mixed-regularity--selected-physical-section",
          "mixed-regularity--selected-weight",
          "mixed-regularity--base-stage",
          "strip-gluing--stage-uniform-frames",
          "ordinary-low-dimensional-compactification--native-geometry"
        ],
        "evidence": "Open. SobolevRealization is defined in JainFirst/NativeInterface/V2/Sobolev.lean. The source and state used by the collar consumer are stageTube and literalCoefficientState in JainFirst/Unconditional/CollarValueUniqueness/Consumer.lean. The proper-stage gap and the base-stage gap have different supplied proofs; both must be attached at the original delta. Polygon transport does not by itself identify the raw strip norm with the smooth, end-normalized SobolevData of JainFirst/NativeInterface/Sobolev.lean. Establish that identification and its norm bounds, then the boundary-frame, smoothness and frame-comparability clauses at the actual corrected map. A separately selected section at that map is not automatically the retained correction tube."
      },
      "reason": "Makes the coefficient/native-state distinction and the original-norm attachment explicit, and supplies the base gap and native geometry."
    },
    {
      "id": "collar-coverage--trine-collar-sobolev-realization",
      "verdict": "revise",
      "fields": {
        "statement": "For the originally selected local datum S, every member b of its complete broken-pair carrier and every neck in its chosen collar, construct SobolevRealization for the unary native configuration of the coherent recovery, at exponent 4 and the original positive delta below the retained end gap. Use the frame of the SAME originalPacket tube at the actual correction and the SAME memberPlanes. Transport these data to the unary polygon domain and explicitly identify its polygon jet completion with the original packet source, tracking source directions, measure, weight, raw jets and norm bounds. No local-S datum, packet, rate, cap, representative or correction is reselected.",
        "needs": [
          "collar-coverage--broken-collar",
          "gluing-smoothness--trine-spliced-source-identifications",
          "strip-pregluing--fixed-nonlinear-family",
          "height-orientation-grading--uniform-interval",
          "ordinary-low-dimensional-compactification--native-geometry"
        ],
        "evidence": "Open. Use the original packet tube and its actual frame at the correction, the retained admissible end gap, and SobolevRealization from JainFirst/NativeInterface/V2/Sobolev.lean. Establish the polygon-coordinate and norm identification as well as the realization clauses. The equality of the exponent and delta does not identify source norms. This is separate from the held local-S slice-closeness action."
      },
      "reason": "One realization statement is appropriate, but its source-norm and native-geometry attachment must be explicit."
    },
    {
      "id": "collar-coverage--disc-collar-sobolev-realization",
      "verdict": "revise",
      "fields": {
        "statement": "For every originally selected required pair Q, every minimal-disc face and every parameter in its SAME chosen disc collar, construct SobolevRealization for the literal corrected map at exponent 4 and the original positive delta below an actual end gap. Use the frame and trace planes of the retained completed face-section tube at its correction. The source directions, measure or density, weight and raw jets are those of that SAME completed face-section family; transport them explicitly to the unary polygon domain and establish the identification and norm bounds with its polygon jet completion. This statement does not select a conformal or an unscaled disc completion.",
        "assumptions": "Q is the original S or P(s), including the base stage. The retained completed face sections, the operators inverted by uniform-right-inverse, the coherent corrections and the disc collars must use the same maps, representatives, source and target completions, positive weight and boundary traces. Those completions are to be specified by their construction, not inferred from a proposed scale factor. The second bundle frame in NativeEndGluingAcceptance may be the first frame; that does not change or compare source norm data.",
        "needs": [
          "collar-coverage--disc-collar",
          "face-pregluing--disc-corrections",
          "nonlinear-estimates--disc-face-sections",
          "ordinary-low-dimensional-compactification--native-geometry"
        ],
        "evidence": "Open. SobolevData and CylindricalOnEnds in JainFirst/NativeInterface/Sobolev.lean record source directions, density and weight; SobolevRealization is in JainFirst/NativeInterface/V2/Sobolev.lean. The actual retained completion must be attached to these data, including the end normalization and norm transport. frameJetChange in JainFirst/NativeInterface/V2/Gluing.lean compares bundle frames under ONE source SobolevData. Taking both frames equal gives the identity comparison only after that source realization has been established; it cannot identify conformal and unscaled source norms."
      },
      "reason": "Neutralizes the unresolved norm choice without weakening the requirement to realize the original completion."
    },
    {
      "id": "strip-gluing--broken-end-acceptance",
      "verdict": "revise",
      "fields": {
        "title": "Realize the broken collars in their native class fibres",
        "statement": "For every required pair Q and contributing broken pair b, transport the SAME chosen broken collar through unaryConfigurationModuliHomeomorph to a homeomorphism from its parameter interval onto an open subset of OneDimensionalPolygons in the class of b. At every parameter its native configuration is represented by the literal coherent recovery, and passage back to StripModuli gives exactly the original collar point.",
        "assumptions": "Use the original native geometry of Q and the SAME collar, parameter, coherent recovery and full chords. The class is positiveFace_class of the designated broken face. Any restriction of the collar past a class-addition threshold is made once in the chosen collar construction and shared by every consumer.",
        "needs": [
          "collar-coverage--broken-collar",
          "ordinary-low-dimensional-compactification--native-geometry",
          "strip-gluing--stage-coherent-class-addition",
          "strip-gluing--trine-coherent-class-addition"
        ],
        "evidence": "Open. unaryConfigurationModuliHomeomorph is in JainFirst/NativeInterface/V2/UnaryStripRealizationGeometry.lean; OneDimensionalPolygons is defined in JainFirst/Floer/PolygonGluing.lean. Restrict the unary quotient homeomorphism to the class of the coherent recoveries and retain the interval neighbourhood supplied by the collar. The convergence, coverage, Sobolev and identity-frame clauses of NativeEndGluingAcceptance are supplied separately and are assembled by strip-gluing."
      },
      "reason": "The full acceptance predicate repackages independent obligations already represented elsewhere. The genuinely additional construction is the same-collar transport into its native class fibre."
    },
    {
      "id": "strip-gluing--disc-end-acceptance",
      "verdict": "revise",
      "fields": {
        "title": "Realize the disc collars in their native class fibres",
        "statement": "For every required pair Q and minimal-disc face f, transport the SAME chosen disc collar through unaryConfigurationModuliHomeomorph to a homeomorphism from its parameter interval onto an open subset of OneDimensionalPolygons in stationaryBubbleClass f. At every parameter its native configuration is represented by the literal corrected disc map, and passage back to StripModuli gives exactly the original disc-collar point.",
        "assumptions": "Use the original native geometry, the common face building of ordinary-low-dimensional-compactification--disc-face-buildings and the SAME disc correction family, collar and parameter. The stationary strip contributes zero class. Any restriction past the class-addition threshold belongs to the single chosen collar used throughout.",
        "needs": [
          "collar-coverage--disc-collar",
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "collar-coverage--disc-class-addition"
        ],
        "evidence": "Open. Apply unaryConfigurationModuliHomeomorph from JainFirst/NativeInterface/V2/UnaryStripRealizationGeometry.lean to the actual disc collar and its proved original class. OneDimensionalPolygons in JainFirst/Floer/PolygonGluing.lean records the interval-neighbourhood property. Class information for an uncorrected preglue alone is insufficient. The other NativeEndGluingAcceptance clauses are already separate inputs of strip-gluing."
      },
      "reason": "Avoids a second bundled acceptance record and distinguishes the corrected collar class from the preglue class."
    },
    {
      "id": "face-list--stationary-face-buildings",
      "verdict": "drop",
      "fields": {},
      "reason": "Duplicate of ordinary-low-dimensional-compactification--disc-face-buildings. Use that single assignment, including its independence of domain, node and marked representative, for A/B/C consumers."
    },
    {
      "id": "face-list--breaking-limits",
      "verdict": "revise",
      "fields": {
        "needs": [
          "local-index-gluing--proper-stage",
          "local-index-gluing--base-stage",
          "trace-maslov",
          "mixed-regularity",
          "mixed-regularity--base-stage",
          "mixed-regularity--native-quotient-coverage",
          "mixed-regularity--base-native-quotient-coverage",
          "varying-vertex-data--same-weight-all-strip-onto",
          "native-isolated-index-one--index-one-isolation",
          "ordinary-low-dimensional-compactification--native-geometry",
          "collar-coverage--broken-collar"
        ],
        "evidence": "Open. Proper-stage and base source-minus-chain index identities are supplied by the stated inputs. The local-S identity is not absent: LocalRelativeChainEnergyIndexAt is defined in JainFirst/Pairwise/NativeBaseStageRelativeEnergyMaslov.lean and is retained by exists_selectedCommonCollars in JainFirst/Pairwise/NativeCoherentBrokenCollarInitialSelection.lean. Apply these identities at the original selected weight to the matched levels of the GIVEN FullConverges building. Conservation, regularity and the nonzero translation vector give exactly two index-one levels and their isolated quotient classes. The remaining task is arbitrary-limit exhaustion and identification with the SAME positive face carrier; it is not merely extraction of one convenient subsequence. No universal energy bound strictly below 2pi is assumed."
      },
      "reason": "Keeps arbitrary-limit exhaustion distinct from C's subsequence extraction and corrects the claimed missing local-S index identity."
    },
    {
      "id": "face-list--base-stage-bubble-control",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the original member P, its original positive weight below the retained base-model cap, its realized base product charts and relative indices, and the SAME ordered selected profiles, subsequence and centres. The base limiting energy and integral-class conservation supplied by energy-equality and class-stabilization are inputs, not new constructions of this child. No concentration-shape conclusion is assumed and no new local-S datum, weight or profiles are selected.",
        "needs": [
          "ordered-levels",
          "local-index-gluing--base-stage",
          "mixed-regularity--base-stage",
          "trace-maslov",
          "disc-index",
          "energy-equality",
          "class-stabilization"
        ],
        "evidence": "Open. The retained base product route and retainedProductChoices_index_sub_sum_eq_maslov in JainFirst/Pairwise/NativeBaseStageRelativeRetainedProduct.lean supply the original base index accounting. Combine it with conservation on the SAME selected profiles and the existing sphere/disc index restrictions to obtain the stationary single-level, single-boundary-concentration shape. The proper-stage theorem ordinaryStage_indexTwo_sequence_selected_profiles_critical in JainFirst/Pairwise/NativeSelectedStageChainFredholmConcentration.lean does not itself cover the base. This child owns only the missing base shape and does not duplicate the held base conservation work."
      },
      "reason": "A genuine missing base obligation. C's base disc-limit construction should consume it, while conservation remains with its existing owners."
    },
    {
      "id": "face-list--disc-limits",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the original native geometry and selected data of Q, the SAME profiles and critical disc witnesses used by the proper-stage, local-S or base shape and node results, and the common disc-face assignment of ordinary-low-dimensional-compactification--disc-face-buildings. The assertion concerns the GIVEN FullConverges building. A new extraction with some disc does not identify that building unless the required same-limit identification is proved. Every disc representative is attached at its actual mark, or after the recorded mark normalization.",
        "needs": [
          "ordinary-index-two-bubble-control",
          "ordinary-index-two-bubble-control--critical-shape",
          "face-list--base-stage-bubble-control",
          "ordinary-low-dimensional-compactification--base-disc-limits",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--trine-critical-disc-maslov",
          "capped-weights--proper-stage-node",
          "no-neck--critical-marked-node"
        ],
        "evidence": "Open. The scope-specific shape, disc, Maslov and node results must be applied to, or identified with, the profiles and disc of the GIVEN FullConverges limit. The base witness comes from the fixed product-transfer construction, using face-list--base-stage-bubble-control. Identify the resulting evaluation-fibre element and its common face building; exclude every extra component using the original index and energy accounting. C's existence of an extracted disc limit is complementary to this exhaustion statement, not a substitute for it."
      },
      "reason": "The draft lacked an explicit base disc witness and relied on a duplicate building assignment. It also must not identify an arbitrary limit by silently replacing its witnesses."
    },
    {
      "id": "face-list--face-building-injectivity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Q is the original S or P(s), including the base stage, with the native geometry of ordinary-low-dimensional-compactification--native-geometry. Use the published positiveFaceBuilding of its complete broken-pair carrier and the SINGLE stationary-disc assignment of ordinary-low-dimensional-compactification--disc-face-buildings, including the actual marked representative or its recorded normalization. Equality is in FullBuilding modulo the generated BuildingReparametrizes relation.",
        "needs": [
          "ordinary-low-dimensional-compactification--native-geometry",
          "ordinary-low-dimensional-compactification--disc-face-buildings"
        ]
      },
      "reason": "Structural injectivity of all designated faces is distinct from uniqueness of limits of a sequence. It should remain, with the shared geometry and face assignment."
    },
    {
      "id": "collar-coverage--disc-injectivity",
      "verdict": "revise",
      "fields": {
        "needs": [
          "face-pregluing--disc-coherent-corrections",
          "face-pregluing--disc-phase-slices",
          "collar-coverage--disc-nonstationarity",
          "collar-coverage--disc-recovery-smoothing",
          "face-pregluing--disc-corrections",
          "collar-coverage--disc-physical-jets"
        ]
      },
      "reason": "Cross-cluster A patch: calibration on the recovered disc uses corrected-map derivative convergence, not merely C0 smoothing. The new jet action has no dependency on disc-collar, so this introduces no cycle."
    },
    {
      "id": "ordinary-low-dimensional-compactification--disc-face-buildings",
      "verdict": "revise",
      "fields": {
        "statement": "For every native geometry D with closed branes, label structures J and label Maslov functions mu, whose unary marked data are the explicit strip data of its pair data and whose two relevant label structures are the boundary freezes of A = D.pairData l0 l1, every chord z of A and every f in StationaryBubbleAt D J mu l0 l1 z z determine one point b_f of FullBuilding D J. For every unary domain d', every node q on its boundary arc of the side of f, and every marked representative w of the evaluation-fibre element of f, the two-component data consisting of the stationary strip at z on d' with flag q and the disc map w.map.val with flag w.mark 0, joined at those flags, form a valid parametrized building representing b_f. Equivalently, one may use the normalized disc map zeta maps to w.map.val ((w.mark 0) * zeta) with flag 1. The point b_f is independent of these domain, node and representative choices, realizes f by FaceRealization, and has class stationaryBubbleClass f."
      },
      "reason": "Cross-cluster C patch: an arbitrary MarkedDisc representative is not marked at 1. Attaching its unchanged map at flag 1 can violate node matching. NativeDiscFacePreglueFibre.fibreDisc retains the actual mark."
    },
    {
      "id": "ordinary-low-dimensional-compactification--base-disc-limits",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the original selected member, original weight below the retained base-product cap, retained base product charts and the SAME ordered profiles and conservation witnesses. The base concentration shape is supplied by face-list--base-stage-bubble-control. Transfer the one retained local-S disc witness through the fixed vertex-product construction, preserving its disc, node, body convergence and class; do not independently reselect any of them or invoke a proper-stage theorem at the base.",
        "needs": [
          "ordered-levels",
          "local-index-gluing--base-stage",
          "mixed-regularity--base-stage",
          "energy-equality",
          "class-stabilization",
          "strip-compactness--height-index-one-compactness",
          "ordinary-index-two-bubble-control--critical-shape",
          "ordinary-index-two-bubble-control--critical-disc-witness",
          "no-neck--critical-marked-node",
          "class-stabilization--critical-source-class",
          "ordinary-low-dimensional-compactification--trine-critical-disc-maslov",
          "ordinary-low-dimensional-compactification--trine-critical-body",
          "face-list--base-stage-bubble-control"
        ]
      },
      "reason": "Cross-cluster C patch: keep one base-shape obligation and use it in the chosen product-transfer construction."
    }
  ],
  "accept_all_others": true,
  "parents": [
    {
      "id": "collar-coverage--stage-slice-closeness",
      "add_children": [],
      "needs_add": [
        "collar-coverage--stage-slice-phase-normalization",
        "collar-coverage--stage-slice-preglue-closeness",
        "collar-coverage--stage-slice-coordinates",
        "collar-coverage--stage-slice-equation"
      ],
      "needs_remove": [],
      "parent_note": "The parent assembles phase normalization, whole-strip C0 preglue closeness, recovery in the original weighted coefficient source and the literal restored equation. Set R_m = (q_m - p_m)/2 and a_m = (p_m + q_m)/2; eventually R_m exceeds every prescribed neck bound. Use the published physical-phase pullback identities through literalCoefficientState to obtain membership in the SAME retained slice. The value estimate gives every prescribed continuous-value tolerance. No weighted-norm smallness or replacement source is required.",
      "reason": "Complete after the child corrections. Confinement and reverse traces are genuine intermediate statements already reached through the direct children; no separate uniform-inverse child is needed."
    },
    {
      "id": "collar-coverage--collar-coherence",
      "add_children": [],
      "needs_add": [
        "varying-vertex-data--native-quotient-coverage"
      ],
      "needs_remove": [
        "collar-coverage--broken-collar-separation",
        "collar-coverage--disc-collar-separation",
        "collar-coverage--broken-convergence-escape",
        "collar-coverage--disc-convergence-escape",
        "collar-coverage--disc-collar-full-convergence",
        "collar-coverage--trine-coherent-compact-escape",
        "gluing-convergence--stage-coherent-physical-jets",
        "gluing-convergence--stage-coherent-total-energy"
      ],
      "parent_note": "This action is topological compatibility with the original native quotient atlas. The chosen collars and native quotient charts are homeomorphisms onto open subsets of the SAME quotient, so their overlap transitions are homeomorphisms. Use the proper-stage, base-stage and local-S native quotient coverage inputs. Separation of distinct boundary ends and non-accumulation at interior points belong to the compactification construction using its convergence identity and uniqueness; no smooth transition-map statement is added.",
      "reason": "The proposed two children and seven extra convergence/escape inputs exceed this parent's unchanged contract. Only the missing local-S atlas input should be added."
    },
    {
      "id": "collar-coverage--parameter-full-convergence",
      "add_children": [
        {
          "id": "collar-coverage--disc-physical-jets",
          "title": "Converge corrected disc maps in all physical jets",
          "statement": "For every originally selected required pair Q, every minimal-disc face f with its retained node and marked representative, and every sequence of scales epsilon_m tending to zero in the range of its SAME coherent disc correction family, the literal corrected maps, expressed in the root level gauge and the boundary-window gauges representing that very insertion, satisfy AllChartMapConverges to the stationary root and to that SAME marked disc after its recorded normalization. The convergence holds on every compact subset of each component's building locus, including boundary subsets, in every source and target chart required by AllChartMapConverges. Use one compatible pair of gauges for the two components, with centres approaching the retained node relative to the root and positive disc scales tending to zero.",
          "assumptions": "Q is the original S or P(s), including the base stage, with the native geometry of ordinary-low-dimensional-compactification--native-geometry. Use the completed face sections, corrections, smooth recoveries, original physical equations, C0 smoothing and exact energy of the SAME family. Use the common face building of ordinary-low-dimensional-compactification--disc-face-buildings. The passage from affine insertion coordinates to boundaryWindowGauge must be proved using the shared disc-vertex map clauses; it is not assumed to be a fixed coordinate equality. No new disc, datum, weight, completion, subsequence or correction family is selected. Smallness in a norm controlling every derivative is not an assumption.",
          "needs": [
            "face-pregluing--disc-corrections",
            "collar-coverage--disc-recovery-smoothing",
            "collar-coverage--disc-total-energy",
            "ordinary-low-dimensional-compactification--native-geometry",
            "ordinary-low-dimensional-compactification--disc-face-buildings",
            "ordinary-low-dimensional-compactification--disc-vertex-map-clauses",
            "ordinary-low-dimensional-compactification--trine-equation-passage",
            "equation-convergence",
            "equation-convergence--disc-window-data"
          ],
          "evidence": "Open. AllChartMapConverges is the published physical convergence predicate in JainFirst/NativeInterface/V2/Boundary.lean. physicalMap_tendstoUniformlyOn and the related results in JainFirst/Native/NativeDiscFacePreglueConvergence.lean give C0 preglue convergence. fibreDisc in JainFirst/Native/NativeDiscFacePreglueFibre.lean retains the actual marked representative used by the insertion. The missing assertion is all-chart derivative convergence for the CORRECTED maps at both components, obtained from their original equations, C0 smoothing, energy accounting and the compatible rescaling comparison. It is also needed by disc-collar injectivity and must not depend on the completed collar construction.",
          "files": [
            "JainFirst/NativeInterface/V2/Boundary.lean",
            "JainFirst/Native/NativeDiscFacePreglueConvergence.lean",
            "JainFirst/Native/NativeDiscFacePreglueFibre.lean"
          ],
          "checks": [
            [
              "JainFirst/NativeInterface/V2/Boundary.lean",
              "AllChartMapConverges",
              "Definition of the all-chart map-convergence obligation."
            ],
            [
              "JainFirst/Native/NativeDiscFacePreglueConvergence.lean",
              "physicalMap_tendstoUniformlyOn",
              "Published C0 convergence of the uncorrected physical preglue; not corrected-map jet convergence."
            ],
            [
              "JainFirst/Native/NativeDiscFacePreglueFibre.lean",
              "fibreDisc",
              "The retained attached disc includes its actual marked point."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, section 3, equation (pair-square) and its description of broken-strip and Maslov-two-disc ends; the cited gluing and compactness route.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "collar-coverage--broken-collar-full-convergence",
        "collar-coverage--broken-collar-parameter-limit",
        "collar-coverage--disc-collar-full-convergence",
        "collar-coverage--disc-collar-parameter-limit"
      ],
      "needs_remove": [],
      "parent_note": "This action is the conjunction of the forward and reverse convergence implications for the SAME chosen broken and disc collars. Forward broken convergence uses the shared native chain bridge. Forward disc convergence uses the separate corrected-disc jet theorem, original class and energy, and shared gauge/equation clauses. Both reverse implications use quantitative tail coverage and collar injectivity, without escape actions or far-end extension assumptions.",
      "reason": "The four directions are the correct direct decomposition. Corrected-disc physical jets were missing as an independent shared analytic obligation."
    },
    {
      "id": "collar-coverage--sobolev-frame-realizations",
      "add_children": [],
      "needs_add": [
        "collar-coverage--stage-collar-sobolev-realization",
        "collar-coverage--trine-collar-sobolev-realization",
        "collar-coverage--disc-collar-sobolev-realization"
      ],
      "needs_remove": [],
      "parent_note": "Assemble the three realizations of the actual retained correction sources, maps and frames. Each realization includes the explicit strip-to-polygon source and norm attachment; equality of delta or of bundle frames is insufficient. Once that realization is established, choose the second bundle frame and planes equal to the first: the frame comparison is the identity with constant one. This identity does not compare different source metrics or completions.",
      "reason": "Three realizations are appropriate; the clauses of one SobolevRealization need not become eight nodes. No additional identity-frame action is needed."
    },
    {
      "id": "strip-gluing",
      "add_children": [],
      "needs_add": [
        "strip-gluing--broken-end-acceptance",
        "strip-gluing--disc-end-acceptance",
        "ordinary-low-dimensional-compactification--finite-faces",
        "ordinary-low-dimensional-compactification--boundary-topology"
      ],
      "needs_remove": [
        "strip-compactness"
      ],
      "parent_note": "Assemble the two same-collar transports into native class fibres with the existing coverage, parameter-convergence equivalences, original Sobolev realizations and identity-frame comparison. Together these give the required native end acceptances. Use face-list for arbitrary-limit exhaustion and structural face injectivity, the shared finite-faces theorem for both broken and disc carriers, and the actual boundary topology to identify these ends with boundary points of the chosen compactification, each once.",
      "reason": "After narrowing the children to their genuinely new transport construction, the parent is the acceptance and boundary-identification assembly. Strip finiteness alone is not finiteness of the disc faces."
    },
    {
      "id": "face-list",
      "add_children": [],
      "needs_add": [
        "face-list--breaking-limits",
        "face-list--disc-limits",
        "face-list--face-building-injectivity",
        "ordinary-low-dimensional-compactification--disc-face-buildings"
      ],
      "needs_remove": [
        "face-list--stationary-face-buildings"
      ],
      "parent_note": "Use the published positive-face construction and the SINGLE shared stationary-disc assignment. The two exhaustion children classify the GIVEN FullConverges limits, with the base shape supplied by face-list--base-stage-bubble-control and the base disc witness by the fixed product-transfer construction. Structural injectivity distinguishes all designated boundary faces. Retain the existing compactification input for the statement about actual boundary faces; do not make the exhaustion children depend on that aggregate.",
      "reason": "Complete with the shared building construction and base-witness dependency. Extraction, arbitrary-limit exhaustion and structural injectivity are distinct obligations."
    }
  ],
  "doubts": [
    {
      "cluster": "A",
      "doubt": "General scope",
      "decision": "Keep one disc-family statement over S and all P(s), including the base, while the actual published construction is shared. Different proofs of end-gap or index inputs do not alone justify duplicating the family. Do not pre-emptively create stage/trine copies."
    },
    {
      "cluster": "A",
      "doubt": "Fixed node versus node-uniform inverse",
      "decision": "A chosen collar may fix its node once modulo translation. This does not remove the unchanged node-uniform contract of the held uniform-right-inverse action. Translation is not an isometry of the globally centred exponential norm; any transport of its estimates must be proved in the actual retained norms."
    },
    {
      "cluster": "A",
      "doubt": "Conformal versus unscaled completion",
      "decision": "Stay neutral. Use this common wording: 'Construct and retain one completed face-section family F_{a,s0,epsilon}: X_{a,s0,epsilon} -> Y_{a,s0,epsilon}, with explicitly specified source directions, measure, original positive end weight, trace planes, value reader and framed original physical residual. These are the SAME completed operators whose centre derivatives are inverted by uniform-right-inverse. Every subsequent estimate is in these actual norms, with exactly its stated node/scale uniformity. This record selects neither a conformal nor an unscaled completion.' Apply it to nonlinear-estimates--disc-face-sections; remove the prescribed a_epsilon source-frame formulas from --disc-uniform-frames and --disc-physical-coefficients unless they are supplied by that retained construction; replace 'conformal weighted W^{1,4}' by the actual X norm in --disc-value-control and 'conformal weighted L4' by the actual Y norm in face-pregluing--disc-centre-residual and --disc-slice-inverse. In --disc-scale-continuous-frames and --disc-source-identifications, use the actual retained source directions and norm data. --disc-equation-continuity, --disc-phase-slices and --disc-coherent-corrections must refer to that same family. Preserve their quantitative conclusions. The raw derivative blow-up proves neither the impossibility of every unscaled estimate nor equivalence with a conformal completion."
    },
    {
      "cluster": "A",
      "doubt": "Nonlinear estimates (a–c)",
      "decision": "(a) An unproved extension of the StripW1p/StripLp nonlinear or absorption engine is mathematical work, not assembly. The parent cannot be declared an assembly until the actual retained family satisfies a published engine's hypotheses or the required new estimate is separately recorded. (b) Universal estimates over explicitly bounded frame data are acceptable, but every later selection must retain those very data and bounds. (c) The centre derivatives must be exactly the held inverse lane's operators. Record the required alignment; do not edit the held action or silently switch to its candidate preglue."
    },
    {
      "cluster": "A",
      "doubt": "Disc phases and preglue index (corrections a–b)",
      "decision": "Two gluing directions are appropriate, but scale-independent tests normalized against the raw node derivative are not fixed by the manuscript or published objects. Use: 'Construct physical phases whose linear pullbacks define a closed codimension-two slice in the retained source; normalize on the two gluing directions with their explicitly retained scaling, and prove dual-norm continuity under the retained source identifications.' Do not require scale-independent covectors. The sliced-inverse obligation must establish the actual kernel/complement certificate for the preglue operator. The index of genuine smoothings does not supply that certificate."
    },
    {
      "cluster": "A",
      "doubt": "Corrections (c–d)",
      "decision": "Keep continuous geometric frames, completed source identifications and equation continuity separate when each requires its stated theorem; a formula for frames alone does not establish the latter two. Smooth recovery, the original physical equation and finite original energy are independent conclusions and can remain separate. Do not add intermediate Newton iterations or pointwise corrections already subsumed by the coherent family."
    },
    {
      "cluster": "A",
      "doubt": "Disc collar (a–b)",
      "decision": "Keep class addition, recovered index and nonstationarity as separate properties with their actual consumers, even when some proofs are short. C0 recovery-smoothing is not all-jet convergence. Use the new collar-coverage--disc-physical-jets action for the derivative information needed by disc injectivity and B's forward FullConverges statement."
    },
    {
      "cluster": "A",
      "doubt": "Disc coverage engines",
      "decision": "The value-uniqueness estimate must be proved for the exact retained completion. A StripW1p theorem does not automatically apply to a conformal completion. Preserve the arbitrary scale bound in disc-slice-closeness: it is what proves B's reverse parameter implication. Do not replace continuous-value smallness by unproved smallness in a weighted source norm."
    },
    {
      "cluster": "A",
      "doubt": "Boundary weight (a–e)",
      "decision": "(a) Treat pair-square--disc-boundary-weight as held by the explicit cbf0f claim; do not apply the proposed arrow while the conflicting coordination entry remains. (b) Keep the chosen limiting-class route; do not add a parallel gluing-weight route. (c) Consume the held base class-conservation action rather than creating a shadow child. (d) Coverage of every required S limit must be checked at the original cap and SAME critical witness; a theorem for another selected witness is insufficient. (e) The assertion about actual boundary points also requires the boundary-to-face identification from B/C when the owner completes that action."
    },
    {
      "cluster": "B",
      "doubt": "Stage slice (a–e)",
      "decision": "(a) Keep reverse traces as a tube property and the local inverse inside coordinate recovery. (b) Keep confinement scoped to P(s); do not duplicate or widen the held S lane now. (c) Remove ordered-levels when used only to locate stageNondegenerate. (d) Use the published original-packet base end-jet lemma without treating base quotient coverage as its mathematical prerequisite. (e) Keep stageTube, stagePlanes, the offset equation stageSec and the literalCoefficientState pullbacks; use R=(q-p)/2 and a=(p+q)/2 with the published signs."
    },
    {
      "cluster": "B",
      "doubt": "Coherence (a–c)",
      "decision": "(a) The required compatibility is topological, not smooth. (b) General limit uniqueness and the topology assembly in C supply boundary separation; drop both special separation children. (c) Do not create an ordinary-stage compact-escape action for symmetry with an already published local-S proof."
    },
    {
      "cluster": "B",
      "doubt": "Parameter convergence (a–c)",
      "decision": "(a) Share A's smoothing, class and energy results, but add corrected-disc all-jet convergence separately. (b) Make C's native-geometry construction an explicit input. (c) Remove far-end extension assumptions: arbitrary-tail coverage and injectivity prove the reverse directions directly."
    },
    {
      "cluster": "B",
      "doubt": "Sobolev realizations (a–c)",
      "decision": "(a) One realization of one retained map/source/frame is a suitable self-contained statement; its eight defining clauses need not become eight nodes. (b) Keep stages together but explicitly supply the base gap as well as proper-stage gaps. Include the actual completion/norm transport, not just equality of delta. (c) The S realization is separate from the held S slice-closeness lane."
    },
    {
      "cluster": "B",
      "doubt": "End acceptance (a–b)",
      "decision": "(a) Narrow the two children to same-collar transports into native class fibres; assemble the full acceptance predicate at the unchanged parent. (b) Keep face-building injectivity under face-list. No second multiplicity or identity-frame action is needed."
    },
    {
      "cluster": "B",
      "doubt": "Face list (a–d)",
      "decision": "(a) Use C's single disc-building assignment; retain B's arbitrary-limit exhaustion and structural injectivity. (b) The local-S relative chain identity already exists and is retained by the original common-collar selection. (c) Keep base shape separate from the held conservation work and make C's base disc transfer consume it. (d) Retain the parent's compactification arrow, but avoid putting that aggregate upstream of its exhaustion children."
    },
    {
      "cluster": "C",
      "doubt": "D1 compact space versus sequential extraction",
      "decision": "The unchanged first parent asserts an actual compact space and cannot be reinterpreted as sequential extraction alone. Its assembly must include the topology construction and its lower-level inputs: the chosen collars, coverage, parameter-convergence identity, interior convergence identity, uniqueness, finite faces and the required interior topology. Put those inputs upstream of that parent without an arrow to the boundary-topology aggregate. The second parent proves the one-manifold-with-boundary property of the SAME topology. Do not solve the dependency problem by weakening either parent."
    },
    {
      "cluster": "C",
      "doubt": "D2 native geometry",
      "decision": "A two-label encoding is acceptable as an implementation of the original pair, not as a new independent geometric selection. Require explicit agreement with the original pair datum, frozen structures, full chords, native classes, Maslov functions and downstream weights. The agreement between mixedStageDiscMaslov and the first-disc native Maslov accounting must be proved or cited, not described as definitional without verification."
    },
    {
      "cluster": "C",
      "doubt": "D3 base product route",
      "decision": "Keep the fixed vertex-product route. Use B's base shape once, then make base-disc-limits the transfer of the SAME local-S disc witness and its body, node and class data through that product. Do not substitute proper-stage theorems at the base. Consume the existing held energy/class-conservation actions; no second extraction or conservation lane is needed."
    },
    {
      "cluster": "C",
      "doubt": "D4 proper-stage uses of broad Open inputs",
      "decision": "The proper-stage conservation theorems may be cited with their exact scope, even while the umbrella actions remain Open for the base. Do not manufacture duplicate mathematical actions merely to improve status propagation. A child retaining an Open input cannot be marked Formalized under the project rule; status restructuring requires the conservation owners' separate review."
    },
    {
      "cluster": "C",
      "doubt": "D5 local-S caps, energy and witness",
      "decision": "Do not assert that every index-two S strip has energy strictly below 2pi. Use the selected-profile chain theorem for the concentration-free case; the critical case is separate. Verify every before-datum cap at the original selected delta. The critical disc, Maslov computation and body convergence must use the retained witness; an existential theorem selecting another witness does not suffice. The relevant published support includes exists_trineHeight_family_uniform_selected_indexTwo_chain and physicalFirstBubble_compact_body."
    },
    {
      "cluster": "C",
      "doubt": "D6 local-S equation passage",
      "decision": "Keep trine-equation-passage. The member-only equation-convergence action does not state it. If the proof uses the base product estimate, explicitly establish its restriction to the original S factor and retain the same small-energy threshold and limits."
    },
    {
      "cluster": "C",
      "doubt": "D7 disc rescaling coordinates",
      "decision": "The affine strip rescaling and boundaryWindowGauge are not definitionally the same. Prove the smooth coordinate comparison and the resulting normalization of the SAME disc. Replace any unsupported premise that a fixed automorphism makes them equal by the actual convergence assertion. If other gauges are used, prove their TimeCollapses clause. Attach arbitrary representatives at w.mark 0, or rotate their maps before using flag 1."
    },
    {
      "cluster": "C",
      "doubt": "D8 map clauses versus gauge clauses",
      "decision": "Keep them separate. All-chart analytic convergence and pure domain/landing/node/end geometry are different statements and have different inputs. B's corrected-disc jets should consume the shared analytic and gauge infrastructure."
    },
    {
      "cluster": "C",
      "doubt": "D9 overlaps with A and B",
      "decision": "Keep only C's canonical disc-building assignment. Drop B's escape and collar-separation children. Keep structural face injectivity distinct from sequence-limit uniqueness, and arbitrary-limit exhaustion distinct from subsequence extraction. A's native-to-strip disc convergence is the reverse bridge, not a duplicate of B's forward gluing convergence."
    },
    {
      "cluster": "C",
      "doubt": "D10 finite face fibres",
      "decision": "Finiteness of round evaluation fibres is needed; equality or cancellation of their weighted potentials is not. Cite lowerFibre_finite and upperFibre_finite from GraphOrdinaryDiscPotential.lean and the relevant disc-fibre inputs. Do not require pair-square--same-family-potential-cancellation solely because those instances occur in its sources."
    },
    {
      "cluster": "C",
      "doubt": "D11 reparametrization identities",
      "decision": "The one-level/interior and two-level/positive-face identities can remain in the assembly when they are explicit identifications of the same selected components. They must be proved using the published reparametrization relation; arbitrary representatives are not definitionally equal."
    },
    {
      "cluster": "C",
      "doubt": "D12 interior interval charts",
      "decision": "Keep the attachment of index-two fibres to actual interval charts as a real obligation. At the base and S, use the original realized regular charts and retained index identities; the word 'realized' alone is insufficient. The local-S relative chain identity is already retained by the original selection, so do not list its mathematical construction as newly missing."
    },
    {
      "cluster": "C",
      "doubt": "D13 nondegenerate ends",
      "decision": "Use the original proper-stage gaps, base gap and local-S end models. Do not add ordered-levels merely because stageNondegenerate is located in its source directory."
    },
    {
      "cluster": "C",
      "doubt": "D14–D15 manuscript scope and stale evidence",
      "decision": "Uniqueness, finite faces and compatibility with the original interior topology are legitimate prerequisites of the manuscript's compactification, despite its abbreviated exposition. They do not authorize a new norm or selection. Correct the stale description of base native quotient coverage as Open in evidence metadata, without changing unrelated statuses."
    },
    {
      "cluster": "D",
      "doubt": "Endpoint E1 and H_tau reuse",
      "decision": "Share end-window passage only where the actual translated data equal the selected autonomous endpoint on every fixed compact window eventually. For H_tau this is a condition relative to its moving windows, not merely that a centre tends to infinity. Preserve the selected endpoint datum and full chord carrier."
    },
    {
      "cluster": "D",
      "doubt": "D1 seed endpoints and endpoint compactification input",
      "decision": "Scope required counted problems to the originally selected continuation/comparison problems used by the manuscript proof. Do not include unused seed constructors merely because they are available APIs, or claim their regularity from end-blocks. If a seed problem is actually used, its end regularity is a real missing premise. The endpoint-compactness action needs rigid endpoint fibres, not ordinary index-two compactification solely by analogy; prune that arrow if it has no other stated use."
    },
    {
      "cluster": "D",
      "doubt": "Z1/Z2/Z7/Z8",
      "decision": "Fixed-K passage and uniform H_tau passage are different assertions; do not duplicate their common autonomous-end extraction. Moving-label conservation must consume the shared moving-track class transport. Check actual-index-attachment for every required compact and moving K, as well as H, rather than assuming that a record's notation includes an unstated scope."
    },
    {
      "cluster": "D",
      "doubt": "D15 and D10 compactification contract",
      "decision": "A compactification whose boundary consists exactly of allowed breakings needs topology and realization of those ends, not only an attached set and an extraction theorem. Separate upstream extraction from the topology/gluing assembly to remove the apparent cycle; keep the parent's original meaning. A strip-level continuation topology is appropriate if its convergence, uniqueness and original interior topology are proved. Do not add the polygon NativeEndGluingAcceptance interface merely by analogy."
    },
    {
      "cluster": "D",
      "doubt": "D3 and D4 inverse scope and weight",
      "decision": "Keep one sliced-inverse statement for the common retained continuation object with scope-specific endpoint inputs; no stage/base/cylindrical split is needed solely because the endpoint proofs differ. In breaking-uniform-frames, breaking-preglue-error and breaking-nonlinear-remainder use: 'All norms, measures, weights and source directions are those of the SAME retained continuation-section family from continuation-analysis--sections, with the original common delta; their position relative to the fixed continuation coordinate and the moving end level is explicitly part of that family.' Do not silently import an ordinary neck-centred weight."
    },
    {
      "cluster": "D",
      "doubt": "D5–D7 recovery, energy and index",
      "decision": "Keep smooth recovery, original equation and finite energy as independent properties. Keep the chosen class-addition/curvature argument for energy convergence; do not add a second neck-energy route. Recovering index one from the sliced inverse is valid only after identifying the actual recovered operator with that chart and proving index invariance. Exact energy addition is not valid for a general continuation equation."
    },
    {
      "cluster": "D",
      "doubt": "Finite common carrier",
      "decision": "A common coherent selection is appropriate for the finite carrier of the finitely many required problems. Supply continuation count finiteness and endpoint-fibre finiteness first. Do not assert one finite carrier over arbitrary continuation data."
    },
    {
      "cluster": "D",
      "doubt": "D11 H_tau class addition",
      "decision": "Keep one owner, capped-weights--continuation-parameter-class-addition, and extend its statement to identity, composition AND interior end-breaking recoveries. Replace its dependency on the whole parameter-gluing parent by the actual identity/composition/end-breaking correction and recovery inputs needed for the class computation. E must not create another class-addition theorem for the same maps."
    },
    {
      "cluster": "D",
      "doubt": "D12 moving-track labels",
      "decision": "Require an explicit relative-class relabelling into the manuscript's common lower label C times P', including the full-dart inclusion when ambient spaces differ. Preserve the actual moving Lagrangian boundary condition and equation. Do not state that this relabelling turns the map into a solution of a new constant-Lagrangian-boundary problem: the common class label is not that replacement boundary condition. Extend this same transport to the held H_tau family."
    },
    {
      "cluster": "D",
      "doubt": "D2 common-image and moving chain maps",
      "decision": "Use the chosen selected common-image endpoint, not a seed incoming datum. The compact independent-weighted-map parent does not establish the moving comparison chain maps. E's comparison-chain-maps should consume D's continuation-fibre-topology and continuation-class-local-constancy, with the cylindrical weight identification."
    },
    {
      "cluster": "D",
      "doubt": "D16 held actions",
      "decision": "Dependencies on held actions are permitted; changing their scope, selected data or decomposition is not. Candidate-family declarations may be cited as support but do not establish that the held selected-family contract has been accepted."
    },
    {
      "cluster": "E",
      "doubt": "R1–R3 parameter regularity",
      "decision": "At tau=0 use one-sided parameter charts, or prove a smooth extension and then restrict it; do not assume negative-neck zeros are part of the original moduli. Transfer identity-face regularity between the actual weights by a proved operator/weight transport, not by calling both weights admissible. Use the held two-sided parameter c in Lambda times Lambda for translatedData; do not silently substitute the one-sided candidate."
    },
    {
      "cluster": "E",
      "doubt": "C1 confinement",
      "decision": "Retain the actual confinement application unless the held parameter-data contract explicitly includes it for the selected family. The published translatedData_uniform_confinement is supporting evidence; it does not by itself identify a candidate with the selected H. Do not create a second proof of an already included contract."
    },
    {
      "cluster": "E",
      "doubt": "C2–C3 finiteness and index strata",
      "decision": "Keep homotopy-count-finiteness as a separate conclusion used by the count and weighted-boundary consumers. Keep index-minus-one single-level compactness distinct from index-zero boundary classification; these are different moduli and conclusions despite sharing index-accounting inputs."
    },
    {
      "cluster": "E",
      "doubt": "C4 moving labels",
      "decision": "Use the same extended capped-weights--continuation-moving-track-labels action for parameter-limit-classes and parameter-weight-constancy. Do not construct a second common label or a different class transport for H_tau."
    },
    {
      "cluster": "E",
      "doubt": "G1 placement of interior end-breaking gluing",
      "decision": "Read the unchanged identity/composition parent literally. Remove end-breaking-collar and end-breaking-coverage from its direct additions; attach those two children, and hence their existing ancestors, to continuation-homotopies--weighted-boundary. They are necessary for d h + h d and its boundary topology, but are not prerequisites of constructing the identity/composition collars. No new parent is needed merely to preserve the drafting hierarchy."
    },
    {
      "cluster": "E",
      "doubt": "G2–G3 class and energy",
      "decision": "Extend D's single H_tau class-addition statement to the interior end breakings and point it to the actual recovery children. Keep the gluing energy statements as convergence, not exact equality; the continuation curvature contribution varies with the recovered map."
    },
    {
      "cluster": "E",
      "doubt": "G4–G5 convergence interface and chart joints",
      "decision": "Keep the chosen strip-level convergence interface and prove its topology/uniqueness obligations; do not import NativeFullConverges solely because the ordinary programme uses it. Keep geometric frame continuity, completed source identifications and equation continuity when each has actual content. For end breaking, the latter two must work jointly in neck R and the unknown parameter tau near tau0, so that the derivative on the slice times R is defined. A construction only at fixed tau0 is insufficient."
    },
    {
      "cluster": "E",
      "doubt": "G6–G7 identity and end conventions",
      "decision": "Keep the identity IFT collar separate from the identity fibre/unit-weight calculation. One end-breaking statement can cover both ends with their correct shifts and labels. Correct end-breaking-collar to use (N_e,infinity] with finite-neck image (N_e,infinity) open; the proposed closed interval [N_e,infinity] does not give an open interior image at its finite endpoint."
    },
    {
      "cluster": "E",
      "doubt": "W1–W2 boundary assembly",
      "decision": "Keep boundary topology and weighted parity under weighted-boundary, consuming all three kinds of collars. As in D, this does not license weakening an upstream parent's explicit compactification statement: separate extraction from the actual topology dependency without a cycle. The identity fibre and unit weight may remain one identity-contribution statement because they are used together."
    },
    {
      "cluster": "E",
      "doubt": "T1–T3 comparison and weights",
      "decision": "Make comparison-chain-maps consume D's shared continuation topology and class-local-constancy children. The compact independent-weighted-map belongs to identify-end-complexes unless a concrete use in identify-triangular-complex is shown. Define and identify the cylindrical continuation weight using the existing continuation-weight, lower-cylinder-weight and trace-character constructions; do not identify it with stageContinuationWeight by name or make its definition depend on the existence of the counts."
    },
    {
      "cluster": "E",
      "doubt": "Required round trip and held family",
      "decision": "One round trip based at the triangular complex suffices for the chosen ChainRetract route; do not add an unused second programme. Proper stages here include the empty stage when the distinguished edge is absent. Preserve the held two-parameter translated family, its actual relativeScale and moving windows; do not assume disjoint finite-parameter windows or replace the full relativeScale by its large-parameter formula."
    }
  ],
  "prohibitions": [
    "Do not change the six B parents' ids, titles, statements or statuses. All new or revised child obligations remain Open until independently accepted.",
    "Do not split or edit the held trine-slice-closeness, native-strip-convergence, uniform-right-inverse, base conservation or parameter-family lanes. Treat the explicit cbf0f disc-boundary-weight claim as active until its coordination conflict is resolved.",
    "Do not publish the conformal disc norm as settled, substitute the unscaled candidate as settled, or infer uniform equivalence from positivity of a scale factor at each fixed scale.",
    "Do not infer that every unscaled nonlinear estimate is impossible merely from the raw derivative of discCoordinate blowing up.",
    "Do not substitute a different preglue, marked-disc representative, correction family, source completion, selected datum, weight, cap, profiles or critical witness without the required explicit identification.",
    "Do not attach an arbitrary unchanged marked-disc map at flag 1. Use its actual mark or explicitly normalize the map.",
    "Do not infer weighted-source smallness or derivative smallness from whole-strip C0 closeness. Membership, continuous-value control and derivative convergence are separate claims.",
    "Do not let the identity bundle-frame comparison stand in for source metric, weight, measure or completion transport.",
    "Do not reinstate the dropped separation or escape actions merely for symmetry with historical programmes. Preserve their source material outside the active proof graph.",
    "Do not replace an actual compact-space or boundary-topology contract by sequential extraction, an attached boundary set or an unproved convergence topology.",
    "Do not assume a universal strict energy bound below 2pi for the local-S index-two case, or use a before-datum theorem after silently shrinking the original selected weight.",
    "Do not turn moving-track class relabelling into an invented constant-Lagrangian-boundary problem, add unused seed continuation problems, or copy ordinary two-phase and exact-energy clauses into continuation gluing.",
    "Do not count existing declarations, resolved references, successful builds or compiler receipts as mathematical acceptance of the revised statements."
  ]
}
```


---

## Consult 025C — reply of GPT Astra 6

Source: `research/agents/weight_actions/blueprintsplit/consult-025C-reply.md`

Cluster C needs revision before publication. Against `main` at `94e1e10c756196b90885a378b4a63f79aa4fbd12`, three proposed C children duplicate published results; the base-stage conservation assumptions are stale. C retains thirteen draft children and gains one explicit attachment of the compactness caps to the common initial selection.

Both C parents must retain their original contracts: the first constructs the compact topology, and the second supplies the manifold-with-boundary structure on that same space. Sequential extraction alone does not satisfy the first parent.

Across clusters: A must remain neutral about the completed norm and representative; B and C must share one stationary-disc building construction; corrected disc-family jets need their own statement; D and E must share the moving-label and homotopy class-addition obligations. The large continuation programmes are not excessive merely because of their counts, but their scope, weights and parent placement need the corrections described below.

`accept_all_others` applies only to the remaining **cluster C** children. Entries concerning other clusters are explicit shared-interface corrections, not blanket acceptance of those clusters. Parent additions/removals are deltas to the proposed decomposition. Dependency checks found no unresolved ids or cycles after these corrections. No files were changed and no Lean was written or built.

```json
{
  "children": [
    {
      "id": "ordinary-low-dimensional-compactification--native-geometry",
      "verdict": "revise",
      "fields": {
        "title": "Identify retained strips with native unary configurations",
        "statement": "For each required retained pair Q, construct a native unary realization D_Q with designated boundary labels whose pair datum is literally Q, whose unary marked data are the explicit strip data of their pair data (UnaryMarkedStripData), and whose label structures and Maslov functions are the actual frozen boundary structures and native determinant Maslov functions of Q; the resulting unaryConfigurationModuliHomeomorph identifies its native unary moduli with the original translation quotient of Q, preserving the original map, energy and integral class under the explicit boundary-label inclusion.",
        "assumptions": "Q is the same local datum S or stage P(s), including the empty stage, retained by the common initial selection and every downstream consumer. No cardinality of the auxiliary label type, choice of unused ordered-pair data, higher-arity perturbation, or parity is prescribed. If auxiliary data are needed to inhabit FloerGeometry, they have no mathematical obligation beyond the required unary realization. The same realization is used for extraction, collars, face buildings and counts; changes of label carrier require explicit class transport. Boundary Maslov compatibility is with the literal functions already published, not a separately calibrated index.",
        "evidence": "Open. FloerGeometry is defined in JainFirst/Floer/GeometricCounts.lean; UnaryMarkedStripData and unaryComponentStable_of_markedStripData are in JainFirst/Unconditional/Extraction/UnaryStability.lean, and unaryConfigurationModuliHomeomorph is in JainFirst/NativeInterface/V2/UnaryStripRealizationGeometry.lean. The remaining obligation is their common attachment to the exact retained Q and its labelled classes. In JainFirst/Pairwise/NativeSelectedStageBubbleClasses.lean, nativeSelectedStageBoundaryMaslov is definitionally mixedStageDiscMaslov G φ none on the lower side and mixedStageDiscMaslov G φ (some s) on the upper side. That identification is not a new Maslov theorem."
      },
      "reason": "A separate two-label geometry with arbitrary unused data is an implementation choice, not a manuscript obligation. Require the exact unary bridge and its consumer compatibility."
    },
    {
      "id": "ordinary-low-dimensional-compactification--disc-face-buildings",
      "verdict": "revise",
      "fields": {
        "title": "Realize each minimal-disc face as one native building",
        "statement": "For each required Q with its retained native realization D_Q and actual frozen structures and native Maslov functions, every stationary-bubble face f determines one FullBuilding b_f: for every unary root domain d and every nonpuncture boundary point q on the side of f, fill the stationary strip at its chord on d and attach a representative of f whose sole boundary mark has been normalized to 1, using node flags (q,1). These data form a valid parametrized building representing b_f, independent of d, q and the normalized representative; b_f realizes f and has class stationaryBubbleClass f.",
        "assumptions": "Use the same D_Q as ordinary-low-dimensional-compactification--native-geometry, including the base stage. The disc is an actual native determinant-Maslov-two disc on a required boundary brane, hence nonconstant; an arbitrary function μ : DiscClass → ℤ is not allowed. An unnormalized marked representative must be attached at its actual mark, or normalized together with the map. Independence is equality in the published FullBuilding quotient, including the map, perturbation, labels, flags and class.",
        "needs": [
          "ordinary-low-dimensional-compactification--native-geometry",
          "round-minimal-disc-charts",
          "ordinary-stage-data--round-boundary-data",
          "varying-vertex-data--round-time-boundary"
        ],
        "evidence": "Open. FullBuildingData.Valid, BuildingReparametrizes and FaceRealization are in JainFirst/NativeInterface/V2/Boundary.lean; StationaryBubbleAt and stationaryBubbleClass are in JainFirst/Floer/V2/Bubbling.lean. MarkedDisc in JainFirst/Floer/Disc.lean has a variable mark, so membership in its evaluation fibre does not imply evaluation at 1. finite_main_automorphisms_of_mark in JainFirst/Unconditional/Extraction/ComponentStability.lean supplies root stability. The required round-disc classification supplies nonconstancy. Still needed are the normalized stationary-disc realization and its independence under actual geometric reparametrization."
      },
      "reason": "Fix the false quantification over all marked representatives with node flag 1, exclude arbitrary Maslov functions, and use one shared construction for B and C."
    },
    {
      "id": "ordinary-low-dimensional-compactification--disc-vertex-map-clauses",
      "verdict": "revise",
      "fields": {
        "statement": "For a required Q, a sequence u_m in its retained native unary geometry, real shifts c_m, and a retained PhysicalFirstBubbleWitness w for the associated shifted strips whose component is the disc d on side t0, let k_n = w.sub n, sigma_n = c_(k_n) + Re(w.center n), and epsilon_n = pi * w.scale n. Along u_(k_n), the gauges boundaryWindowGauge(domain(u_(k_n)), sigma_n, 2*t0-1, epsilon_n) give the map and smooth clauses of ParametrizedConverges at a disc vertex carrying this same d with node flag 1, on its building loci.",
        "assumptions": "The witness source is exactly m ↦ strip(u_m).longitudinalShift(c_m); any earlier selected subsequence has already been included in u_m. Keep w.sub, w.center, w.scale and d unchanged. Proper and base stage witnesses are the same SelectedDiscAlternative retained by energy-equality and class-stabilization; the local-S witness is the one of ordinary-index-two-bubble-control--critical-disc-witness. The Cayley readout is the published (z-i)/(z+i), and the upper side uses the published minus sign. No extra disc automorphism or new subsequence is selected.",
        "evidence": "Open. PhysicalFirstBubbleWitness.chart_jets and PhysicalFirstBubbleComponent.chart are in JainFirst/HamiltonianFirstBubbleData.lean. boundaryWindowGauge is in JainFirst/Unconditional/DiscWindowData/Interfaces.lean, and the strip exponential and level gauges are in JainFirst/Unconditional/Extraction/StripGauge.lean. With stripExp(s,t) = -exp(-pi*(s+i*t)), the inverse exponential has derivative +1/pi at the lower centre -1 and -1/pi at the upper centre 1; the normalization above compares the window with the same affine witness rescaling with limiting coordinate change the identity. Prove convergence of this change with all derivatives on compact half-plane sets, then apply the published jet-precomposition machinery. The TimeCollapses result already applies to these positive window scales."
      },
      "reason": "Resolve the gauge-choice doubt explicitly. The proposed arbitrary automorphism is unnecessary and could detach the retained marked disc."
    },
    {
      "id": "ordinary-low-dimensional-compactification--trine-equation-passage",
      "verdict": "revise",
      "fields": {
        "statement": "For the retained local datum S there is eta > 0 such that, for every fixed-ended strip sequence, every sequence of translations and every finite exceptional set Z, WindowEnergySmall eta on the translated sequence implies that every retained locally uniform limit off Z is a PrincipalLimit of that same sequence: it has the original equation and boundary conditions and all its chart derivatives converge locally uniformly off Z.",
        "assumptions": "Use the original S and weight from the common initial selection. This is the upgrade of a supplied limit on the same sequence; the selected-family producer already supplies the limit, so no additional extraction or independently selected subsequence is part of this action.",
        "needs": [
          "varying-vertex-data"
        ],
        "evidence": "Open. PrincipalLimit and WindowEnergySmall are defined in JainFirst/Unconditional/EquationPassage/Interfaces.lean and equationPassageAt_of_smallEnergy is in JainFirst/Unconditional/EquationPassage/Upgrade.lean. The local estimate is already available as trineHeight_smallEnergy_complex_derivative in JainFirst/Pairwise/TrineHeightCriticalClassMeanValue.lean. The remaining fit is the principal-limit upgrade for the retained trine datum and original boundary branes; deriving a new small-energy theorem by embedding S in a graph base product is unnecessary."
      },
      "reason": "Existence and upgrade were independently bundled. Only the upgrade is needed after the retained selected-family extraction, and the local small-energy estimate exists."
    },
    {
      "id": "ordinary-low-dimensional-compactification--stage-index-two-breaking",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the same selected regular member P, retained weight, ordered profiles, centres and source subsequence. In the bubble-free branch the conservation construction retains that subsequence (its further restriction is id). Consume the proved proper-stage conclusions of energy-equality and class-stabilization. The conclusion concerns precisely these profiles, with the original full chords and actual retained derivative indices.",
        "evidence": "Open. orderedSelectedProfiles is published in JainFirst/Unconditional/OrderedLevels/Main.lean. The matching, relative-chain index, no-bubble energy/class conservation and index-one isolation cited in the draft are available. Moreover energy-equality and class-stabilization are Formalized on the reviewed main, including the base stage; they are not blockers. The remaining statement is their index-two strip-level assembly on the retained profiles, followed by ordinary-low-dimensional-compactification--chain-native-convergence for native readback."
      },
      "reason": "Correct stale dependency status without inventing narrower conservation tasks."
    },
    {
      "id": "ordinary-low-dimensional-compactification--trine-index-two-breaking",
      "verdict": "revise",
      "fields": {
        "statement": "For the local trine datum S = F(aL) at the weight δ of its original local packet, all chords x, y of S and every sequence u_m of nonstationary strips of S from x to y with certified full native index two at δ (TrineSpatialSectionHasIndex with certified tails): if the selected profiles of its retained selected family all have empty concentration sets, then there are one or two levels and, along that same subsequence, the strips converge without bubbles (StripConvergesWithoutBubbles) to the broken strip whose levels are those filled profile strips; with one level that level has certified full native index two, and with two levels each has certified index one and is isolated in the native translation quotient.",
        "assumptions": "Use S, its original packet and delta from ordinary-low-dimensional-compactification--trine-compactness-selection. Keep the one selected family's subsequence, centres and profile strips; its energy bound follows from the same-end fixed-index energy law. No energy bound below 2*pi is assumed. The one-level and two-level indices are the actual certified indices at this same delta.",
        "needs": [
          "ordered-levels--selected-family",
          "ordered-levels--chord-matching",
          "class-stabilization--selected-class-sum",
          "varying-vertex-data--same-weight-all-strip-onto",
          "native-isolated-index-one--index-one-isolation",
          "ordinary-low-dimensional-compactification--trine-compactness-selection"
        ],
        "evidence": "Open. exists_trineHeight_family_uniform_selected_indexTwo_chain in JainFirst/Pairwise/TrineHeightIndexTwoProfilesSelected.lean applies to any bounded-energy concentration-free selected family, without A < 2*pi. TrineHeightIndexedProfileChain.exists_brokenStrip in JainFirst/Pairwise/TrineHeightIndexTwoCompactnessSmooth.lean converts that same indexed chain to StripConvergesWithoutBubbles without a subthreshold hypothesis. Its index sum gives index two for the sole level and index one for both levels when there are two. The open fit is to the common retained initial packet and caps, not a new arbitrary-energy compactness theorem."
      },
      "reason": "Restore the missing one-level index conclusion and use the arbitrary-energy published theorem rather than its narrower subthreshold corollary."
    },
    {
      "id": "ordinary-low-dimensional-compactification--base-index-two-breaking",
      "verdict": "revise",
      "fields": {
        "statement": "For the same retained member P, weight delta and realized base product charts, every fixed-ended index-two sequence of P(empty), together with its concentration-free ActualStageSelectedProfile family and OrderedLevelsAlong supplied by the retained all-stage conservation construction, converges along that same selected subsequence without bubbles to a chain of one or two of those profile strips; the sole level has the same retained full index two, or the two levels each have retained index one and isolated original native quotient points.",
        "assumptions": "The base index is requiredAllStageIndex, identified with the derivative index of the exact shared retained base product chart. Use the actual profiles and centres retained by energy-equality and class-stabilization, whose bubble-free further restriction is id. memberOrderedLevels by itself is not a producer of filled ActualStageSelectedProfile records. No separate local-factor extraction and no new product chart or weight is selected.",
        "evidence": "Open. allStage_lowDim_conservation_of_requiredIndex and allStage_lowDim_selected_conservation_of_requiredIndex in JainFirst/Pairwise/NativeAllStageRetainedConservation.lean supply the actual base profiles, same-index energy bound, conservation and retained-index attachment. The all-stage matching theorem ordinaryStage_selected_profile_endpoints and the proved base relative-index and regular quotient results supply the remaining inputs. What remains is the one-or-two-level strip-convergence/index/isolation assembly on these exact profiles; the energy bound, base selected-profile producer and base class conservation are no longer missing."
      },
      "reason": "memberOrderedLevels has insufficient output for the draft's hypotheses; current published all-stage selection supplies the exact filled profiles."
    },
    {
      "id": "ordinary-low-dimensional-compactification--trine-critical-disc-maslov",
      "verdict": "drop",
      "reason": "No independent Open obligation remains: ordinary-index-two-bubble-control--critical-disc-witness--disc-area and trineNativeBoundaryDisc_area_eq_two_pi_iff in JainFirst/Pairwise/TrineHeightCriticalDiscIndex.lean give Maslov two for the SAME supplied disc, without an extra cap or replacement witness."
    },
    {
      "id": "ordinary-low-dimensional-compactification--trine-critical-body",
      "verdict": "drop",
      "reason": "The stated same-witness theorem is already physicalFirstBubble_compact_body in JainFirst/Pairwise/TrineHeightCriticalClassSource.lean, for every critical profile and its supplied witness. Instantiate it from ordinary-index-two-bubble-control--critical-disc-witness and its existing footprint/exterior-mass inputs in the assembly; it requires no new weight cap or extraction."
    },
    {
      "id": "ordinary-low-dimensional-compactification--base-disc-limits",
      "verdict": "drop",
      "reason": "Stale bundle. The proved energy-equality/class-stabilization implementation allStage_lowDim_selected_conservation_of_requiredIndex in JainFirst/Pairwise/NativeAllStageRetainedConservation.lean retains SelectedDiscAlternative, its original critical profile, first-disc witness and Maslov-two disc at the base. physicalFirstDisc_full_conservation in JainFirst/Pairwise/NativeSelectedStageDiscConservation.lean and physicalFirstBubble_compact_body in JainFirst/Pairwise/NativeSelectedStageDiscBodyWitness.lean apply to every stage, including empty, and supply attachment/body on THAT witness. Use these published instances directly; no new factorwise extraction or Open base disc programme is needed."
    },
    {
      "id": "ordinary-low-dimensional-compactification--finite-faces",
      "verdict": "revise",
      "fields": {
        "needs": [
          "ordinary-low-dimensional-compactification--native-geometry",
          "strip-compactness",
          "varying-vertex-data--selected-whole-fibres",
          "ordinary-stage-data--chord-finiteness",
          "height-chords",
          "ordinary-stage-data--round-boundary-data",
          "varying-vertex-data--round-time-boundary",
          "round-minimal-disc-charts--remaining-actual-classes",
          "round-disc-counts",
          "round-disc-counts--torus-evaluation",
          "round-disc-counts--native-height-torus-transport"
        ],
        "evidence": "Open. Transport the existing finite rigid fibres and full round boundary evaluation fibres through the retained unary and label identifications, then take the finite union over middle chords and the two sides. lowerFibre_finite and upperFibre_finite in JainFirst/Pairwise/GraphOrdinaryDiscPotential.lean already establish stage disc finiteness from the frozen structures and actual determinant classifications. Their proofs do not use potential cancellation, a characteristic-two coefficient field or a circulation. The actual-class classifications and round fibre actions are the mathematical dependencies."
      },
      "reason": "Finiteness must not depend on algebraic potential cancellation merely because its file contains the needed instances."
    },
    {
      "id": "ordinary-low-dimensional-compactification--boundary-interior-charts",
      "verdict": "revise",
      "fields": {
        "title": "Identify the native one-dimensional stratum",
        "statement": "For every required Q and integral class B, the retained unary quotient identification carries exactly the class-B nonstationary strips whose original full derivative has index two onto D_Q.OneDimensionalPolygons of class B, with its original subspace topology.",
        "assumptions": "Use the same P, S, original weight, base product choices and source charts as the other children. At proper stages the index is that of selectedSection, at empty the shared retained product derivative, and at S the certified native derivative at the common retained weight. Prove both directions of the stratum identification and class constancy in the local chart; equality of indices within a class alone does not identify the native one-dimensional stratum. Interval neighbourhoods in the forward direction come from the regular zero coordinates on those same realized slice charts.",
        "needs": [
          "ordinary-low-dimensional-compactification--native-geometry",
          "mixed-regularity--native-quotient-coverage",
          "mixed-regularity--base-native-quotient-coverage",
          "varying-vertex-data--native-quotient-coverage",
          "local-index-gluing--proper-stage",
          "local-index-gluing--base-stage",
          "ordinary-low-dimensional-compactification--trine-compactness-selection"
        ],
        "evidence": "Open. OneDimensionalPolygons is defined in JainFirst/Floer/PolygonGluing.lean. Proper-stage regular zero coordinates are retained by SelectedNativeQuotientChartAt in JainFirst/Pairwise/NativeSelectedStageNativeQuotientCoverage.lean. The base and local-S realized quotient charts are available; derive their regular zero coordinates using the same actual derivative and sliced index drop. The native local topology must identify the index-two stratum in both directions. The same-weight local relative index law is available through the common initial selection; no new chart, weight or independent index calibration is allowed."
      },
      "reason": "The proposal only handles classes already known to contain index-two strips; that is insufficient to identify every OneDimensionalPolygons fibre used by native acceptance."
    },
    {
      "id": "face-list--stationary-face-buildings",
      "verdict": "drop",
      "reason": "Duplicate of the corrected ordinary-low-dimensional-compactification--disc-face-buildings, which also supplies the choice independence required by extraction. Use that single building assignment in both clusters."
    },
    {
      "id": "collar-coverage--disc-collar-full-convergence",
      "verdict": "revise",
      "fields": {
        "needs": [
          "collar-coverage--disc-collar",
          "face-pregluing",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "collar-coverage--disc-recovery-physical-jets",
          "collar-coverage--disc-recovery-smoothing",
          "collar-coverage--disc-class-addition",
          "collar-coverage--disc-total-energy",
          "ordinary-low-dimensional-compactification--disc-gauge-clauses",
          "equation-convergence--disc-window-data",
          "equation-convergence--punctured-level-clauses"
        ]
      },
      "reason": "Use the shared stationary-disc building, the SAME corrected-family jets, and A's original class/energy conclusions. C's extracted-witness map clauses cannot substitute for these jets."
    },
    {
      "id": "collar-coverage--disc-convergence-escape",
      "verdict": "revise",
      "fields": {
        "needs": [
          "ordinary-low-dimensional-compactification--disc-face-buildings"
        ]
      },
      "reason": "Use the shared stationary-disc building, not a second assignment."
    },
    {
      "id": "face-list--disc-limits",
      "verdict": "revise",
      "fields": {
        "needs": [
          "ordinary-index-two-bubble-control",
          "ordinary-index-two-bubble-control--critical-shape",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "capped-weights--proper-stage-node",
          "no-neck--critical-marked-node",
          "energy-equality",
          "class-stabilization"
        ]
      },
      "reason": "Use the shared building and the published all-stage selected conservation instead of a second base extraction."
    },
    {
      "id": "face-list--face-building-injectivity",
      "verdict": "revise",
      "fields": {
        "needs": [
          "ordinary-low-dimensional-compactification--disc-face-buildings"
        ]
      },
      "reason": "Injectivity must concern the same stationary-disc building assignment used by compactness."
    },
    {
      "id": "face-list--base-stage-bubble-control",
      "verdict": "drop",
      "reason": "The base concentration-shape construction is published as base_indexTwo_sequence_selected_profiles_critical and base_criticalBoundaryProfile_of_selected in JainFirst/Pairwise/NativeBaseStageLimitingProfiles.lean, with the shared required-index attachment in JainFirst/Pairwise/NativeAllStageRetainedConservation.lean. Consume the same SelectedDiscAlternative of the proved energy-equality/class-stabilization inputs; do not create a second Open base-shape task."
    },
    {
      "id": "strip-gluing--disc-end-acceptance",
      "verdict": "revise",
      "fields": {
        "needs": [
          "collar-coverage--disc-collar",
          "collar-coverage--disc-coverage",
          "collar-coverage--disc-collar-full-convergence",
          "collar-coverage--disc-collar-parameter-limit",
          "collar-coverage--disc-collar-sobolev-realization",
          "ordinary-low-dimensional-compactification--disc-face-buildings",
          "face-pregluing"
        ]
      },
      "reason": "Native end acceptance must use the same stationary-disc building assignment as compactness and exhaustion."
    },
    {
      "id": "capped-weights--continuation-moving-track-labels",
      "verdict": "revise",
      "fields": {
        "title": "Attach the fixed labels to the original moving-track strips",
        "statement": "Every strip of a selected moving comparison problem, and every strip of the selected relative family H_tau, determines its original labelled polygonal class with lower label C times P-prime and the prescribed upper label, by the actual boundary-trace inclusions into those labels and the literal full-dart inclusion where needed.",
        "assumptions": "Keep the same original map, full endpoints, selected datum, weight and moving lower boundary track. This is a label/class attachment; it does not replace the analytic moving-boundary problem by the less restrictive constant-cylinder boundary condition. For H_tau use the exact family retained by continuation-analysis--parameter-data, including both moving windows.",
        "needs": [
          "continuation-data",
          "lower-cylinder-weight",
          "cylindrical-test-curves--selected-comparison-endpoints",
          "continuation-analysis--parameter-data"
        ],
        "evidence": "Open. The existing lower-cylinder label and selected comparison endpoints are supplied, but boundary membership and full-dart transport must be proved for the original moving-track maps, also throughout the retained H_tau family. A larger constant label does not identify the two analytic solution spaces."
      },
      "reason": "Share one correct label attachment between D and E; the draft incorrectly identifies an analytic moving-boundary strip space with a constant-boundary strip space."
    },
    {
      "id": "capped-weights--continuation-parameter-class-addition",
      "verdict": "revise",
      "fields": {
        "statement": "For each supplied native recovery family at an identity, composition or interior autonomous-end-breaking face of the selected H_tau moduli, sufficiently close to that face in its own collar parameter, the recovered strip's original labelled integral class equals the sum of the classes of its matched limiting components.",
        "assumptions": "Use the SAME recovered maps, H_tau, moving tracks, full chords and labels supplied by the relevant identity or coherent correction family. At an identity face the parameter tends to zero; at a composition or end-breaking face use that family's neck parameter. No common large-neck convention is imposed on the identity collar.",
        "needs": [
          "continuation-homotopies--identity-collar",
          "continuation-homotopies--composition-coherent-corrections",
          "continuation-homotopies--composition-smooth-recovery",
          "continuation-homotopies--composition-physical-equation",
          "continuation-homotopies--composition-finite-energy",
          "continuation-homotopies--end-breaking-coherent-corrections",
          "continuation-homotopies--end-breaking-smooth-recovery",
          "continuation-homotopies--end-breaking-physical-equation",
          "continuation-homotopies--end-breaking-finite-energy",
          "capped-weights--continuation-moving-track-labels",
          "signed-classes",
          "native-labelled-square"
        ],
        "evidence": "Open. Class attachment is required on the supplied corrected identity, composition and interior end-breaking families. Literal sewing identities alone do not attach the classes of those corrected maps. This action constructs no collars and asserts no exact addition of continuation energies."
      },
      "reason": "The dh+hd faces need the same class-addition law. Depend on actual recoveries rather than the whole parameter-gluing parent."
    },
    {
      "id": "continuation-homotopies--parameter-limit-classes",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-homotopies--parameter-level-chord-matching",
          "continuation-homotopies--parameter-bubble-extraction",
          "cylindrical-continuation-energy--class-identification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "Use the shared moving-track label attachment for the same H_tau family."
    },
    {
      "id": "continuation-homotopies--parameter-weight-constancy",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps",
          "continuation-analysis--parameter-data",
          "continuation-homotopies--parameter-compactification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "Use the shared moving-track label attachment for the same H_tau family."
    },
    {
      "id": "cylindrical-comparison--comparison-chain-maps",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps",
          "continuation-maps--one-dimensional-compactification",
          "continuation-maps--boundary-gluing",
          "capped-weights--continuation-broken-class",
          "transverse-test-image--continuation-sewing-weight",
          "cylindrical-comparison--autonomous-continuation-weights",
          "end-blocks",
          "end-blocks--triangular-order",
          "transverse-test-image--continuation-fibre-topology",
          "transverse-test-image--continuation-class-local-constancy"
        ]
      },
      "reason": "The moving comparison chain-map identity needs the same fibre topology and local constancy as D's compact chain-map argument."
    }
  ],
  "accept_all_others": true,
  "parents": [
    {
      "id": "ordinary-low-dimensional-compactification",
      "add_children": [
        {
          "id": "ordinary-low-dimensional-compactification--trine-compactness-selection",
          "title": "Retain a common local weight for ordinary compactness",
          "statement": "The initial ordinary packet selection can be performed once with its original positive weight delta below the datum-independent caps of the local-S index-two selected-chain theorem, critical concentration-alternative theorem and relative-chain energy-index theorem, while retaining all conclusions of the original ordinary weight and shared base-product selection on that same output packet.",
          "assumptions": "Fix the graph, generic axes and 0 < epsilonL < pi before choosing the local datum. Take the finite minimum of the required positive caps before the selector's sole packet call, using its arbitrary positive cap argument. S, P, delta and every retained product chart or correction used downstream must be attached to this one output. This asserts a joint initial selection, not that an arbitrary previously chosen packet automatically satisfies a new cap, and not permission to shrink a retained weight or rerun a consumer's selector.",
          "needs": [
            "varying-vertex-data",
            "mixed-regularity--selected-weight",
            "local-index-gluing--base-stage"
          ],
          "evidence": "Open. selectedWeightOrder_with_originalPacket_retainedIndex in JainFirst/Pairwise/NativeAllStageRetainedConservation.lean exposes an arbitrary positive external cap beta and retains the original packet, proper-stage weights, base admissibility and the exact shared base derivative-index attachment. The local index-two chain and critical alternative supply caps before D. The remaining obligation is their common one-call instantiation and preservation of that exact output by every compactness consumer. selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices has the related registered-base construction but does not itself expose beta as an argument.",
          "files": [
            "JainFirst/Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean",
            "JainFirst/Pairwise/NativeAllStageRetainedConservation.lean",
            "JainFirst/Pairwise/TrineHeightIndexTwoProfilesSelected.lean",
            "JainFirst/Pairwise/TrineHeightCriticalEnergyCompactness.lean",
            "JainFirst/Pairwise/TrineHeightRelativeChainIndex.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeAllStageRetainedConservation.lean",
              "selectedWeightOrder_with_originalPacket_retainedIndex",
              "Published one-call selector with an arbitrary positive external cap and shared retained base index."
            ],
            [
              "JainFirst/Pairwise/TrineHeightIndexTwoProfilesSelected.lean",
              "exists_trineHeight_family_uniform_selected_indexTwo_chain",
              "The compactness cap precedes the datum."
            ],
            [
              "JainFirst/Pairwise/TrineHeightCriticalEnergyCompactness.lean",
              "exists_trineHeight_family_uniform_indexTwo_concentration_alternative",
              "The concentrating alternative also has a datum-independent cap."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, section 3, fixed-index energy bounds and index-two compactifications; this is the same-data attachment required by the published uniform local theorems.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "ordinary-low-dimensional-compactification--trine-compactness-selection",
        "ordinary-low-dimensional-compactification--boundary-interior-identity",
        "ordinary-low-dimensional-compactification--boundary-interior-charts",
        "collar-coverage--broken-collar",
        "collar-coverage--disc-collar",
        "collar-coverage--disc-coverage",
        "collar-coverage--parameter-full-convergence",
        "ordinary-index-two-bubble-control--critical-disc-witness--disc-area",
        "ordinary-index-two-bubble-control--critical-disc-witness--full-footprint-mass",
        "no-neck--critical-exterior-mass"
      ],
      "needs_remove": [
        "ordinary-low-dimensional-compactification--trine-critical-disc-maslov",
        "ordinary-low-dimensional-compactification--trine-critical-body",
        "ordinary-low-dimensional-compactification--base-disc-limits"
      ],
      "parent_note": "The parent assembles the retained selected-profile extraction and conservation, native readback, shared face buildings, finite faces and unique limits with the interior convergence identity and actual collar-tail convergence to construct the compact collar topology extending the original native quotient topology; published same-witness local-S area/body and all-stage disc attachment/body theorems are instantiated directly, and all choices are those of the one initial selection.",
      "reason": "Keep the unchanged compact-space contract. Sequential extraction alone does not prove it. FaceCollars.exists_compactification also needs interior identity, local real charts, finite faces, collars and the full tail identity; Lindelofness is already stripModuli_subtype_lindelof. Retain the draft's other existing_inputs_to_add. The new base conservation results eliminate the stale base extraction bundle."
    },
    {
      "id": "ordinary-low-dimensional-compactification--boundary-topology",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [],
      "parent_note": "On the exact collar topology constructed by ordinary-low-dimensional-compactification, assemble the retained interior interval charts and boundary half-interval collars into a one-manifold with boundary, using the existing FaceCollars construction and without choosing another topology or another face-building assignment; base native quotient coverage is already Formalized.",
      "reason": "Preserve both parent statements. Its proposed existing collar inputs are appropriate, but they must also feed the compact-space parent; the second parent supplies the atlas on that same space."
    },
    {
      "id": "face-list",
      "add_children": [],
      "needs_add": [
        "ordinary-low-dimensional-compactification--disc-face-buildings",
        "energy-equality",
        "class-stabilization"
      ],
      "needs_remove": [
        "face-list--stationary-face-buildings",
        "face-list--base-stage-bubble-control"
      ],
      "reason": "Share the corrected face-building constructor across B and C; face-list remains the classification/exhaustion consumer."
    },
    {
      "id": "collar-coverage--parameter-full-convergence",
      "add_children": [
        {
          "id": "collar-coverage--disc-recovery-physical-jets",
          "title": "Prove physical jet convergence of the corrected disc family",
          "statement": "For the one retained coherent disc correction family and each fixed face and node, as its original scale epsilon tends to zero, its component maps converge in the product local C-infinity topology to the stationary root strip and the same marked disc: on compact subsets of the closed strip away from the node, including boundary jets, and on compact subsets of the insertion half-plane using the published rescaledPoint and inverse chord-flow readback. The latter limit is d.disc(d.mark * standardCayley(z)); normalizing the mark to 1 transports this same map and its node together.",
          "assumptions": "Use exactly the family, preglue representative, scale parameter, frames, source/target norms, positive end-weight function and value reader retained by the disc correction construction. Convergence holds for the whole family, hence every sequence epsilon tending to zero, with no extracted subsequence, replacement disc or new norm choice. This is corrected-family derivative convergence; C-zero smoothing closeness and the extracted PhysicalFirstBubbleWitness jet theorem do not assert it.",
          "needs": [
            "face-pregluing--disc-coherent-corrections",
            "face-pregluing--disc-coherent-smooth-recovery",
            "face-pregluing--disc-coherent-physical-equation",
            "collar-coverage--disc-recovery-smoothing",
            "nonlinear-estimates--disc-physical-coefficients"
          ],
          "evidence": "Open. physicalMap_rescaled_core in JainFirst/Native/NativeDiscFacePreglueMap.lean identifies the exact preglue core and its original marked representative. physicalMap_tendstoUniformlyOn and fibrePreglue_tendstoUniformlyOn in JainFirst/Native/NativeDiscFacePreglueConvergence.lean give exterior C-zero convergence only. The missing assertion is the corresponding boundary and rescaled all-derivative convergence for the same corrected family, in its actual retained analytic setup.",
          "files": [
            "JainFirst/Native/NativeDiscFacePreglueMap.lean",
            "JainFirst/Native/NativeDiscFacePreglueConvergence.lean"
          ],
          "checks": [
            [
              "JainFirst/Native/NativeDiscFacePreglueMap.lean",
              "physicalMap_rescaled_core",
              "Exact original preglue readback on the rescaled core; not a corrected-map derivative theorem."
            ],
            [
              "JainFirst/Native/NativeDiscFacePreglueConvergence.lean",
              "fibrePreglue_tendstoUniformlyOn",
              "Published exterior preglue convergence is C-zero only."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex, section 3, minimal-disc ends and gluing; the smooth component-map convergence required by the existing FullConverges contract.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [],
      "needs_remove": [],
      "reason": "Expose the corrected-family jet obligation required by the disc forward-convergence child. It is shared with any phase-calibration consumer, but it is not the extracted-witness statement in C."
    }
  ],
  "doubts": [
    {
      "cluster": "A",
      "doubt": "General scope",
      "decision": "Keep one statement over S, proper stages and the base when it uses one published face construction. Do not copy the broken-strip scope split merely for symmetry. Split only if the actual retained constructions differ mathematically."
    },
    {
      "cluster": "A",
      "doubt": "Fixed node versus node-uniform inverse",
      "decision": "Fixing a collar node is legitimate, but it does not discharge or authorize weakening the existing uniform-right-inverse contract. The weight exp(delta*abs(s)) is not translation invariant. The active 725bb extension explicitly retains a bound before all node assignments; preserve that obligation and its ownership."
    },
    {
      "cluster": "A",
      "doubt": "Conformal versus unscaled norm",
      "decision": "Stay neutral now. Use this common wording: 'Use one retained completed face-section family F_e:X_e→Y_e, its actual trace planes, target measure, positive end-weight function and value reader, and the same derivatives and inverses in every action. All estimates are in these retained norms. Any change of norm, frame or disc representative requires the operator/readback identity and exactly the uniform bounds used downstream.' Apply it to disc-face-sections, disc-uniform-frames, disc-value-control, disc-physical-coefficients, disc-centre-residual, disc-scale-continuous-frames, disc-source-identifications, disc-slice-inverse, disc-value-uniqueness and the disc Sobolev realization. The raw derivative 2/epsilon disproves a raw uniform coordinate-jet bound; it does not prove that every unscaled completed-section nonlinear estimate fails."
    },
    {
      "cluster": "A",
      "doubt": "Nonlinear estimates (a)-(c)",
      "decision": "(a) A conformal generalization of the StripW1p/StripLp engines cannot be hidden as assembly. With neutral norms, require the quadratic estimate in the actual retained X_e,Y_e and prove its engine fit; do not add a norm-specific programme before that choice is fixed. (b) Universal bounded-frame estimates are acceptable, but downstream selection must retain one actual family matching the inverse. (c) The derivative identity with the held inverse is necessary; record the interface without editing the held action."
    },
    {
      "cluster": "A",
      "doubt": "Corrections (a)-(d)",
      "decision": "(a) The disc has translation and dilation modes; the stationary root supplies no translation kernel. Normalize the phase tests at the actual scale, rather than asserting scale-independent covectors already dual to both modes. (b) The sliced isomorphism needs the preglue operator's index/kernel statement; the genuine-smoothing index theorem cannot supply it circularly. (c) Retain frame continuity and completed-source identifications as distinct contracts: no published formula makes one automatic from the other. (d) Smoothness, the physical equation and finite original energy are independent properties and may remain separate."
    },
    {
      "cluster": "A",
      "doubt": "Disc collar (a)-(b)",
      "decision": "(a) Class and recovered index are applications of the genuine-smoothing theorem once its actual closeness hypotheses hold; they require no second gluing argument. Nonstationarity follows directly from positive total energy and belongs in the collar assembly rather than another analytic programme. (b) The corrected-family physical jets are missing from the proposed inputs. The added collar-coverage--disc-recovery-physical-jets supplies them for B and can be consumed by A's dilation-calibration proof. It must not be replaced by C's extracted-witness jets."
    },
    {
      "cluster": "A",
      "doubt": "Disc coverage engines and native readback",
      "decision": "State slice closeness and value uniqueness on the actual retained X_e,Y_e and value reader. A StripW1p theorem does not automatically transfer to another completion. The native configuration-to-strip readback and original quotient charts must be explicit inputs to the coverage assembly; neither a new norm nor a new frame may be introduced there."
    },
    {
      "cluster": "A",
      "doubt": "Boundary weights (a)-(e)",
      "decision": "(a) The cbf0f paragraph explicitly claims pair-square--disc-boundary-weight; do not publish even an added arrow to that held record from this decomposition. (b) Retain the chosen compactness/class route and do not add a second gluing-weight route. (c) On reviewed main, energy-equality and class-stabilization are Formalized and the base claim is released. (d) critical-native-weight concerns the retained critical limit; all boundary points still require the face-exhaustion and native-limit identification. (e) Sequence-level weights alone do not identify actual compactified boundary coefficients: the C/strip-gluing attachment is essential."
    },
    {
      "cluster": "B",
      "doubt": "Stage slice closeness (a)-(e)",
      "decision": "(a) Keep the trace property as an independent property of the tube; a uniform inverse estimate used only to construct coordinates stays inside that proof. (b) Preserve the proper/base scope and do not widen into the held local-S lane. (c) stageNondegenerate is already published; cite that theorem or the explicit selected-weight gaps, without inventing an additional nondegeneracy premise. (d) Published base ambient end jets may be consumed through the verified base coverage input. (e) Keep the literal coefficient tube, transported phases and restored stageSec equation throughout."
    },
    {
      "cluster": "B",
      "doubt": "Collar coherence (a)-(c)",
      "decision": "(a) The chosen interface requires topological compatibility, not a new smooth transition-map programme. (b) On the required index-two fibres, separation and nonaccumulation should reuse C's uniqueness and interior identity together with forward collar convergence; they are not an independent Hausdorff compactification construction. Broader escape statements still need their own broader proof. (c) Do not add a stage compact-escape task merely to mirror the local-S list."
    },
    {
      "cluster": "B",
      "doubt": "Parameter/full convergence (a)-(c)",
      "decision": "(a) Add the corrected-family jets and A's class/energy outputs, as patched; C-zero smoothing alone is insufficient. (b) Use C's one native unary realization. (c) For reverse parameter convergence, restrict the collar below the coherent family's closed endpoint so positive parameter accumulation has a native limit. An arbitrary open embedding on an open interval does not establish that endpoint-continuity premise."
    },
    {
      "cluster": "B",
      "doubt": "Sobolev realizations (a)-(c)",
      "decision": "(a) One actual SobolevRealization per collar type is appropriate; do not turn its eight interface fields into eight actions. (b) One all-stage realization is appropriate when it uses the one retained frame family, with the actual base/proper end-gap inputs. (c) The local-S realization is distinct from the held slice-closeness task. The disc realization must fit the literal SobolevData interface; conformal/unscaled equivalence is not available by assertion."
    },
    {
      "cluster": "B",
      "doubt": "Native end acceptance (a)-(b)",
      "decision": "(a) Keep acceptance as an assembly of actual original-class-fibre transport, collars, coverage, parameter convergence and frame realizations; do not recreate their analytic proofs inside it. (b) Face-building injectivity can remain under face-list, provided every consumer uses the same building assignment."
    },
    {
      "cluster": "B",
      "doubt": "Face list (a)-(d)",
      "decision": "(a) Deduplicate stationary buildings as patched. Extracting a designated limit and classifying an arbitrary supplied FullConverges limit remain different statements. (b) The local-S index law must use the common retained cap attachment, not an unexplained additional axiom. (c) Drop the stale base bubble-control child and consume the published all-stage witnesses. (d) Do not add a reverse dependency from C to the whole face-list parent; share the individual building/exhaustion inputs without a cycle."
    },
    {
      "cluster": "C",
      "doubt": "D1 parent topology",
      "decision": "Reject the sequential-only reading of the compact-space parent. Add the interior identity/charts and collar-tail inputs there. The second parent supplies the manifold-with-boundary atlas on that same topology."
    },
    {
      "cluster": "C",
      "doubt": "D2 native geometry",
      "decision": "Neutralize the two-label implementation choice. Require one retained unary realization compatible with counts. nativeSelectedStageBoundaryMaslov is definitionally the corresponding mixedStageDiscMaslov, so no new equality theorem or index calibration is required."
    },
    {
      "cluster": "C",
      "doubt": "D3 base stage (a)-(c)",
      "decision": "The current all-stage conservation producer supplies the base actual profiles, critical alternative, selected disc and original-index attachment. Its same-witness body/node implementations apply at empty stage. Drop both duplicated base bubbling proposals; do not introduce a factorwise re-extraction route. Revise base breaking to consume ActualStageSelectedProfile and OrderedLevelsAlong, not memberOrderedLevels alone."
    },
    {
      "cluster": "C",
      "doubt": "D4 proper-stage waiting",
      "decision": "Obsolete on reviewed main: both energy-equality and class-stabilization are Formalized, including the base. Keep their arrows; do not create narrower copies to avoid a blocker that no longer exists."
    },
    {
      "cluster": "C",
      "doubt": "D5 local caps, witness and energy",
      "decision": "Expose one initial common-cap attachment. Never shrink delta or select another packet later. For the retained critical disc, use area_eq_two_pi_iff directly; its body theorem also applies to the supplied witness. For bubble-free breaking use the selected index-two chain and its exists_brokenStrip conversion, which have no A < 2*pi restriction. No classification-witness replacement or subthreshold energy premise is justified."
    },
    {
      "cluster": "C",
      "doubt": "D6 local small energy",
      "decision": "trineHeight_smallEnergy_complex_derivative already exists. The remaining child is its equation-passage upgrade on the retained S and supplied limit. Drop the additional extraction conclusion and the suggested base-product detour."
    },
    {
      "cluster": "C",
      "doubt": "D7 disc gauges",
      "decision": "Use the explicit sigma_n and epsilon_n normalization in the revised child. The limiting coordinate change is the identity with the published upper-side sign; no arbitrary fixed automorphism is needed. The all-jet comparison is still Open. These are precisely the windows already covered by TimeCollapses."
    },
    {
      "cluster": "C",
      "doubt": "D8 map versus gauge clauses",
      "decision": "Keep these two children separate. Analytic convergence of the retained maps and pure domain/node-collapse geometry have independent hypotheses and consumers."
    },
    {
      "cluster": "C",
      "doubt": "D9 overlaps",
      "decision": "Use C's corrected disc-face-buildings everywhere. Keep arbitrary face-building injectivity and arbitrary-limit exhaustion distinct from uniqueness among designated limit points. Reuse uniqueness for collar separation where its hypotheses apply. A's reverse disc readback, C's extracted-witness forward readback and B's corrected-family forward convergence concern different quantified inputs."
    },
    {
      "cluster": "C",
      "doubt": "D10 finite faces",
      "decision": "Remove potential cancellation as a mathematical prerequisite. Use finite rigid fibres, finite chords, the actual round class classifications and round evaluation fibres, with the retained boundary-structure transports."
    },
    {
      "cluster": "C",
      "doubt": "D11 chain representatives",
      "decision": "Leave one-level/interior and two-level/positiveFaceBuilding reparametrization identifications in assembly. They must preserve maps, labels and classes, but no separate Open action is justified by merely repackaging the same chain."
    },
    {
      "cluster": "C",
      "doubt": "D12 interior charts",
      "decision": "Require the exact equivalence between actual retained full index two and the native OneDimensionalPolygons stratum, for every class. Derive interval charts from the same regular sliced charts and prove local class constancy. The local relative-index law is supplied at the same weight by the initial attachment; no new chart or weight is selected."
    },
    {
      "cluster": "C",
      "doubt": "D13 nondegenerate chords",
      "decision": "Use the realized proper-stage gaps, the published base model/admissibility and the local height-chord nondegeneracy. These are existing hypotheses; do not create a new nondegeneracy action merely because stageNondegenerate is outside ordered-levels' prose statement."
    },
    {
      "cluster": "C",
      "doubt": "D14 manuscript granularity",
      "decision": "Finiteness, uniqueness and the interior/collar convergence identities are genuine prerequisites of the published compactification constructor. Their necessity follows from that exact consumer, not from copying the finished programme. Keep those interfaces; prune duplicate extraction, alternative norm choices and auxiliary constructions that no required consumer uses."
    },
    {
      "cluster": "C",
      "doubt": "D15 stale evidence",
      "decision": "Update parent notes to recognize Formalized base native quotient coverage and Formalized all-stage energy/class conservation. This is evidence maintenance, not permission to change either parent's mathematical statement or status."
    },
    {
      "cluster": "D",
      "doubt": "Endpoint E1 and ordinary index-two input",
      "decision": "Share autonomous end-window passage only with the same end data and actual confinement hypotheses. For H_tau, escaping centres must leave its moving collars: at the negative end a_n+tau_n tends to minus infinity; at the positive end a_n-(tau_n+1) tends to plus infinity. Merely a_n tending to infinity is insufficient. Rigid endpoint finiteness does not require the entire ordinary index-two compactification; remove that unused prerequisite in D's parent review."
    },
    {
      "cluster": "D",
      "doubt": "D1 required endpoint problems",
      "decision": "Scope counted problems to the chosen regular selected endpoints: the retained ordinary stages, selected compact endpoints and selected moving comparisons. In particular use selectedCompact, ordinaryToSelectedIncoming, selectedIncomingToOrdinary and the selected moving members where appropriate. The existence of seed-based PaperContinuation constructors does not make Physical or Final seed regularity/finiteness an obligation of the chosen proof."
    },
    {
      "cluster": "D",
      "doubt": "Z8, Z1/Z2 and Z7",
      "decision": "Z8 must attach the actual continuation-state index for every required compact and moving K; an ordinary-strip surrogate is insufficient. Fixed-K central passage and uniform H_tau passage are different statements, while their autonomous end passage can be shared. Z7 needs the shared moving-label attachment, with actual original maps and full-dart inclusions."
    },
    {
      "cluster": "D",
      "doubt": "D15 and D10 compactification",
      "decision": "Do not weaken the unchanged compactification parent to an attached set. Supply its asserted topology and realize every designated boundary face by gluing. Break any dependency cycle by making gluing consume the extraction/classification children rather than the whole compactification parent. The existing strip-level continuation topology is sufficient; do not invent a polygon FullConverges or NativeEndGluingAcceptance programme merely to imitate ordinary strips."
    },
    {
      "cluster": "D",
      "doubt": "D3 inverse scopes and finite carriers",
      "decision": "One sliced-inverse statement over the required endpoint types is appropriate when it uses the same retained continuation chart with explicit endpoint regularity transfers. Four identical-form copies are unnecessary. A common threshold over finite breaking carriers legitimately depends on breaking-carrier-finite, which in turn uses the zero-dimensional count compactness."
    },
    {
      "cluster": "D",
      "doubt": "D4 glued weights",
      "decision": "Replace bare 'at delta' by: 'Use the concrete positive weight function of the retained glued source and target, with its specified neck-relative centres and completed norms; all inverses, residuals, nonlinear bounds and coordinate transports refer to these same spaces, uniformly in the gluing parameter and required finite carrier.' The record must identify that retained weight function; the number delta alone does not do so. Do not guess a conformal or unscaled choice."
    },
    {
      "cluster": "D",
      "doubt": "D5-D7 recovery, energy and index",
      "decision": "Keep smooth recovery, the original equation and finite energy distinct. Energy convergence may use exact class addition plus convergence of the curvature integral; exact continuation-energy addition is false in general. The one-phase sliced isomorphism and chart transfer give recovered index one, so no alternative relative-index proof is required solely for symmetry with the ordinary programme."
    },
    {
      "cluster": "D",
      "doubt": "D11 parameter class addition",
      "decision": "Use the patched shared D child for identity, composition and interior end-breaking families. Its inputs are E's actual recovery children, not the whole parameter-gluing parent. E must not create another class-addition theorem for those same maps."
    },
    {
      "cluster": "D",
      "doubt": "D12 moving labels",
      "decision": "Prove the literal full-dart boundary inclusion into the fixed label, including H_tau. This is class relabelling of the original moving-boundary maps; it does not replace their analytic boundary condition by membership in the larger constant cylinder. The child is revised accordingly."
    },
    {
      "cluster": "D",
      "doubt": "D2 moving comparison chain maps",
      "decision": "The compact common-image chain-map theorem does not establish the moving comparison chain-map theorem. Keep E's comparison-chain-maps and share D's fibre-topology and class-local-constancy children, as patched. The chosen common-image endpoint is the selected incoming datum, not an unregularized seed."
    },
    {
      "cluster": "D",
      "doubt": "D16 held work and implementation joints",
      "decision": "Preserve all held records and their exact retained data. Arrows to their existing outputs are allowed; replacing their objects by a convenient candidate is not. Keep genuinely distinct frame continuity, completed-space identification and equation-continuity contracts. Do not recreate unsliced inverses or intermediate correction choices already subsumed by the one coherent sliced family."
    },
    {
      "cluster": "E",
      "doubt": "R1-R3 parameter regularity",
      "decision": "R1: one-sided smooth charts or a local extension at tau=0 suffice; no global negative-tau family is required, and total translated-parameter onto-ness is asserted only for tau>0. R2: do not assume the cylindrical and continuation weights coincide; transfer regularity on the actual common-weight operator/chart. R3: the manuscript's two translated directions require the two-sided parameter c=(c_plus,c_minus); do not substitute the one-sided selectedData family."
    },
    {
      "cluster": "E",
      "doubt": "C1 confinement",
      "decision": "translatedData_uniform_confinement is already published in JainFirst/Pairwise/NativeRelativeContinuationMovingRelativeGeometry.lean. For that exact retained family, attach this theorem through parameter-data rather than constructing a second confinement programme. If parameter-data's final retained object differs, its explicit same-family transport is the remaining obligation."
    },
    {
      "cluster": "E",
      "doubt": "C2-C4 compactness children",
      "decision": "C2: finite homotopy counts may remain upstream in parameter compactification and feed the counting parent directly. C3: index-minus-one unbroken compactness and index-zero boundary classification are different conclusions, so keep both. C4: add the shared moving-label child to parameter-limit-classes and parameter-weight-constancy, as patched."
    },
    {
      "cluster": "E",
      "doubt": "G1 interior end breaking and unchanged parent",
      "decision": "Interior end-breaking collars are necessary for dh+hd. They are not additional identity/composition faces. Since the parent statement must remain unchanged, place their terminal collar/coverage obligations directly under the weighted-boundary assembly, or give them a separate end-breaking assembly there; do not silently broaden parameter-gluing's identity/composition contract. Preserve the existing end-breaking mathematical children rather than dropping the required faces."
    },
    {
      "cluster": "E",
      "doubt": "G2-G4 classes, energy and convergence interface",
      "decision": "G2: use D's patched parameter class-addition statement on all three kinds of face. G3: retain energy convergence, including the curvature term, rather than exact energy addition. G4: the original strip-level topology suffices; no extra native-polygon reading actions are needed unless an actual chosen consumer requires that interface."
    },
    {
      "cluster": "E",
      "doubt": "G5-G7 gluing granularity",
      "decision": "G5: retain frames, completed-source identifications and equation continuity as separate contracts; the draft supplies no concrete formula making them redundant. G6: the identity collar is the one-sided implicit-function chart at an index-zero solution; identifying that fibre and its unit weight belongs to identity-face-count. G7: one end-breaking statement per joint can cover both ends with their exact tail branes and frames. Do not add composition phase slices, neck injectivity or compact escape tasks: tau already distinguishes composition points and tends to infinity."
    },
    {
      "cluster": "E",
      "doubt": "W1-W2 topology and identity term",
      "decision": "W1: manifold-boundary topology/parity may be assembled after collars under weighted-boundary, but any compact-space claim already made by parameter-compactification must still be fulfilled. Resolve cycles through extraction children, not by weakening the parent. W2: the identity fibre and unit weight may form one identity-count statement because that weighted count is the required output."
    },
    {
      "cluster": "E",
      "doubt": "T1-T3 triangular comparison",
      "decision": "T1: add D's fibre topology and class local constancy to comparison-chain-maps, as patched. T2: the compact independent-weighted-map input belongs where the ordinary end complexes are identified; remove it from triangular identification if it supplies no remaining prerequisite there. T3: autonomous-continuation-weights must compare the exact weight character used by the selected moving counts; stageContinuationWeight's compact-model name is not that identification."
    },
    {
      "cluster": "E",
      "doubt": "General round trip, held inputs and template checks",
      "decision": "The triangular-complex ChainRetract argument needs its one specified round trip, so a second unused homotopy is not required merely because the manuscript proves equivalences both ways. Do not claim two inverse identities from that one round trip. Preserve held parameter data/sections/Fredholm outputs and their witnesses. Template declarations and successful name/file checks establish neither the new theorem nor its original-contract fit."
    }
  ],
  "prohibitions": [
    "Do not change the retained parents' ids, titles, statements or status, or replace a compact-space assertion by sequential extraction or an attached boundary set.",
    "Do not shrink an already retained weight, rerun a selector in a consumer, or replace selected profiles, centres, first-disc witnesses, base product charts or corrected families between children.",
    "Do not commit the disc records to conformal or unscaled completed norms before the actual retained section/inverse/readback interface is fixed. Do not infer Sobolev equivalence or failure of every unscaled nonlinear estimate from the raw coordinate derivative obstruction.",
    "Do not attach an arbitrary marked representative at node 1 without normalizing its map and mark together, or use an arbitrary Maslov function to infer that a disc is nonconstant.",
    "Do not retain duplicate stationary-disc building assignments or recreate the now-published base conservation and critical-disc/body results as Open analytic programmes.",
    "Do not substitute extracted-witness jets for corrected-family jets, or C-zero smoothing closeness for the all-derivative convergence required by FullConverges.",
    "Do not replace an original moving-boundary analytic problem by the larger constant-label problem, impose regularity on unused seed endpoints, or invent continuation polygon interfaces solely by analogy.",
    "Do not assert exact addition of continuation energies, translate the fixed continuation component as an autonomous strip, or copy two-phase ordinary gluing into one-phase continuation breaking.",
    "Do not create cycles between compactification and gluing or between C and the whole face-list parent. Share the precise construction, extraction and recovery children.",
    "Do not edit held actions, including pair-square--disc-boundary-weight, on the strength of an incomplete held-id regex. Preserve the explicit 725bb, cbf0f and other current claims.",
    "Do not treat declaration existence, template analogy, compiler receipts or dependency validation as mathematical acceptance. Formalized actions must still have only Formalized inputs and pass the existing original-contract and axiom-review gates.",
    "Do not publish the untouched A, D or E drafts as accepted by this C review. Apply their norm, endpoint-scope, weight-function and parent-placement decisions in their owning reviews.",
    "Preserve pruned source formalizations and original records outside the active graph, and preserve frozen layout positions during publication."
  ]
}
```


---

## Consult 025D — reply of GPT Astra 6

Source: `research/agents/weight_actions/blueprintsplit/consult-025D-reply.md`

D should not be published unchanged. The main problems are unselected seed endpoints entering the counted scope, missing actual bubble extraction, an incomplete compactification assembly, and incomplete class accounting on homotopy collars.

The corrected D programme has **49 children**: 42 surviving draft records and seven additions. Two continuity steps merge; compact escape and the downstream topology duplicate drop. Nearby-strip coverage needs finer decomposition. The resulting dependency graph is acyclic; all new identifiers and cited declaration heads were checked. No files were changed.

A must remain neutral about the disc norm and preserve the inverse lane’s selected representative. B and C must share disc buildings, corrected-disc jets and limit uniqueness. E needs interior end-breaking collars for \(dh+hd\), alongside identity and composition collars.

Compact confinement is an actual hypothesis in the endpoint arguments; finite energy alone should not silently replace it on the cylindrical target. This agrees with the hypotheses of [Robbin–Salamon, Theorem A](https://ems.press/content/serial-article-files/17481).

Below, `needs_add`/`needs_remove` are deltas against **current main plus the proposed additions**. `accept_all_others` concerns cluster D; the additional E edits address shared obligations, not acceptance of E’s entire draft. Decisions about the other reports are recorded in `doubts`.

```json
{
  "children": [
    {
      "id": "continuation-analysis--end-window-passage",
      "verdict": "revise",
      "fields": {
        "statement": "For a required retained endpoint datum P, let v_n be continuation solutions of uniformly bounded energy whose images lie in one compact subset of the actual target. Suppose that after shifts a_n every compact subset of the closed strip eventually lies in a region where both the shifted equation and the two boundary tracks equal those of P exactly. If Z is a finite concentration set and every point outside Z has a small-energy neighbourhood, then a subsequence converges in C^∞ on compact subsets of the closed strip minus Z to a solution of the P equation with its original boundary conditions.",
        "assumptions": "Fix only the finite selected comparison problems used by the chosen proof: the required regular ordinary endpoints and their exact final-time transports, the used selected compact endpoints Q(p*), and the moving endpoints A*_s. Retain the selected K, the common weight δ, full chord paths, actual branes or tracks, and original coefficient characters. Seed constructors of PaperContinuation are not additional counted problems. For fixed K, the shifts escape its fixed collars; for H_tau,n they must also escape the moving transition windows. Keep the same subsequence and concentration set when constructing subsequent levels. This is a local passage theorem, not an endpoint compactification. For fixed K, P_- and P_+ denote its exact output and input end data on s≤0 and s≥1 respectively.",
        "evidence": "Open. ContinuationData.ExactOnStripData and escaping_end_window_of_admissible identify the equation on exact windows; they do not supply compact image control for arbitrary data or identify arbitrary moving tracks. Extraction and boundary bootstrapping on those same windows remain required."
      },
      "reason": "Exactness of coefficients alone does not control moving boundary conditions or escape in a noncompact target; H_tau collars move with tau."
    },
    {
      "id": "continuation-analysis--end-level-removable-singularities",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The map has image in the fixed compact confinement set, finite original energy, the stated actual boundary conditions, and the same nondegenerate endpoint data. Use the same extracted map and subsequence; removal fills punctures and does not discard concentrated bubble classes."
      },
      "reason": "Supply the confinement hypothesis and retain the actual extracted map."
    },
    {
      "id": "continuation-analysis--end-level-chord-ends",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The map has image in the fixed compact confinement set, finite original energy, the stated actual boundary conditions, and the same nondegenerate endpoint data. Use the same extracted map and subsequence; removal fills punctures and does not discard concentrated bubble classes."
      },
      "reason": "Finite-energy asymptotics on the cylindrical target require the retained confinement and endpoint hypotheses."
    },
    {
      "id": "continuation-maps--small-energy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. All solutions lie in the retained compact confinement set; coefficient and moving-boundary chart bounds are for this fixed K. No uniformity over an unbounded auxiliary-parameter space is asserted."
      },
      "reason": "Restrict the estimate to the actual retained data and confinement."
    },
    {
      "id": "continuation-maps--central-equation-passage",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The sequence has uniformly bounded original energy and image in the same compact confinement set. This passage is for fixed K, without translation of its central region."
      },
      "reason": "Make the compactness hypotheses explicit and distinguish fixed-K passage from varying homotopies."
    },
    {
      "id": "continuation-maps--central-removable-singularities",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The map has image in the fixed compact confinement set, finite original energy, the stated actual boundary conditions, and the same nondegenerate endpoint data. Use the same extracted map and subsequence; removal fills punctures and does not discard concentrated bubble classes."
      },
      "reason": "Supply confinement and preserve concentration accounting."
    },
    {
      "id": "continuation-maps--central-level-chord-ends",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The map has image in the fixed compact confinement set, finite original energy, the stated actual boundary conditions, and the same nondegenerate endpoint data. Use the same extracted map and subsequence; removal fills punctures and does not discard concentrated bubble classes."
      },
      "reason": "Use the actual confined finite-energy limit and its identical endpoints."
    },
    {
      "id": "continuation-maps--ordered-levels",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected K, fixed full outer chords and energy bound B, every sequence of native K-strips with energy at most B admits one subsequence with a central level at shift zero and finitely many ordered autonomous levels escaping into the two exact end collars. Distinct end centres separate by distances tending to infinity. Each level has a finite concentration set and the appropriate C^∞ local convergence off that set; the limit maps have finite original energy, with the sum of their energies at most B. A constant χ>0 depending on the retained data bounds below the energy cost of every additional end centre, so there are at most B/χ such centres, and windows escaping all selected centres have energy tending to zero.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The central level is retained even when stationary. Extra stationary end levels are suppressed unless needed to carry concentration, and disappear after bubbling is excluded. No finite set Z may be padded with arbitrary nonconcentration points; all later matching and class accounting use this one selection."
      },
      "reason": "The extraction must provide finite-energy limit maps and actual concentration sets, not just off-Z convergence."
    },
    {
      "id": "continuation-maps--level-chord-matching",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Complete the very same selected finite-energy levels of continuation-maps--ordered-levels; use their original full chords, not only chord endpoints."
      },
      "reason": "Matching must retain the selected levels and complete chord paths."
    },
    {
      "id": "continuation-maps--level-class-conservation",
      "verdict": "revise",
      "fields": {
        "statement": "For each bounded-energy sequence of a required fixed-K problem, after one further subsequence of its matched ordered levels, its original relative class eventually equals the sum of the classes of those levels and of the actual bubble trees supplied by continuation-maps--bubble-extraction. Boundary bubbles use the actual frozen boundary brane and structure. For moving comparisons this equality is transported through the retained fixed-boundary collars and endpoint caps before applying Maslov or area evaluation.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Use the same levels, bubble witnesses, moving-label transport, full intermediate chord paths and signed cap conventions. An arbitrary positive-area class is not a substitute for an extracted bubble.",
        "needs": [
          "continuation-maps--level-chord-matching",
          "continuation-maps--bubble-extraction",
          "signed-classes",
          "native-labelled-square",
          "capped-weights--continuation-moving-track-labels",
          "cylindrical-continuation-energy--class-identification"
        ]
      },
      "reason": "The draft supplies positive-area classes without extracting actual permitted bubbles or identifying the moving-boundary Maslov class."
    },
    {
      "id": "continuation-maps--chain-index-identity",
      "verdict": "revise",
      "fields": {
        "statement": "For a required fixed-K problem, a native K-strip v and a matched chain with the same full outer chords consisting of one K-strip w and autonomous endpoint strips u_i, ind(v)-ind(w)-Σ_i ind(u_i) equals the Maslov index of their relative-class difference. Use the original relative class for compact fixed-boundary data and the retained collared/capped relative class for moving data; matched intermediate cap contributions cancel.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Every index is that of the retained state operator at the same δ. The actual-index-attachment contract must be instantiated for the compact problems as well as the moving problems; no index is inferred from onto-ness alone.",
        "needs": [
          "cylindrical-comparison--actual-index-attachment",
          "local-index-gluing--proper-stage",
          "local-index-gluing--base-stage",
          "cross-block-bubbles--relative-chain-energy-index",
          "end-blocks",
          "continuation-analysis--fredholm"
        ]
      },
      "reason": "This index identity is independent of extraction; moving-label homology alone does not define the geometric Maslov difference."
    },
    {
      "id": "continuation-maps--index-zero-single-level",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage."
      },
      "reason": "Same selected scope; no seed endpoint regularity is supplied."
    },
    {
      "id": "continuation-maps--unbroken-limit-convergence",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage."
      },
      "reason": "Same selected scope; no seed endpoint regularity is supplied."
    },
    {
      "id": "continuation-maps--index-one-level-control",
      "verdict": "revise",
      "fields": {
        "statement": "For every sequence in a required full index-one K fibre, the matched ordered extraction has no bubbles and, after suppressing stationary end levels, consists either of a single index-one K-strip or of one index-zero K-strip and exactly one nonstationary index-one autonomous endpoint strip with isolated translation class.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. All endpoint regularity and index bounds apply to the retained ordinary, base, compact-selected and cylindrical-selected endpoints. No regularity of an unselected seed endpoint is assumed."
      },
      "reason": "Make the alternatives unambiguous and avoid describing the central level twice."
    },
    {
      "id": "continuation-maps--index-one-broken-convergence",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage."
      },
      "reason": "Same selected scope; retain the stated no-neck energy conclusion."
    },
    {
      "id": "continuation-maps--breaking-carrier-finite",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage."
      },
      "reason": "The finite carriers are those of the selected regular endpoints, not unselected seed data."
    },
    {
      "id": "continuation-maps--breaking-preglue",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected continuation problem and allowed breaking b, choose once boundary-compatible chord-flow coordinates at its matched full chord and a smooth cutoff. For all sufficiently large R these define a continuous compactified preglue U_b,R with the original outer chords and boundary conditions, equal to the fixed K-component w on its central region and to u(s+R,t) at a negative breaking or u(s-R,t) at a positive breaking beyond the splice. The splice lies entirely in K's identical autonomous end collar; off it the map solves K's equation.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Fix an allowed breaking b: the same index-zero K-strip w matched, at its negative or positive exact collar, with a fixed representative u of a nonstationary index-one autonomous endpoint class. Only u is translated. Use the one retained preglue, frames, phase and correction family throughout; thresholds may be increased without reselecting them. Coordinates must accommodate the full time-dependent matched chord and both boundary branes; one ordinary target chart is not assumed to cover an arbitrary chord."
      },
      "reason": "Retain a standard physical splice without imposing an unnecessary cutoff position or replacing a full chord by an intersection point."
    },
    {
      "id": "continuation-maps--breaking-uniform-frames",
      "verdict": "revise",
      "fields": {
        "statement": "For each allowed breaking, retain one family of boundary-compatible spatial tubes and framed physical sections F_b,R about the preglues, with tube radius and background bounds fixed before R. The source is the published StripW1p δ planes 4 on the original s-coordinate and the target is StripLp 4; on smooth states the section is exp(δ|s|) times the framed original K residual. The full endpoint paths and physical boundary tracks are those of K.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. The weight is centred at the fixed original s=0, as in RetainedNativeChart.physical_residual. Any alternative neck-dependent norm requires proved transport back to this completion; no such equivalence is assumed. The same chosen family is used in the continuity, inverse and nonlinear estimates."
      },
      "reason": "The published continuation chart fixes the completion and weight function; naming δ alone leaves an analytic ambiguity."
    },
    {
      "id": "continuation-maps--breaking-preglue-error",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Use the same selected scope and the explicitly fixed original norm."
    },
    {
      "id": "continuation-maps--breaking-neck-continuous-frames",
      "verdict": "merge",
      "into": "continuation-maps--breaking-equation-continuity",
      "reason": "This is a local trivialization step of one continuous family of restored sections; no independent downstream obligation needs a separately selected frame family."
    },
    {
      "id": "continuation-maps--breaking-source-identifications",
      "verdict": "merge",
      "into": "continuation-maps--breaking-equation-continuity",
      "reason": "This is a local trivialization step of the same continuous section family; remove the unexplained global fibre isometry."
    },
    {
      "id": "continuation-maps--breaking-equation-continuity",
      "verdict": "revise",
      "fields": {
        "title": "Make the retained continuation sections continuous in the neck",
        "statement": "For each allowed breaking and each base neck a, the same retained tube/section family admits local bounded source and target trivializations g_a,R and h_a,R, equal to the identity at a, in which the physical tube readout is continuous in the native compactified-map topology and h_a,R⁻¹ F_b,R g_a,R varies continuously in C¹ on a fixed source ball. The trivializations preserve the boundary trace spaces and the original weight, with fibre maps, inverses and first source derivatives continuous in the bounded-function norm.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase.",
        "needs": [
          "continuation-maps--breaking-uniform-frames",
          "continuation-maps--breaking-preglue",
          "continuation-analysis--sections",
          "continuation-analysis--end-jets"
        ],
        "evidence": "Open. RetainedNativeChart in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean specifies the original weighted physical section. The ordinary neck-frame, source-identification and equation-continuity actions are templates only. The continuation family must supply these compatible local trivializations for its own retained tubes."
      },
      "reason": "Merge the subordinate continuity constructions; do not require one fibre isometry shared across different ambient models."
    },
    {
      "id": "continuation-maps--breaking-nonlinear-remainder",
      "verdict": "revise",
      "fields": {
        "statement": "For each required selected K there are ρ>0 and C≥0 such that, for every allowed breaking b and sufficiently large R, the retained section F_b,R is defined on the closed source ball of radius ρ and its remainder N_b,R(x)=F_b,R(x)-F_b,R(0)-DF_b,R(0)x satisfies ‖N_b,R(x)-N_b,R(y)‖≤C(‖x‖+‖y‖)‖x-y‖ there. The constants are uniform over the finite retained breaking carrier and neck lengths.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Norms and value readout are those of breaking-uniform-frames. This is a theorem for the actual retained tubes and physical coefficients, not for arbitrary nonlinear tubes controlled only by their centre first jets."
      },
      "reason": "The original quantifier over all framed sections is stronger than the supplied bounds justify and is not required."
    },
    {
      "id": "continuation-maps--breaking-phase-slice",
      "verdict": "revise",
      "fields": {
        "statement": "For every allowed breaking b of a required continuation problem, with end level u, there are, fixed before the neck length, a physical phase of u — a smooth covector field β along u, compactly supported in the open strip, with ∫β(∂_s u)=1, defining through the tubular coordinates of u a continuous phase Φ on strip maps near u — and a neck N such that for every R≥N there is a nonzero continuous linear functional λ_R on the source of the retained restored equation: for every state in its coordinate region, Φ of its map translated back by the shift of u, by −R at the negative end or +R at the positive end, equals λ_R of the state. The kernel K_R is closed of codimension one, and λ_R composed with the local gauges of continuation-maps--breaking-equation-continuity varies continuously in the dual norm.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase.",
        "needs": [
          "continuation-maps--breaking-equation-continuity"
        ]
      },
      "reason": "Keep the one physical phase and redirect its gauges to the merged continuous-section construction."
    },
    {
      "id": "continuation-maps--breaking-sliced-inverse",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Use the original endpoint operator at the same δ and prove its compatibility with the spliced operator. The K-component is regular of index zero; the endpoint component is regular of index one with geometric translation kernel. mixed-regularity--hamiltonian-chart-transfer proves onto-ness only, and cylindrical-test-curves--selection-conjugacy is directional; neither supplies an unproved index or arbitrary inverse conjugacy.",
        "needs": [
          "continuation-maps--breaking-phase-slice",
          "continuation-maps--breaking-uniform-frames",
          "continuation-maps--breaking-carrier-finite",
          "continuation-regularity",
          "continuation-analysis--fredholm",
          "mixed-regularity",
          "mixed-regularity--base-stage",
          "strip-compactness--isolated-index-one",
          "cylindrical-test-curves--all-strip-regularity",
          "cylindrical-test-curves--end-data-regularity",
          "end-blocks",
          "mixed-regularity--hamiltonian-chart-transfer",
          "cylindrical-test-curves--selection-conjugacy"
        ]
      },
      "reason": "A uniform inverse is needed, but the residual estimate is not its prerequisite and the cited transfers do not assert index preservation."
    },
    {
      "id": "continuation-maps--breaking-coherent-corrections",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Retain one correction family on the actual finite selected carriers."
    },
    {
      "id": "continuation-maps--breaking-smooth-recovery",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Recover the literal selected correction; retain this independent regularity conclusion."
    },
    {
      "id": "continuation-maps--breaking-physical-equation",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "The pointwise equation is an independent conclusion about the same recovered map."
    },
    {
      "id": "continuation-maps--breaking-finite-energy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Retain integrability as an independent conclusion on the same recovery."
    },
    {
      "id": "continuation-maps--breaking-native-continuity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase.",
        "needs": [
          "continuation-maps--breaking-coherent-corrections",
          "continuation-maps--breaking-equation-continuity",
          "continuation-maps--breaking-smooth-recovery"
        ]
      },
      "reason": "Use the same family and the merged local trivializations."
    },
    {
      "id": "continuation-maps--breaking-physical-jets",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Keep whole-sequence convergence of the same physical recoveries."
    },
    {
      "id": "continuation-maps--breaking-energy-convergence",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Keep energy convergence and its class/curvature proof; do not replace it by exact finite-neck addition."
    },
    {
      "id": "continuation-maps--breaking-recovered-index-one",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Prove the full preglue derivative has index one from its codimension-one slice isomorphism, continue that Fredholm index to the small corrected zero, and identify it with the original retained continuation index at the literal recovered map. This identification is part of this action; onto-only chart transfer does not prove it."
      },
      "reason": "The linear gluing route requires an explicit same-map index identification."
    },
    {
      "id": "continuation-maps--breaking-injectivity",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Keep direct map injectivity; no continuation translation quotient is introduced."
    },
    {
      "id": "continuation-maps--breaking-local-fullness",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Use the same native index-one fibre and retained recovery curve."
    },
    {
      "id": "continuation-maps--breaking-compact-escape",
      "verdict": "drop",
      "reason": "Redundant after continuation-maps--breaking-limit-uniqueness: jet/energy convergence to a genuine breaking excludes any native interior subsequential limit. FaceCollars assembly needs no additional escape action."
    },
    {
      "id": "continuation-maps--breaking-collar",
      "verdict": "revise",
      "fields": {
        "statement": "For each required selected K and full outer chord pair, the retained recovery maps R↦g_b,R, after increasing their thresholds and using a reciprocal-neck parameter, define FaceCollars for the native index-one fibre and its finite allowed breaking carrier. Thus each punctured collar is an open embedding, and its extension by its own breaking is the canonical half-interval collar in this same FaceCollars.Space.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. FaceCollars.Space is formed from these actual open collars; this action does not assume the compactification parent. Identification with strip-level convergence is breaking-coverage and global compactness is the compactification parent's assembly.",
        "needs": [
          "continuation-maps--breaking-local-fullness",
          "continuation-maps--breaking-native-continuity",
          "continuation-maps--breaking-carrier-finite"
        ],
        "evidence": "Open. FaceCollars and FaceCollars.closedCollar in JainFirst/Unconditional/Gluing/CollarAssembly.lean construct the collar space from actual open interval parametrizations. The continuation punctured collars must first be established from the same recovered maps."
      },
      "reason": "Construct collars before using them to prove that the formal boundary is the actual compactification boundary."
    },
    {
      "id": "continuation-maps--breaking-value-uniqueness",
      "verdict": "revise",
      "fields": {
        "statement": "For each required selected K and its retained correction family there are ν>0 and a neck threshold such that every zero of the same restored section, in its coordinate region and one-phase slice, whose continuous coordinate values have sup norm at most ν equals the retained correction x_b,R.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. The absorption estimate must be proved in the fixed original completion. Its intermediate norm bound is part of the proof of this uniqueness statement, not an additional output."
      },
      "reason": "Keep value-small uniqueness; the displayed norm bound was an internal proof step."
    },
    {
      "id": "continuation-maps--breaking-slice-closeness",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Assemble the same phase-normalized necks, whole-strip closeness, weighted coordinate readback and reverse equation supplied by the named inputs; no new tube or correction is selected.",
        "needs": [
          "continuation-maps--breaking-phase-normalization",
          "continuation-maps--breaking-preglue-closeness",
          "continuation-maps--breaking-nearby-coordinates",
          "continuation-maps--breaking-native-zero-readback",
          "continuation-maps--breaking-phase-slice"
        ]
      },
      "reason": "The original child hid phase fitting, global closeness, boundary traces, weighted membership and reverse equation readback."
    },
    {
      "id": "continuation-maps--breaking-coverage",
      "verdict": "revise",
      "fields": {
        "statement": "For each allowed breaking b and every sequence v_n in the native index-one K fibre, v_n converges to b at strip level if and only if, for every R₁ larger than the collar threshold, v_n eventually lies in {g_b,R : R>R₁}. Here strip-level convergence means C^∞ local convergence to the unshifted K-component and the translated autonomous component, together with convergence of total energy to their sum.",
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. This is the boundary convergence identity for the same collar space. It is proved before compactness and must hold for every collar tail, not merely one neighbourhood.",
        "needs": [
          "continuation-maps--breaking-collar",
          "continuation-maps--breaking-value-uniqueness",
          "continuation-maps--breaking-slice-closeness",
          "continuation-maps--breaking-physical-jets",
          "continuation-maps--breaking-energy-convergence"
        ]
      },
      "reason": "Compactification needs equivalence with every collar tail; the draft states only one-way coverage by one tail."
    },
    {
      "id": "capped-weights--continuation-coherent-class-addition",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase."
      },
      "reason": "Attach classes to the actual same-map recoveries on the selected problems."
    },
    {
      "id": "capped-weights--continuation-moving-track-labels",
      "verdict": "revise",
      "fields": {
        "statement": "Let r be the literal reassembly from the edge-first cylindrical ambient to ℂ×(Dart E→UnitSphere), and let L be the inverse image under r of imageCylinderLabel for the retained Hamiltonian image P'. For every planar profile γ, cobordismFixedBoundaryLower γ (compactSupport edge P') is contained in L. Thus each retained K or H_tau solution has its same compactified map as a square with the fixed coefficient labels L and the original upper support.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The reassembly is r((z,p_edge),p_remaining)=(z,assemble edge (p_edge,p_remaining)). This enlarges only the coefficient label; it does not replace the moving Lagrangian analytic boundary condition, the equation, the weight or the physical map. The statement applies to both comparison directions, every relative-homotopy track, and their limit profiles.",
        "evidence": "Open. movingLowerTrack in JainFirst/Unconditional/ContinuationData/Interfaces.lean has the displayed compactSupport form. imageCylinderLabel and imageTestCurve_subset_cylinder in JainFirst/Pairwise/NativeImageCylinderCoefficients.lean supply the full-dart coefficient label. The actual reassembly/pullback and same-map coefficient-class attachment remain required."
      },
      "reason": "The two ambients are not definitionally identical; the larger coefficient label must not become a new analytic brane."
    },
    {
      "id": "capped-weights--continuation-parameter-class-addition",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected H_tau and each of its actual recovery collars, sufficiently near that collar's boundary face the original labelled class of the recovered strip equals the sum of its matched component classes. At the identity face this is the class of its stationary identity solution; at the infinite-neck face it is the sum of the two fixed selected K classes; at an interior end breaking it is the sum of the H_tau0 component and the autonomous endpoint component.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Use the same selected relative family, coefficient-label transport, full matched paths and recovery maps. Near the identity means tau↓0; near composition means tau→∞; near an interior end breaking means gluing length R→∞ with tau_R→tau0. No new collar or component is chosen.",
        "needs": [
          "continuation-homotopies--identity-collar",
          "continuation-homotopies--composition-smooth-recovery",
          "continuation-homotopies--composition-physical-equation",
          "continuation-homotopies--composition-finite-energy",
          "continuation-homotopies--composition-physical-jets",
          "continuation-homotopies--end-breaking-smooth-recovery",
          "continuation-homotopies--end-breaking-physical-equation",
          "continuation-homotopies--end-breaking-finite-energy",
          "continuation-homotopies--end-breaking-physical-jets",
          "capped-weights--continuation-moving-track-labels",
          "signed-classes",
          "native-labelled-square"
        ],
        "evidence": "Open. sewClass_eq_add in JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean handles literal concatenations. One must identify the classes of the actual retained recovery maps at all three kinds of homotopy face; the identity face is a local class-preservation statement, not a long-neck splice."
      },
      "reason": "The draft omitted dh+hd faces and used a long-neck quantifier at the identity face; use actual recovery inputs rather than the whole gluing parent."
    },
    {
      "id": "transverse-test-image--continuation-fibre-topology",
      "verdict": "drop",
      "reason": "After the compactification parent's corrected FaceCollars assembly, its compact Hausdorff half-line manifold and exact boundary are already proved there; duplicating that assertion downstream is unnecessary."
    },
    {
      "id": "transverse-test-image--continuation-class-local-constancy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage."
      },
      "reason": "Use the same selected endpoints, native topology and coefficient-label transport."
    },
    {
      "id": "transverse-test-image--continuation-boundary-count",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected compact or moving continuation problem and full outer chord pair, the sum over the allowed breakings of the index-one K fibre of the product of the original continuation weight of its K-component and the original autonomous weight of its endpoint component is zero in the retained characteristic-two field.",
        "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Apply the same multiplicative labelled evaluation to every component and restrict it to the actual endpoint complexes. Class constancy holds along each arc and the recovery class identity identifies its endpoint weights. This one cancellation theorem serves both independent-data compact maps and moving comparison maps.",
        "needs": [
          "continuation-maps--one-dimensional-compactification",
          "transverse-test-image--continuation-class-local-constancy",
          "capped-weights--continuation-coherent-class-addition",
          "transverse-test-image--continuation-sewing-weight",
          "transverse-test-image--continuation-weight",
          "cylindrical-comparison--autonomous-continuation-weights"
        ],
        "evidence": "Open. stageContinuationWeight_sew in JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean proves compact sewing, and Strip.toContinuation_polygonClass in JainFirst/Pairwise/ContinuationNativeLabelledClass.lean preserves autonomous classes. The same coefficient-label evaluation is used for moving problems. Cancellation requires the actual compactified one-manifold, local class constancy and recovery class addition."
      },
      "reason": "Avoid two proofs of the same weighted-boundary cancellation; E supplies the cylindrical autonomous-weight reading."
    },
    {
      "id": "continuation-homotopies--parameter-limit-classes",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-homotopies--parameter-level-chord-matching",
          "continuation-homotopies--parameter-bubble-extraction",
          "cylindrical-continuation-energy--class-identification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "Use the same fixed coefficient-label transport as the fixed-K comparisons and homotopy collars."
    },
    {
      "id": "continuation-homotopies--parameter-weight-constancy",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps",
          "continuation-analysis--parameter-data",
          "continuation-homotopies--parameter-compactification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "Use the same fixed coefficient-label transport throughout the relative homotopy."
    },
    {
      "id": "cylindrical-comparison--autonomous-continuation-weights",
      "verdict": "revise",
      "fields": {
        "needs": [
          "end-blocks",
          "transverse-test-image--continuation-weight",
          "trace-character",
          "lower-cylinder-weight",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "This is a weight identity before counting; it need not wait for construction of the continuation operator."
    },
    {
      "id": "cylindrical-comparison--comparison-chain-maps",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps",
          "transverse-test-image--continuation-boundary-count",
          "cylindrical-comparison--autonomous-continuation-weights",
          "end-blocks"
        ]
      },
      "reason": "Reuse D's common weighted-boundary cancellation; the remaining task is its reading as the two actual matrix equations."
    }
  ],
  "accept_all_others": true,
  "parents": [
    {
      "id": "continuation-analysis--endpoint-compactness",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [
        "ordinary-low-dimensional-compactification"
      ],
      "parent_note": "The required autonomous limits are identified with the same retained regular endpoint fibres; in total expected dimension at most one, their nonstationary components have index one and the required endpoint compactness is supplied by strip-compactness and end-blocks, not ordinary index-two compactification.",
      "reason": "Keep both proposed existing finiteness inputs. Seed regularity is not supplied; equation, full chord, index and weight identifications must retain the identical endpoint objects."
    },
    {
      "id": "continuation-maps--zero-dimensional-compactness",
      "add_children": [
        {
          "id": "continuation-maps--bubble-extraction",
          "title": "Extract actual bubbles at continuation concentration points",
          "statement": "For every bounded-energy sequence of a required fixed-K problem, the concentration points in its retained ordered levels admit, on one further subsequence, finite trees of nonconstant holomorphic sphere or disc bubbles obtained by rescaling the original maps. Each disc has the actual boundary brane and almost complex structure frozen at its attaching point; each nonconstant bubble has positive area. The extraction retains the attachment and class data used by level-class-conservation.",
          "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. Work in the same compact confinement set. Include concentration on the central K level and on exact autonomous end windows. Keep every selected level and use one common subsequence; a rescaled limit equation alone is not existence of a bubble.",
          "needs": [
            "continuation-maps--ordered-levels",
            "continuation-maps--small-energy",
            "continuation-analysis--end-window-passage",
            "cylindrical-window"
          ],
          "evidence": "Open. exists_continuation_blowup_centers_of_concentrated_mass locates centres and continuationAffineRescaled_chart_limit_equation identifies the equation of a supplied limit. Actual bubble extraction, boundary removal and finite-tree accounting on the retained maps are still required.",
          "files": [
            "JainFirst/Pairwise/HamiltonianImageContinuationConcentration.lean",
            "JainFirst/Pairwise/HamiltonianImageContinuationRescaling.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/HamiltonianImageContinuationConcentration.lean",
              "exists_continuation_blowup_centers_of_concentrated_mass",
              "Supporting centre-selection theorem; actual bubble extraction remains Open."
            ],
            [
              "JainFirst/Pairwise/HamiltonianImageContinuationRescaling.lean",
              "continuationAffineRescaled_chart_limit_equation",
              "Identifies the equation of a supplied rescaled limit; does not construct that limit."
            ]
          ],
          "manuscript": "Manuscript §3, lines 795–800 and 873–880; §3.1, lines 1422–1434; the cited standard bubbling compactness argument.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "continuation-maps--bubble-extraction"
      ],
      "needs_remove": [],
      "parent_note": "This action assembles the same-subsequence continuation extraction, actual bubble/class accounting, index-zero exclusion and native unbroken convergence; none of those steps is replaced by ordinary-strip compactness.",
      "reason": "The draft lacked actual bubble extraction between concentration and the negative-index argument."
    },
    {
      "id": "continuation-maps--one-dimensional-compactification",
      "add_children": [
        {
          "id": "continuation-maps--breaking-limit-uniqueness",
          "title": "Identify continuation limits uniquely",
          "statement": "For a fixed required K and full outer chord pair, a sequence in its native index-one fibre has at most one limit in the disjoint union of that native fibre and its allowed breaking carrier, using native compactified-map convergence at interior points and C^∞ strip-level convergence with total-energy convergence at breakings. Equality of broken limits means equality of the K component and equality of the autonomous component modulo its translation.",
          "assumptions": "Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage. The K component is never quotiented or translated. Use the same full middle chord and suppress stationary redundant end levels. This includes exclusion of simultaneous native-interior and broken limits.",
          "needs": [
            "continuation-maps--index-one-broken-convergence",
            "continuation-maps--unbroken-limit-convergence",
            "continuation-analysis--end-level-chord-ends"
          ],
          "evidence": "Open. StripBrokenConverges is the autonomous template. FaceCollars.t2Space requires uniqueness of the specified convergence limits; continuation extraction and a list of formal faces do not supply this hypothesis.",
          "files": [
            "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean",
            "JainFirst/Unconditional/Gluing/CollarAssembly.lean"
          ],
          "checks": [
            [
              "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean",
              "StripBrokenConverges",
              "Autonomous convergence template; continuation uniqueness remains Open."
            ],
            [
              "JainFirst/Unconditional/Gluing/CollarAssembly.lean",
              "t2Space",
              "Requires uniqueness of the specified convergence limits to prove Hausdorffness."
            ]
          ],
          "manuscript": "Manuscript §3, lines 873–880 and §3.1, lines 1427–1434: the compactified one-manifold with its actual breaking ends.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "continuation-maps--breaking-limit-uniqueness",
        "continuation-maps--boundary-gluing"
      ],
      "needs_remove": [],
      "parent_note": "Apply FaceCollars.exists_compactification to the same native index-one fibre, finite breaking carrier, recovery collars with their convergence identity, unique limits and extracted subsequences; the result includes the compact Hausdorff one-manifold and its exact boundary.",
      "reason": "Extraction with formal faces is not yet a topological compactification. This corrects the dependency direction and subsumes the proposed downstream fibre-topology child."
    },
    {
      "id": "continuation-maps--boundary-gluing",
      "add_children": [
        {
          "id": "continuation-maps--breaking-phase-normalization",
          "title": "Normalize the autonomous phase near a continuation breaking",
          "statement": "For every native index-one sequence converging at strip level to an allowed breaking b with end centres a_n, there are necks R_n→∞ with R_n-|a_n|→0 such that the retained physical phase of u vanishes on the end readback of v_n, namely v_n(s-R_n,t) for a negative breaking and v_n(s+R_n,t) for a positive breaking.",
          "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. The phase is the one fixed in breaking-phase-slice and the limiting autonomous representative is unchanged. The central continuation map is not translated.",
          "needs": [
            "continuation-maps--breaking-phase-slice",
            "continuation-maps--index-one-broken-convergence"
          ],
          "evidence": "Open. OriginalPairPhysicalPhaseSlices supplies the ordinary two-phase template, not this one-phase continuation normalization.",
          "files": [
            "JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlices.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeOrdinaryPhysicalPhaseSlices.lean",
              "OriginalPairPhysicalPhaseSlices",
              "Ordinary two-phase template; the continuation normalization remains Open."
            ]
          ],
          "manuscript": "Manuscript §3.1, lines 1427–1434: uniqueness and coverage of the gluing end.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-maps--breaking-preglue-closeness",
          "title": "Control nearby strips on the whole continuation preglue",
          "statement": "For every sequence converging to b and the necks R_n chosen by breaking-phase-normalization, the sup-distance on the entire compactified square between v_n and the same retained preglue U_b,R_n tends to zero.",
          "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Local convergence on the components is insufficient: this statement includes the complete joining neck and both outer tails, using the energy-convergence clause of strip-level convergence.",
          "needs": [
            "continuation-maps--breaking-phase-normalization",
            "continuation-maps--breaking-preglue",
            "continuation-maps--index-one-broken-convergence",
            "continuation-analysis--end-jets"
          ],
          "evidence": "Open. StripBrokenConverges records component and total-energy convergence in the autonomous case. Whole-strip confinement and comparison with the actual continuation preglue remain to be proved.",
          "files": [
            "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean"
          ],
          "checks": [
            [
              "JainFirst/Unconditional/Gluing/StripBrokenConvergence.lean",
              "StripBrokenConverges",
              "Template for component and energy convergence, not whole-pre-glue closeness."
            ]
          ],
          "manuscript": "Manuscript §3.1, lines 1427–1434: collar coverage.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-maps--breaking-boundary-traces",
          "title": "Identify the boundary traces in continuation preglue tubes",
          "statement": "For each retained breaking tube, after a uniform radius restriction and an eventual neck threshold, a point in either boundary tube slice lies on the actual K boundary brane at that source position if and only if its inverse tube coordinate belongs to the retained trace plane.",
          "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. The radius is independent of the neck. Use the same moving tracks and the same tubes; the reverse implication is not assumed from the forward boundary condition.",
          "needs": [
            "continuation-maps--breaking-uniform-frames"
          ],
          "evidence": "Open. RetainedNativeChart.full_sides and the tangent clauses describe the original solution charts. They do not prove this converse trace property for continuation preglue tubes.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "Solution-chart boundary data; the preglue converse trace assertion remains Open."
            ]
          ],
          "manuscript": "Manuscript §3.1, lines 1427–1434: native-to-chart coverage of the gluing end.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-maps--breaking-nearby-coordinates",
          "title": "Read nearby continuation strips in the retained weighted source",
          "statement": "For every retained breaking family there are η>0, C>0 and a neck threshold such that any native K-strip with the same full ends whose compactified map has sup-distance d<η from U_b,R is the tube map of a state y in the coordinate region of that same StripW1p δ source, with continuous coordinate values of sup norm at most C d.",
          "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Use the literal inverse tube coordinates, their two trace conditions and original end decay. No bound on the weighted norm of y is inferred from C⁰ closeness.",
          "needs": [
            "continuation-maps--breaking-uniform-frames",
            "continuation-maps--breaking-boundary-traces",
            "continuation-analysis--end-jets"
          ],
          "evidence": "Open. exists_stripW1p_of_coordinateJet_bound constructs weighted states from coordinate fields with proved jet bounds. Uniform inverse coordinates and those bounds for arbitrary nearby continuation strips remain required.",
          "files": [
            "JainFirst/Native/StripAnalysis/CoordinateJetControl.lean"
          ],
          "checks": [
            [
              "JainFirst/Native/StripAnalysis/CoordinateJetControl.lean",
              "exists_stripW1p_of_coordinateJet_bound",
              "Builds weighted states after the actual coordinate jet bounds are supplied."
            ]
          ],
          "manuscript": "Manuscript §3.1, lines 1427–1434: coverage in the original weighted chart.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-maps--breaking-native-zero-readback",
          "title": "Read native continuation solutions as preglue-section zeros",
          "statement": "For any sufficiently long retained breaking preglue, every state y in its coordinate region whose literal tube map is a native solution of K satisfies F_b,R(y)=0 in the retained L⁴ target.",
          "assumptions": "Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Prove the reverse readback for the actual restored section, including its nonzero centre residual. Forward recovery at the selected correction does not imply this statement.",
          "needs": [
            "continuation-maps--breaking-uniform-frames",
            "continuation-analysis--sections"
          ],
          "evidence": "Open. RetainedNativeChart.physical_residual gives the physical section identity in solution-centred charts. Its extension and reverse zero readback at the continuation preglues remain required.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "The solution-centred physical residual identity does not supply the preglue reverse readback."
            ]
          ],
          "manuscript": "Manuscript §3.1, lines 1427–1434: uniqueness and coverage for the full continuation equation.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [],
      "needs_remove": [
        "continuation-maps--one-dimensional-compactification"
      ],
      "parent_note": "Construct the same punctured recovery collars and their strip-level tail-convergence identity first, using their canonical FaceCollars.Space; the compactification action then supplies global compactness and Hausdorffness from these collars and unique limits.",
      "reason": "Do not assume the compactification that these collars must help construct. Split the independent native-to-chart obligations hidden in slice-closeness; merge only the redundant continuity infrastructure."
    },
    {
      "id": "capped-weights--continuation-broken-class",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [],
      "parent_note": "Assemble the fixed-K recovery class identity, the common coefficient-label transport, and the H_tau class identity at identity, composition and interior end-breaking faces, retaining all original maps and matched full chords.",
      "reason": "Keep one owner for class addition on every homotopy collar; do not duplicate it in E."
    },
    {
      "id": "transverse-test-image--independent-weighted-map",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [
        "capped-weights--continuation-broken-class"
      ],
      "parent_note": "Read the common fixed-K weighted boundary cancellation as the chain-map equation for the already constructed count operator, using canonical-stage-count and end-blocks to identify the two endpoint differentials.",
      "reason": "The proposed existing inputs are correct. Use fixed-K class addition through the boundary-count child; this parent need not wait for H_tau class addition."
    },
    {
      "id": "cylindrical-comparison--identify-triangular-complex",
      "add_children": [],
      "needs_add": [],
      "needs_remove": [
        "transverse-test-image--independent-weighted-map"
      ],
      "reason": "Cross-cluster pruning: the selected moving chain maps and triangular complex are supplied by E's own children and retained end blocks; compact independent-data comparison is consumed by identify-end-complexes."
    }
  ],
  "doubts": [
    {
      "cluster": "A",
      "doubt": "General scope; node uniformity",
      "decision": "One common statement may cover S, proper stages and the base only through their actual retained adapters. Fixing a node for a quotient collar is legitimate, but does not discharge uniform-right-inverse's explicit all-node contract or authorize changing that held action."
    },
    {
      "cluster": "A",
      "doubt": "Norm choice; nonlinear 1(a–c)",
      "decision": "Stay neutral. Replace the norm commitment by: 'Construct and retain the completed W^{1,4} face source and L⁴ residual target, with the original traces and end weight, in the same explicitly specified norms used by the actual geometric splice inverse; all subsequent estimates concern this one section family and disc representative.' Do not assert conformal/unscaled equivalence. In the frame, coefficient, residual, source-gauge and slice-inverse children, replace 'conformal' and the prescribed rescaled frame by 'the retained source/target norms and source frame'. Prove the value bound and nonlinear/absorption engines in those spaces. The raw derivative 2/ε does not rule out every unscaled chart argument. The face-section dependency of the inverse must be coordinated without editing its held record."
    },
    {
      "cluster": "A",
      "doubt": "Corrections 2(a–d)",
      "decision": "Keep the two geometric parameters, node and scale, with a proved rank-two phase calibration on the same preglue; the stationary strip contributes no translation kernel. A smoothing-index theorem does not prove the preglue operator's index. Merge the frame/source-gauge continuity proof steps into one compatible continuous-section construction. Keep smoothness, physical equation and finite energy as separate conclusions on the same correction."
    },
    {
      "cluster": "A",
      "doubt": "Collar 3(a–b); shared physical jets",
      "decision": "Class, index and nonstationarity can remain separate when independently consumed; their short proofs do not make them different constructions. A shared corrected-disc jet-convergence obligation is missing: the same recovered maps must converge in every derivative on principal compact sets away from the node and, after the retained insertion rescaling, on disc compact sets. Use it for disc injectivity and B's forward FullConverges; C⁰ smoothing alone is insufficient."
    },
    {
      "cluster": "A",
      "doubt": "Coverage 4; Sobolev realization",
      "decision": "Keep converse native convergence, slice closeness and value-small uniqueness distinct. The required geometry is C's actual native-geometry bridge. Generalizing StripW1p-specific coverage/absorption is real work if a different completion is chosen; do not hide it as formal assembly. B's disc Sobolev realization must explicitly transport the retained source frame, not infer admissibility from a conformal target-density inequality."
    },
    {
      "cluster": "A",
      "doubt": "Boundary weight 5(a–e)",
      "decision": "The cbf0f claim explicitly includes pair-square--disc-boundary-weight; do not publish even the proposed new arrow on that held record. Retain the existing compactness-side class-accounting route, rather than adding a second gluing route. Reuse the held base class-stabilization work. The local-S critical-weight result must apply to the same actual limiting witness, and the final boundary-weight statement needs the boundary-to-limit identification; neither universal scope follows merely from the cited theorem name."
    },
    {
      "cluster": "B",
      "doubt": "Held trine action; stage 1(a–e)",
      "decision": "Do not split the held trine action. Keep the converse trace property separate from weighted coordinates; a separate uniform inverse-tube action is unnecessary. Keep the stage scope rather than widening into that claim. Use selected-weight nondegeneracy and the actual base end-jet evidence, not an unstated consequence of ordered-levels. Preserve the literal coefficient-tube/native-chart state conversion and restored offset."
    },
    {
      "cluster": "B",
      "doubt": "Coherence 2(a–c)",
      "decision": "Only topological compatibility is required. Distinct-face separation follows from C's unique-limit theorem and forward collar convergence; point the separation children there rather than reproving uniqueness. No new stage compact-escape action is needed: the shared escape lemma and existing stage jets/energy supply it."
    },
    {
      "cluster": "B",
      "doubt": "Parameter convergence 3(a–c)",
      "decision": "Forward disc FullConverges needs A's corrected-disc jets, class and energy, plus the shared valid disc building; it is not A's C⁰ smoothing statement. All native-interface children must use C's same native-geometry bridge. Reverse parameter convergence must include continuity at the retained finite threshold; it cannot assume an extension beyond the interval actually constructed."
    },
    {
      "cluster": "B",
      "doubt": "Sobolev realizations 4(a–c)",
      "decision": "Keep one realization per genuinely different tube family; the eight clauses define one realization, not eight tasks. Base/proper may share the retained all-stage frame family, with their separate actual gap inputs. The local-S realization is outside the trine slice-closeness claim. For disc collars prove the coordinate/source-frame transport at each scale; no uniform equivalence of distinct proposed norms is available."
    },
    {
      "cluster": "B",
      "doubt": "End acceptance 5(a–b)",
      "decision": "Broken and disc end acceptances are legitimate separate assemblies once all physical, convergence, class and frame clauses are inputs. Multiplicity one uses face-building injectivity; do not create a second injectivity theorem under strip-gluing."
    },
    {
      "cluster": "B",
      "doubt": "Face list 6(a–d)",
      "decision": "Keep one stationary-disc-building construction, shared with C; merge C's duplicate into face-list--stationary-face-buildings, retaining necessary representative independence. Keep base bubble shape here and make C's base-disc limit use it. Extraction and classification of arbitrary given FullConverges limits are different directions. Attach the actual local-S index comparison, and remove the face-list parent's unnecessary dependence on compactification existence. Do not duplicate the held base energy/class conservation work."
    },
    {
      "cluster": "C",
      "doubt": "D1; D14–D15: parent meaning and evidence",
      "decision": "A compact-space statement cannot be replaced by sequential extraction plus a note. Put the actual collar/topology assembly under that parent, with extraction and uniqueness upstream, as in the D correction. The second parent may then supply only genuinely additional identifications. Standard Hausdorffness, finite faces and interior compatibility are real prerequisites despite the manuscript's compressed exposition. Correct stale Open descriptions of already Formalized base coverage without promoting other actions."
    },
    {
      "cluster": "C",
      "doubt": "D2: native geometry",
      "decision": "Use the native geometry read by the counts, or an explicit restriction/identification preserving pairData, labels, classes and topology. Do not silently substitute an independently chosen two-label geometry. Agreement of the two Maslov functions must be proved or checked definitionally."
    },
    {
      "cluster": "C",
      "doubt": "D3–D4: base transport and scoped evidence",
      "decision": "The base product route is the retained route, but requires transport of the same indices, profiles, marks and classes; it is not established by isolated-fibre finiteness. Share B's base shape theorem and the held conservation inputs. For proper stages, cite the proved proper-stage energy/class lemmas inside the child's proof rather than requiring the unrelated unfinished base clauses of the broad parent actions."
    },
    {
      "cluster": "C",
      "doubt": "D5: caps, witnesses and energy threshold",
      "decision": "Prove every cap inequality for the already retained δ; do not shrink δ after regular selection or replace the retained critical-disc witness. The strict A<2π theorem is not a theorem for every index-two sequence. For the concentration-free branch, exists_trineHeight_family_uniform_selected_indexTwo_chain in TrineHeightIndexTwoProfilesSelected.lean retains the selected profiles without that strict bound; attach its actual hypotheses and the subsequent convergence."
    },
    {
      "cluster": "C",
      "doubt": "D6–D8: local estimates and gauges",
      "decision": "Supply an actual local-S instantiation of the generic small-energy engine; the member theorem alone is insufficient. Replace the unverified fixed-Möbius gauge commitment by: 'Construct gauges compatible with the physical rescalings of the retained witness and prove their map, smooth, domain, node-collapse and time-collapse clauses.' Map/jet passage and pure gauge geometry may remain separate; no new disc representative is selected."
    },
    {
      "cluster": "C",
      "doubt": "D9–D11: shared buildings and finite faces",
      "decision": "Deduplicate disc-face buildings with B. Unique limits implies collar separation/escape, whereas injectivity of abstract face buildings also needs realization; do not identify those statements without that step. A's native-to-disc strip convergence is the converse of C's extraction bridge, not a duplicate. Use the actual lowerFibre_finite/upperFibre_finite instances for finite faces. Explicit already-proved reparametrization identifications may stay in assembly."
    },
    {
      "cluster": "C",
      "doubt": "D12–D13: interior charts",
      "decision": "The same base and local-S native quotient must be identified with regular index-two zero charts; a generic quotient atlas alone does not prove dimension one. Include the actual local-S index–class comparison and base regular-zero readback. Obtain nondegeneracy from the retained endpoint gap contracts, not only from an unrecorded lemma in another action's files."
    },
    {
      "cluster": "D",
      "doubt": "D1; endpoint E1; fixed and moving scope",
      "decision": "Count only the selected regular endpoints of the chosen proof, not every PaperContinuation constructor. No new seed-regularity programme is needed. The revised exact-window theorem also serves H_tau only when shifted windows escape its moving transitions and have the same actual boundary tracks and confinement. Remove the ordinary index-two compactification input from endpoint compactness."
    },
    {
      "cluster": "D",
      "doubt": "D2; compact and moving chain maps",
      "decision": "Use one weighted-boundary cancellation theorem for required compact and moving fixed-K problems. E's comparison-chain-maps reads that theorem as the moving matrix equations; the independent-weighted-map parent reads its compact specialization."
    },
    {
      "cluster": "D",
      "doubt": "D3; common finite carriers",
      "decision": "A single statement may cover both ends and compact/base/cylindrical endpoints when the actual component operators and their adapters are explicit. Do not split solely by names. Uniform constants are taken after fixing the finite selected problem list and its finite breaking carriers, never over all ordinary/cylindrical parameters."
    },
    {
      "cluster": "D",
      "doubt": "D4; D5; D7",
      "decision": "Use the published StripW1p/StripLp completion with exp(δ|s|) on the original s-coordinate. Keep recovery smoothness, equation and integrability separate. Linear gluing may prove recovered index one, but must identify that index with the same retained continuation derivative; the cited onto-only and directional transfer theorems do not supply this identification."
    },
    {
      "cluster": "D",
      "doubt": "D6; Z7–Z8",
      "decision": "Keep the fixed-K energy-convergence proof through its actual collar-class identity and curvature convergence; exact finite-neck energy additivity is false in general. Class conservation uses the same moving-label transport and, for Maslov/area, the actual collared/capped class. Read actual-index-attachment's explicit 'every required member' scope as including the compact instances, and require their actual instantiation."
    },
    {
      "cluster": "D",
      "doubt": "Z1–Z2; extraction versus parameter families",
      "decision": "Fixed-K central passage is not uniform passage for H_tau. Share exact autonomous-window passage and its endpoint completion; keep genuinely varying central/window passage in E. Actual bubbles are missing from D's draft and must precede class/index exclusion. Energy convergence remains necessary for the chosen broken-limit topology even though exact energy conservation is not the index argument."
    },
    {
      "cluster": "D",
      "doubt": "D10; D15: native compactification",
      "decision": "No polygon FullConverges or NativeEndGluingAcceptance programme is forced for continuation fibres by these records. Use the native compactified-map interior topology and the specified strip-level breaking relation. Prove unique limits and the equivalence with every collar tail, then apply FaceCollars.exists_compactification. Do not call extraction plus attached formal points a completed compactification, and do not retain the old reverse dependency."
    },
    {
      "cluster": "D",
      "doubt": "D11–D12; D16",
      "decision": "One D child owns H_tau class attachment at identity, composition and interior end-breaking collars; it depends on E's actual recovery children. Pull the full-dart lower coefficient label back through literal edge reassembly. Extending coefficient labels changes no analytic brane or strip equation. Held parameter-data and cap/area work are inputs only; no source or selected-family change is authorized."
    },
    {
      "cluster": "E",
      "doubt": "R1–R3",
      "decision": "The published candidate has smooth real-neck extensions, contDiff_compactClock_stripParameter and translatedData_jointSmooth_hamiltonian; attach them to the same parameter section at τ=0. Use the identical retained original-packet δ for cylindrical and continuation charts, rather than assuming weight-change regularity. Retain the manuscript's two independent relative directions c=(c_+,c_-) on translated supports; the single-direction selectedData candidate does not discharge that universal-surjectivity obligation."
    },
    {
      "cluster": "E",
      "doubt": "C1–C3",
      "decision": "Keep confinement as an explicit attachment unless parameter-data's final contract already supplies exactly that uniform window; the published candidate theorem is support, not acceptance of another family. Homotopy-count-finiteness is a legitimate compactification output and direct weighted-boundary input. Index-minus-one compactness and index-zero boundary classification are different statements and should remain separate."
    },
    {
      "cluster": "E",
      "doubt": "C4; G2: shared labels and classes",
      "decision": "Use the revised D moving-track label action in parameter-limit-classes and parameter-weight-constancy. Use D's one parameter-class-addition action for all three face types, including dh+hd; do not add a competing class-addition child in E."
    },
    {
      "cluster": "E",
      "doubt": "G1: interior end-breaking collars",
      "decision": "They are necessary for dh+hd. The frozen parameter-gluing statement names identity/composition configurations, so do not expand it by interpretation: remove end-breaking-collar and end-breaking-coverage from that parent's added inputs and attach them directly to weighted-boundary and parameter-boundary-topology. The end-breaking programme remains active and uses the state-plus-τ derivative on a one-phase slice."
    },
    {
      "cluster": "E",
      "doubt": "G3–G5: energy, topology and granularity",
      "decision": "Energy convergence, not exact addition, is required. Strip-level convergence does not require extra polygon-native reading children. Merge neck-frame continuity and source-identification steps into each series' equation-continuity construction, as in D. Compactification/topology must be assembled with actual collars and unique limits; a sequential-only reinterpretation of a topological parent is not sufficient."
    },
    {
      "cluster": "E",
      "doubt": "G6–G7; W1–W2",
      "decision": "Keep identity collar construction separate from identifying its weighted count as Id. One end-breaking statement can cover both ends with their actual data. Weighted parity belongs after the actual compact one-manifold is constructed. Fibre identification and unit weight may remain one identity-count statement because their consumed conclusion is precisely the identity operator."
    },
    {
      "cluster": "E",
      "doubt": "T1–T3; required round trips",
      "decision": "Reuse D's common fixed-K boundary count for moving chain maps. Remove independent-weighted-map from identify-triangular-complex; its compact endpoint comparison belongs to identify-end-complexes. Define cylindrical continuation weights from the retained labelled evaluation, not by reusing the compact-only stageContinuationWeight type. The triangular-based round trip suffices for the stated ChainRetract; it does not by itself prove every compact ordinary Hamiltonian-invariance comparison used in identify-end-complexes."
    }
  ],
  "prohibitions": [
    "Do not alter Lean, held actions, selected witnesses, parent ids/titles/statements/statuses, or frozen layout while applying this review.",
    "Do not count unselected seed endpoints merely because a general PaperContinuation constructor exists, or add a new seed regularity route.",
    "Do not commit disc records to conformal or unscaled face norms before the same physical representative, completed section and geometric inverse are aligned; no norm or operator equivalence is assumed.",
    "Do not translate or quotient the fixed K component; do not use ordinary gluing as continuation gluing.",
    "Do not change a moving analytic brane into the larger coefficient label, identify edge-first and full-dart ambients without reassembly, or apply Maslov evaluation to an unverified moving-label class.",
    "Do not infer actual bubbles from blow-up centres or from a theorem about the equation of a supplied limit.",
    "Do not infer index equality or inverse conjugacy from onto-only or directional chart transfer.",
    "Do not omit interior homotopy end breakings, impose a long-neck condition at the identity face, or assert exact continuation energy addition.",
    "Do not equate formal boundary attachment or sequential extraction with a compact Hausdorff one-manifold; retain unique limits, all-tail coverage and the actual topological assembly.",
    "Do not duplicate shared class addition, boundary cancellation, disc jets, disc buildings or coefficient-label transport across clusters.",
    "Do not promote Open geometric attachments from supporting declarations, validated JSON, compiler receipts or template analogies."
  ]
}
```


---

## Consult 025E — reply of GPT Astra 6

Source: `research/agents/weight_actions/blueprintsplit/consult-025E-reply.md`

Cluster E needs revision before publication. The three boundary types are correct, but the interior end breakings must feed the weighted-boundary assembly without expanding the unchanged identity/composition gluing parent.

The principal gaps are the topology underlying “compactification,” conservation of energy in extracted limits, and the converse passage from nearby native strips to completed-equation zeros. There are also incorrect half-closed collar domains and an incorrect description of `indexZeroContinuation_finite`.

Most of the expanded gluing programme is justified. Composition has no phase slice; interior breaking has one autonomous phase and must solve for the homotopy parameter. Two intermediate topological conclusions can be absorbed into collar construction. Removable singularities and completion at chord ends should be shared with D. The latter requires exact autonomous tails and nondegenerate ends; individual exponential asymptotics do not supply uniform estimates for a varying family. [Robbin–Salamon, Theorem A](https://www.numdam.org/article/AIHPC_2001__18_5_573_0.pdf).

For A, keep the completion and norm neutral. The published scale handoff explicitly leaves them unconstructed. The cited 725bb branch handoff is absent from this checkout; the coordination entry records an unaccepted contribution, not a published identification.

For B/C, deduplicate disc-building construction and base bubble shape, while retaining the distinction between extraction, classification of arbitrary limits, and native convergence. For D, restrict counted problems to the selected endpoints actually used by the manuscript; seed constructors do not establish regularity or finiteness of their ends.

The JSON corrects the proposed graph. Unmentioned proposed arrows remain; `needs_remove` also removes proposed arrows. `accept_all_others` applies to E. Explicit D edits implement shared interfaces; other A–D decisions are recorded under `doubts`. The resulting dependency edits have resolving identifiers and no cycles. The checkout was not modified.

```json
{
  "children": [
    {
      "id": "continuation-analysis--parameter-chart-cover",
      "verdict": "revise",
      "fields": {
        "statement": "For the retained relative family H_{τ,c}, its native zeros with τ > 0, over all required stages and ordered complete chord pairs, admit a countable cover by the joint native zero charts of continuation-analysis--parameter-sections on open subsets of X_j × Λ_c, where X_j is the separable retained state space times the geometric parameter line. The chart correspondences preserve the literal native map, τ and c.",
        "assumptions": "Use the same selected cylindrical members, comparison members, two-sided relative parameter space and original weight as continuation-analysis--parameter-data and continuation-analysis--parameter-sections. Restrict each chart domain to τ > 0. No second choice of these data is made. The face τ = 0 is treated by its relative boundary charts and continuation-analysis--identity-face-regularity, rather than represented as an open subset of the full parameter line with only nonnegative parameter values.",
        "evidence": "Open. JainFirst.residual_isRegularParameterOn_of_fredholm and JainFirst.dense_residual_forall in JainFirst/ParametricTransversality.lean supply the countable residual selection engine. The missing attachment is a countable, separable cover of the positive-neck native zero set. Relative charts at zero neck remain part of continuation-analysis--parameter-sections; they are not ordinary open charts contained in τ ≥ 0."
      },
      "reason": "The original formulation simultaneously required open full-line chart domains, coverage of τ = 0, and every chart zero to have τ ≥ 0. Separate interior selection from boundary regularity."
    },
    {
      "id": "continuation-analysis--identity-face-regularity",
      "verdict": "revise",
      "fields": {
        "assumptions": "For every proper stage, including the empty stage, retain the exact selected member A, complete chords, identity datum H_{0,c} = ofStripData A and stationary starting track of continuation-analysis--parameter-data. Use the same positive weight δ supplied to the original cylindrical packet and the continuation charts. Prove the identification of their actual state operators at this weight. If an available auxiliary chart uses a different admissible weight, its kernel and cokernel comparison must be proved before using its surjectivity; neither a new weight nor a new member may be selected.",
        "needs": [
          "cylindrical-test-curves--all-strip-regularity",
          "continuation-analysis--parameter-data",
          "continuation-analysis--parameter-sections",
          "continuation-analysis--common-weight",
          "cylindrical-test-curves--selected-comparison-endpoints"
        ]
      },
      "reason": "The original common-weight action does not by itself identify two completed chart operators. The retained original packet supports a common-weight formulation; the chart transfer remains an actual obligation."
    },
    {
      "id": "continuation-homotopies--parameter-small-energy",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected H_{τ,c*}, its exact moving Lagrangian slices, fixed upper brane, complete endpoints and the compact target window of continuation-homotopies--parameter-confinement. The constants must be proved uniform over τ ≥ 0 using the translated data and track geometry of continuation-analysis--parameter-data. Uniform local chart, taming and boundary-straightening bounds are part of proving this estimate, not additional assumed conclusions. No uniformity over unbounded relative parameters is claimed."
      },
      "reason": "The draft treated uniform bounds for all geometric charts as already available. Smoothness alone, especially on an unbounded neck parameter, does not supply those bounds."
    },
    {
      "id": "continuation-homotopies--parameter-equation-passage",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected H_{τ,c*}, its full tracks, endpoints and compact confinement window. Convergence of shifted data means local smooth convergence of the equation coefficients and the actual boundary slices, with their local straightening charts. If τ_k tends to a finite τ∞ and a_k tends to a finite a, the shifted limit datum is H_{τ∞}(s+a,t), with the correspondingly shifted track. At infinite neck, bounded offsets from the two windows give the correspondingly translated selected K₁ or K₂. Recenter these limit maps by the same offsets before calling them native H_{τ∞}, K₁ or K₂ strips. Shifts diverging from both transition windows give the exact intermediate or exterior autonomous datum. Use the extracted subsequence throughout; no whole-sequence convergence or replacement datum is asserted."
      },
      "reason": "A bounded nonzero source shift does not leave a continuation equation unchanged. Exact recentering is necessary for the later native-object and index attachments."
    },
    {
      "id": "continuation-homotopies--parameter-removable-singularities",
      "verdict": "drop",
      "reason": "Use the generalized continuation-maps--central-removable-singularities below. Removing punctures of a fixed limit equation does not require a separate homotopy-specific theorem."
    },
    {
      "id": "continuation-homotopies--parameter-level-chord-ends",
      "verdict": "drop",
      "reason": "Use the generalized continuation-maps--central-level-chord-ends below. Each finite-neck limit has exact autonomous tails; no estimate uniform in the tail cutoff is required merely to complete that individual level."
    },
    {
      "id": "continuation-homotopies--parameter-ordered-levels",
      "verdict": "revise",
      "fields": {
        "statement": "For every energy bound B, every sequence of native solutions of the retained H_{τ,c*} with fixed complete endpoints and fixed state index in {-1,0}, energies at most B and τ_k converging in [0,∞], has one subsequence with a finite ordered extraction of levels: the unshifted central level at finite limiting τ, or the two canonically recentered comparison-window levels at infinite τ, together with nonstationary autonomous levels. The autonomous centres are ordered along the strip and their mutual distances and distances from retained transition windows tend to infinity. Each autonomous level has a positive energy cost χ independent of k, so there are at most B/χ such levels. Each level has finitely many concentration points, local convergence away from those points as in continuation-homotopies--parameter-equation-passage, and the extraction exhausts all remaining unit-scale energy concentrations.",
        "assumptions": "Use the same selected family, compact window, chords and original weight as continuation-analysis--parameter-data. Choose the subsequence, centres and limit maps together and retain them in all subsequent matching, class and index statements. Omit stationary autonomous repetitions, but retain the prescribed central or comparison-window levels even when their maps are stationary. Unit-scale exhaustion does not assert vanishing total energy on an increasingly long neck; that is supplied by continuation-homotopies--parameter-limit-energy."
      },
      "reason": "Ordering and separation must be part of the conclusion. The required proof only uses indices -1 and 0, and unit-scale exhaustion must not be mistaken for total energy conservation."
    },
    {
      "id": "continuation-homotopies--parameter-level-chord-matching",
      "verdict": "revise",
      "fields": {
        "statement": "Along the retained subsequence of continuation-homotopies--parameter-ordered-levels, complete every extracted level using continuation-maps--central-removable-singularities and continuation-maps--central-level-chord-ends, with the exact recentering of continuation-homotopies--parameter-equation-passage. These same levels form a matched chain between the original complete outer chords: consecutive levels share the identical full chord of their common retained datum.",
        "needs": [
          "continuation-homotopies--parameter-ordered-levels",
          "continuation-maps--central-removable-singularities",
          "continuation-maps--central-level-chord-ends"
        ]
      },
      "reason": "Reuse the shared completion theorems while retaining the homotopy-specific matching obligation."
    },
    {
      "id": "continuation-homotopies--parameter-limit-classes",
      "verdict": "revise",
      "fields": {
        "statement": "After passing to a further subsequence of the retained matched extraction, without changing its selected levels, the original relative class of each source strip eventually equals the sum of those level classes and the classes of a finite collection of its extracted bubbles accounting for all concentration loss, under the retained collar, cap and label identifications.",
        "assumptions": "Use the original H_{τ,c*}, endpoints, selected levels and rescaling witnesses. Bubble rescalings may be iterated and the subsequence refined, but already selected levels and witnesses are retained under restriction. Establish completeness of the bubble collection and absence of an unrecorded neck class; extracting one bubble is insufficient. Moving lower sides use the common label attachment of capped-weights--continuation-moving-track-labels. The collared and capped class used for Maslov calculations is identified by cylindrical-continuation-energy--class-identification, rather than silently equated with the class in the larger coefficient label.",
        "needs": [
          "continuation-homotopies--parameter-level-chord-matching",
          "continuation-homotopies--parameter-bubble-extraction",
          "cylindrical-continuation-energy--class-identification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "The draft's single-bubble extraction does not supply an exhaustive class decomposition. It also omitted the moving-label attachment and conflated two class presentations."
    },
    {
      "id": "continuation-homotopies--parameter-unbroken-convergence",
      "verdict": "revise",
      "fields": {
        "statement": "If the retained extraction subsequence has one central native level (τ∞,u), with τ∞ finite, and no bubbles or additional levels, then along that subsequence τ_k tends to τ∞ and the original unshifted maps u_k tend uniformly on the compactified square to u.",
        "assumptions": "Use the original family, complete endpoints and the canonical unshifted central level. The conclusion concerns the extracted subsequence, not an arbitrary sequence merely possessing that subsequential limit. Uniform control of its two tails must be derived from exact tail attachment, nondegenerate ends and the retained extraction; solution-dependent end-jet constants alone are insufficient.",
        "needs": [
          "continuation-homotopies--parameter-ordered-levels",
          "continuation-homotopies--parameter-level-chord-matching",
          "continuation-maps--central-level-chord-ends",
          "continuation-analysis--end-jets",
          "continuation-analysis--parameter-sections"
        ]
      },
      "reason": "The original statement omitted the subsequence qualification and assumed the uniform end control it needed to prove."
    },
    {
      "id": "continuation-homotopies--homotopy-count-finiteness",
      "verdict": "revise",
      "fields": {
        "evidence": "Open. ContinuationStrip in JainFirst/Floer/ContinuationCore.lean supplies the native maps. The intended argument is compactness of the entire index-minus-one parametric fibre together with isolation from its invertible state-plus-τ derivative and the retained native zero charts. The theorem indexZeroContinuation_finite in JainFirst/Pairwise/NativeContinuationCountColumns.lean instead assumes nonpositive energy for every member of a fixed index-zero fibre and proves a subsingleton; it is not an isolation-plus-compactness theorem and does not establish this homotopy count."
      },
      "reason": "The cited theorem's actual hypothesis and proof were misdescribed."
    },
    {
      "id": "continuation-homotopies--composition-preglue",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-analysis--parameter-data",
          "continuation-regularity",
          "continuation-analysis--end-jets",
          "continuation-maps--finite-counts"
        ]
      },
      "reason": "The statement chooses a threshold before every composition pair and explicitly uses finiteness of that carrier."
    },
    {
      "id": "continuation-homotopies--composition-uniform-frames",
      "verdict": "revise",
      "fields": {
        "assumptions": "For the same finite carrier of matched index-zero K₁/K₂ solutions and literal preglues, retain one family of boundary-compatible tubes, completed sources, targets and restored equations. Use the original weight δ and the source-coordinate and weighted-residual conventions of continuation-analysis--parameter-sections. Specify the actual weight multiplier and target measure when constructing these equations; writing only weight-δ does not authorize recentering the weight independently on the two windows. Any auxiliary recentering or norm change used in estimates must be transported back through proved source, target and derivative identifications with the bounds needed by those estimates. All later composition actions use this identical family."
      },
      "reason": "The draft did not fix the meaning of its neck-dependent weighted norms. Uniform inverse, error and nonlinear estimates must concern the same operator and norms."
    },
    {
      "id": "continuation-homotopies--composition-local-fullness",
      "verdict": "merge",
      "into": "continuation-homotopies--composition-collar",
      "reason": "Here the geometric parameter is itself a coordinate and the fixed-τ state derivative is invertible. Local openness is the implicit-function consequence used in the collar assembly; no separate phase or invariance-of-domain obligation is needed."
    },
    {
      "id": "continuation-homotopies--composition-collar",
      "verdict": "revise",
      "fields": {
        "statement": "For every composition pair b, after increasing the retained threshold to N′, the map τ ↦ (τ,g_{b,τ}) on the open ray τ > N′ is an open embedding into the native index-zero parametric moduli. With ∞ mapped to b it extends to an embedding of (N′,∞] into the same compactification. Coverage of a neighbourhood of b is continuation-homotopies--composition-coverage.",
        "needs": [
          "continuation-homotopies--composition-native-continuity",
          "continuation-homotopies--composition-physical-jets",
          "continuation-homotopies--composition-total-energy",
          "continuation-homotopies--composition-recovered-index",
          "continuation-homotopies--composition-finite-energy",
          "continuation-analysis--parameter-sections",
          "continuation-analysis--parameter-index",
          "continuation-homotopies--parameter-compactification"
        ]
      },
      "reason": "The image of a ray including its finite cutoff endpoint is not open in the interior one-manifold. The published collarOfOpenEmbedding uses Ioi, not Ici."
    },
    {
      "id": "continuation-homotopies--composition-closeness",
      "verdict": "revise",
      "fields": {
        "title": "Compare composition limits with the retained preglues",
        "statement": "For every composition pair b and every sequence (τ_k,w_k) converging to b in the retained compactification, τ_k tends to infinity and the supremum distance on the compactified square between w_k and the literal retained preglue U_{b,τ_k} tends to zero.",
        "assumptions": "Use the same H_{τ,c*}, preglues and physical window placements. No translation of the full strip or adjustment of τ_k is allowed. Prove control on both transition regions, the entire intervening neck and both outer tails. Weighted coordinate membership and the converse equation are separate inputs.",
        "evidence": "Open. The physical preglues are those of continuation-homotopies--composition-preglue over translatedData and lowerTrack in JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean and JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean. Local convergence on fixed windows does not yet prove this global supremum estimate."
      },
      "reason": "The original child combined global closeness, weighted coordinate recovery and the converse equation."
    },
    {
      "id": "continuation-homotopies--composition-coverage",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-homotopies--composition-collar",
          "continuation-homotopies--composition-closeness",
          "continuation-homotopies--composition-coordinates",
          "continuation-homotopies--composition-converse-equation",
          "continuation-homotopies--composition-value-uniqueness",
          "continuation-homotopies--parameter-compactification"
        ]
      },
      "reason": "Small physical distance is not already a zero in the completed source."
    },
    {
      "id": "continuation-homotopies--end-breaking-preglue-error",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-homotopies--end-breaking-preglue",
          "continuation-homotopies--homotopy-count-finiteness",
          "end-blocks",
          "continuation-analysis--end-jets"
        ]
      },
      "reason": "Constants chosen before all configurations require their finite carrier and the actual component decay estimates."
    },
    {
      "id": "continuation-homotopies--end-breaking-uniform-frames",
      "verdict": "revise",
      "fields": {
        "statement": "For each retained end-breaking configuration e=(v,w,τ₀), construct, for all sufficiently large R, a restored equation F_{e,R}: X_{e,R} × (-η_e,η_e) → Y_{e,R} on a fixed state source for that R, with η_e > 0 independent of R and τ₀+σ > 0. Its physical readback is the H_{τ₀+σ} residual of T_{e,R,σ}(x), where T_{e,R,σ} is a boundary-compatible tube and T_{e,R,0}(0)=U_{e,R}. The retained frame and tube bounds are uniform in R and σ.",
        "assumptions": "Retain the selected H, weight δ, configuration, autonomous representative and preglue. The σ-dependent moving boundary must be trivialized into X_{e,R} before differentiating in (x,σ); a family of different source spaces is not a map on X_{e,R} × ℝ. The trivialization is fixed near the phase-test support on the autonomous tail. Use the original completion and weighted-residual conventions of continuation-analysis--parameter-sections, explicitly recording the weight multiplier and every norm transport. All subsequent restored maps mean T_{e,R,σ}(x), including their σ dependence."
      },
      "reason": "The draft differentiated in (x,σ) without constructing a common source for the σ-varying boundary planes. It also suppressed σ in the physical recovery map."
    },
    {
      "id": "continuation-homotopies--end-breaking-phase-slice",
      "verdict": "revise",
      "fields": {
        "statement": "For each retained e choose one compactly supported physical phase Φ near its nonstationary autonomous component v, normalized by a covector β with integral β(∂_s v)=1. For all sufficiently large R its pullback by T_{e,R,σ}, followed by the prescribed recentering at v, is the same nonzero continuous linear functional λ_R(x) for every state and σ in the retained coordinate region. Under the retained source identifications λ_R varies continuously in dual norm.",
        "assumptions": "Use the tube trivialization of continuation-homotopies--end-breaking-uniform-frames, fixed on the phase-test support, and the same representative v. The slice is ker λ_R in the state source. The homotopy parameter σ and the continuation component w are not phase-normalized."
      },
      "reason": "The phase identity must hold for the actual σ-dependent recovery used by the correction theorem."
    },
    {
      "id": "continuation-homotopies--end-breaking-nonlinear-remainder",
      "verdict": "revise",
      "fields": {
        "statement": "For each retained e there are ρ > 0 and K ≥ 0 independent of R such that the closed ρ-ball about (0,0) in X_{e,R} × ℝ lies in the coordinate region of F_{e,R}, and the joint remainder N(p)=F_{e,R}(p)-F_{e,R}(0)-DF_{e,R}(0)p satisfies ‖N(p)-N(q)‖ ≤ K(‖p‖+‖q‖)‖p-q‖ on that ball."
      },
      "reason": "Use one specified product norm and control the actual parameter increment; a state ball times an unspecified σ interval is not the Newton ball."
    },
    {
      "id": "continuation-homotopies--end-breaking-equation-continuity",
      "verdict": "revise",
      "fields": {
        "statement": "For each retained e and base neck a sufficiently large, there are a neighbourhood J of a and ρ > 0 such that, after the source gauges of continuation-homotopies--end-breaking-source-identifications extended by the identity on σ, the maps F_{e,R} and their full derivatives in (x,σ) vary continuously with R in J, uniformly on the closed ρ-ball in X_{e,a} × ℝ."
      },
      "reason": "Continuity must concern the same trivialized product source and the full derivative used by the inverse theorem."
    },
    {
      "id": "continuation-homotopies--end-breaking-compact-escape",
      "verdict": "merge",
      "into": "continuation-homotopies--end-breaking-collar",
      "reason": "Once the compactification is a Hausdorff space extending the native topology and these recoveries converge to its specified broken point, escape from native compact subsets is a topological consequence. Retain the argument in the collar proof rather than a second independent obligation."
    },
    {
      "id": "continuation-homotopies--end-breaking-collar",
      "verdict": "revise",
      "fields": {
        "statement": "For every retained end-breaking configuration e, after increasing its threshold to N_e, the map R ↦ (τ_{e,R},g_{e,R}) on R > N_e is an open embedding into the native index-zero parametric moduli and extends, with ∞ mapped to e, to an embedding of (N_e,∞] into the retained compactification. Coverage at e is continuation-homotopies--end-breaking-coverage.",
        "needs": [
          "continuation-homotopies--end-breaking-native-continuity",
          "continuation-homotopies--end-breaking-physical-jets",
          "continuation-homotopies--end-breaking-total-energy",
          "continuation-homotopies--end-breaking-injectivity",
          "continuation-homotopies--end-breaking-local-fullness",
          "continuation-homotopies--end-breaking-finite-energy",
          "continuation-homotopies--parameter-compactification"
        ]
      },
      "reason": "Correct the finite endpoint of the ray and absorb compact escape into the embedding proof."
    },
    {
      "id": "continuation-homotopies--end-breaking-slice-closeness",
      "verdict": "revise",
      "fields": {
        "title": "Normalize the autonomous phase near homotopy breakings",
        "statement": "For every retained e=(v,w,τ₀) and sequence (τ_k,w_k) converging to e, there are necks R_k tending to infinity such that the physical phase of w_k recentered at its autonomous component by R_k is zero.",
        "assumptions": "Use the same representative v, phase Φ and orientation of the attaching end as continuation-homotopies--end-breaking-phase-slice. The full continuation strip is not translated. Its parameter increment is the actual σ_k=τ_k-τ₀, which tends to zero by the retained convergence relation. This action chooses only the neck normalization, not weighted coordinates or a new σ_k.",
        "needs": [
          "continuation-homotopies--end-breaking-phase-slice",
          "continuation-homotopies--parameter-compactification"
        ]
      },
      "reason": "Separate phase normalization from global closeness, weighted coordinate recovery and the converse equation, as in cluster B."
    },
    {
      "id": "continuation-homotopies--end-breaking-value-uniqueness",
      "verdict": "revise",
      "fields": {
        "statement": "For every retained e there are ν₀ > 0 and N₁ ≥ N such that, for R ≥ N₁, every zero (y,σ) of F_{e,R} in its coordinate region and in ker λ_R × ℝ satisfying both ‖value(y)‖∞ ≤ ν₀ and |σ| ≤ ν₀ equals the retained correction (x_{e,R},σ_{e,R})."
      },
      "reason": "Small state values alone do not control the independent geometric parameter in the joint nonlinear equation."
    },
    {
      "id": "continuation-homotopies--end-breaking-coverage",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-homotopies--end-breaking-collar",
          "continuation-homotopies--end-breaking-slice-closeness",
          "continuation-homotopies--end-breaking-preglue-closeness",
          "continuation-homotopies--end-breaking-coordinates",
          "continuation-homotopies--end-breaking-converse-equation",
          "continuation-homotopies--end-breaking-value-uniqueness",
          "continuation-homotopies--parameter-compactification"
        ]
      },
      "reason": "The native-to-completed-source attachment is not supplied by the forward recovery theorems."
    },
    {
      "id": "continuation-homotopies--parameter-weight-constancy",
      "verdict": "revise",
      "fields": {
        "statement": "For fixed complete endpoints, evaluation by the retained common character of the original labelled class is locally constant on the unbroken native parametric moduli (τ,u), τ ≥ 0, with its native topology, including the relative topology at τ=0.",
        "assumptions": "Use the single lower coefficient label and literal ambient inclusion supplied by capped-weights--continuation-moving-track-labels, the original upper label and the fixed character. The moving Lagrangian slices defining the analytic problem remain unchanged. Values on broken configurations are attached separately by class addition; local constancy here does not already assert that boundary attachment.",
        "needs": [
          "continuation-maps",
          "continuation-analysis--parameter-data",
          "continuation-homotopies--parameter-compactification",
          "capped-weights--continuation-moving-track-labels"
        ]
      },
      "reason": "Distinguish the unbroken space, its identity face and its broken boundary; supply the missing fixed-label attachment."
    },
    {
      "id": "continuation-homotopies--parameter-boundary-topology",
      "verdict": "revise",
      "fields": {
        "statement": "For fixed complete endpoints, the retained compactification of the index-zero parametric moduli is a compact one-manifold with boundary exactly the identity-face solutions, composition pairs and interior end-breaking configurations. Its charts at the first two kinds are the collars of continuation-homotopies--parameter-gluing, and its charts at the third kind are the collars with coverage of continuation-homotopies--end-breaking-collar and continuation-homotopies--end-breaking-coverage.",
        "needs": [
          "continuation-homotopies--parameter-gluing",
          "continuation-homotopies--end-breaking-collar",
          "continuation-homotopies--end-breaking-coverage",
          "continuation-homotopies--index-zero-boundary-classification",
          "continuation-analysis--parameter-regularity",
          "continuation-analysis--parameter-index",
          "continuation-analysis--parameter-sections"
        ]
      },
      "reason": "Interior end breakings are indispensable for dh+hd but are outside the unchanged identity/composition gluing-parent statement."
    },
    {
      "id": "cylindrical-comparison--autonomous-continuation-weights",
      "verdict": "revise",
      "fields": {
        "assumptions": "Retain the selected A and the same coefficient units and common ambient labelled evaluation used by end-blocks. Regard the autonomous strip as a continuation strip through Strip.toContinuation, and transport its lower-side class into the common coefficient label through the exact inclusion supplied by capped-weights--continuation-moving-track-labels. This is an equality of evaluations on the same map and transported class; it does not depend on constructing a finite continuation count or independently normalizing either end evaluation.",
        "needs": [
          "end-blocks",
          "capped-weights--continuation-moving-track-labels",
          "trace-character",
          "lower-cylinder-weight"
        ],
        "evidence": "Open. Strip.toContinuation_polygonClass in JainFirst/Pairwise/ContinuationNativeLabelledClass.lean proves literal class preservation for unchanged constant labels. The remaining attachment is naturality under the actual cylindrical label inclusion and evaluation by the same character used in end-blocks. stageContinuationWeight_toContinuation in JainFirst/Pairwise/HamiltonianImageContinuationWeights.lean is the compact-stage specialization, not the cylindrical attachment."
      },
      "reason": "Separate the weight identity from finiteness of counts and identify the already proved class-preservation theorem accurately."
    },
    {
      "id": "cylindrical-comparison--comparison-chain-maps",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps",
          "transverse-test-image--continuation-fibre-topology",
          "transverse-test-image--continuation-class-local-constancy",
          "capped-weights--continuation-coherent-class-addition",
          "transverse-test-image--continuation-sewing-weight",
          "cylindrical-comparison--autonomous-continuation-weights",
          "end-blocks",
          "end-blocks--triangular-order"
        ],
        "evidence": "Open. ChainRetract in JainFirst/Pairwise/EdgeReplacement.lean requires the two displayed chain-map equations. The selected strip matrices are supplied by end-blocks. The fixed-K compactified fibre topology and local constancy are the shared cluster-D inputs named here; fixed-K recovery classes are supplied by capped-weights--continuation-coherent-class-addition. nativeContinuationCount in JainFirst/Pairwise/NativeContinuationCountColumns.lean is a fixed-label counting template, not an already constructed count between the two distinct moving comparison carriers. The actual count and its carrier conventions remain the continuation-maps attachment."
      },
      "reason": "Use D's shared topology and constancy directly, and do not require homotopy-collar class addition to prove the fixed-K chain-map equations."
    },
    {
      "id": "continuation-maps--central-removable-singularities",
      "verdict": "revise",
      "fields": {
        "title": "Remove punctures of retained continuation limit equations",
        "statement": "Let D be a retained autonomous, fixed-continuation or finite-neck homotopy limit datum, with its actual smooth Lagrangian boundary slices. Every finite-energy solution on the closed strip minus finitely many points, whose image has compact closure, extends smoothly across those points as a solution of the same equation and boundary conditions.",
        "assumptions": "Use smooth Hamiltonian and almost-complex coefficients with the retained compatible symplectic geometry, and smooth embedded Lagrangian boundary slices admitting local straightening. Include both interior and boundary punctures. This theorem concerns a fixed limit datum at a time; it requires neither regularity nor uniform estimates over an unbounded parameter family. The compact-image and smooth-boundary hypotheses are supplied by the extraction and confinement actions at each application.",
        "needs": [],
        "evidence": "Open. ContinuationData and continuationDensity in JainFirst/Floer/ContinuationCore.lean describe the equations and finite-energy hypothesis. continuationAffineRescaled_chart_limit_equation in JainFirst/Pairwise/HamiltonianImageContinuationRescaling.lean is supporting local analysis, not a removable-singularity theorem. One theorem with the stated hypotheses serves fixed-K, H_tau and autonomous extracted levels."
      },
      "reason": "Shared local analysis; the central, endpoint and homotopy versions were the same obligation specialized to different extracted levels."
    },
    {
      "id": "continuation-maps--central-level-chord-ends",
      "verdict": "revise",
      "fields": {
        "title": "Complete finite-energy limit levels at their chord ends",
        "statement": "Every smooth finite-energy solution with compact image closure of a retained limit equation which agrees exactly, together with its boundary slices, with the retained autonomous endpoint problems outside a finite source interval converges at both ends to complete chords of those identical endpoint problems and determines a native ContinuationStrip with those chords.",
        "assumptions": "The actual endpoint problems have the retained nondegenerate asymptotic operators. The source interval may depend on the fixed limit datum. Include autonomous data, selected fixed continuations, finite-neck H_tau and canonically recentered window limits. The conclusion establishes endpoint existence before applying end-jet estimates that already assume endpoint chords. No common tail constant over an arbitrary sequence is asserted.",
        "needs": [
          "continuation-analysis--common-weight",
          "continuation-analysis--end-jets"
        ],
        "evidence": "Open. ContinuationStrip in JainFirst/Floer/ContinuationCore.lean is the resulting native object. ContinuationCommonWeightAction in JainFirst/Unconditional/ContinuationWeight/Interfaces.lean supplies the actual endpoint spectral hypotheses after exact attachment. ContinuationEndJetsAction in JainFirst/Unconditional/ContinuationEndJets/Interfaces.lean supplies subsequent decay for native strips, not the missing endpoint-existence argument."
      },
      "reason": "The same endpoint theorem applies to each fixed limit equation; varying-neck extraction remains separate."
    },
    {
      "id": "continuation-analysis--end-level-removable-singularities",
      "verdict": "drop",
      "reason": "Duplicate of the generalized continuation-maps--central-removable-singularities. Exact attachment of escaping end equations remains continuation-analysis--end-window-passage."
    },
    {
      "id": "continuation-analysis--end-level-chord-ends",
      "verdict": "drop",
      "reason": "Duplicate of the generalized continuation-maps--central-level-chord-ends applied to an autonomous datum."
    },
    {
      "id": "continuation-maps--level-chord-matching",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected continuation problem, the same subsequence and ordered levels of continuation-maps--ordered-levels, completed using continuation-maps--central-removable-singularities and continuation-maps--central-level-chord-ends, form a matched chain between the original complete outer chords. Consecutive levels share the identical full chord of their common retained datum.",
        "needs": [
          "continuation-maps--ordered-levels",
          "continuation-maps--central-removable-singularities",
          "continuation-maps--central-level-chord-ends"
        ]
      },
      "reason": "Redirect the consumers of the deduplicated endpoint-completion actions."
    },
    {
      "id": "continuation-maps--index-one-broken-convergence",
      "verdict": "revise",
      "fields": {
        "needs": [
          "continuation-maps--index-one-level-control",
          "continuation-maps--ordered-levels",
          "continuation-maps--level-chord-matching",
          "continuation-maps--central-level-chord-ends",
          "continuation-analysis--end-jets"
        ]
      },
      "reason": "Redirect the endpoint-completion dependency; retain the fixed-K broken-convergence obligation."
    },
    {
      "id": "capped-weights--continuation-moving-track-labels",
      "verdict": "revise",
      "fields": {
        "statement": "For every required selected moving comparison and every retained H_{τ,c}, the original lower boundary map factors through one fixed coefficient label representing ℂ × P′ in the actual comparison ambient, and the original upper boundary map factors through its fixed upper label. These factorizations give the original native map its labelled continuation class, compatibly with the retained endpoint inclusions.",
        "assumptions": "Retain the actual moving Lagrangian slices and their analytic boundary conditions. The larger lower coefficient label is used for class evaluation only. Specify the literal inclusion in CobordismFixedBoundaryAmbient and its relation to the full-dart label used by the common evaluation; do not identify those ambient types definitionally. Cover both selected comparisons, every nonnegative neck and both relative parameters of the retained round trip.",
        "needs": [
          "continuation-data",
          "continuation-analysis--parameter-data",
          "lower-cylinder-weight",
          "cylindrical-test-curves--selected-comparison-endpoints"
        ],
        "evidence": "Open. ContinuationStrip.polygonClass in JainFirst/Pairwise/ContinuationNativeLabelledClass.lean requires constant coefficient labels. The actual moving comparison tracks and cylindrical label constructions cited by this record must supply their literal inclusions. This attachment does not replace the moving-boundary moduli by the larger set of solutions satisfying only membership in the coefficient label."
      },
      "reason": "The shared label attachment must cover H_tau, and enlarging a coefficient label must not enlarge the analytic solution space."
    },
    {
      "id": "capped-weights--continuation-parameter-class-addition",
      "verdict": "revise",
      "fields": {
        "statement": "On each actual recovery collar of the retained H_tau family, sufficiently near its boundary configuration, the original labelled class of the recovered strip equals the sum of its actual matched component classes. This includes the identity collar, where the class is that of its stationary strip, the composition collars and both kinds of interior end-breaking collars.",
        "assumptions": "Use the literal recoveries of the retained identity, composition and end-breaking constructions, with their same parameters, full chords and common coefficient-label attachment. Near the identity use a sufficiently small nonnegative τ; near composition use sufficiently large τ; near an interior end breaking use sufficiently large gluing neck R with the actual recovered τ. No uniform long-neck description applies to all three cases.",
        "needs": [
          "continuation-homotopies--identity-collar",
          "continuation-homotopies--composition-coherent-corrections",
          "continuation-homotopies--composition-finite-energy",
          "continuation-homotopies--composition-physical-jets",
          "continuation-homotopies--end-breaking-coherent-corrections",
          "continuation-homotopies--end-breaking-finite-energy",
          "continuation-homotopies--end-breaking-physical-jets",
          "capped-weights--continuation-moving-track-labels",
          "signed-classes",
          "native-labelled-square"
        ]
      },
      "reason": "The original omitted the dh+hd collars and described the identity face by an inapplicable large-neck condition. Class attachment belongs here, once, on the actual recoveries."
    }
  ],
  "accept_all_others": true,
  "parents": [
    {
      "id": "continuation-analysis--parameter-regularity",
      "add_children": [],
      "needs_add": [
        "continuation-analysis--parameter-universal-onto",
        "continuation-analysis--parameter-chart-cover",
        "continuation-analysis--identity-face-regularity"
      ],
      "needs_remove": [],
      "parent_note": "The remaining selection is the countable residual selection on positive-neck native charts, together with the separate identity-face regularity transfer, using the same relative family, original weight and one selected relative parameter throughout.",
      "reason": "Complete after these changes and the existing held section and Fredholm inputs. Smooth boundary charts remain with parameter-sections."
    },
    {
      "id": "continuation-homotopies--parameter-compactification",
      "add_children": [
        {
          "id": "continuation-homotopies--parameter-limit-energy",
          "title": "Conserve energy in the retained homotopy limits",
          "statement": "Along the retained extraction subsequence of a fixed-state-index -1 or 0 H_tau sequence, after bubble exclusion, the source energies converge to the sum of the energies of its matched native levels, each measured for its own actual limit datum.",
          "assumptions": "Use the same selected family, full endpoints, subsequence, levels, label attachments and collared/capped classes as continuation-homotopies--parameter-limit-classes. Include finite limiting τ and infinite-neck comparison limits. Establish vanishing of the energy remaining on complementary necks and tails, or derive it from the actual energy identities and convergence of all curvature and collar contributions. A common upper bound or unit-scale exhaustion is not this conclusion.",
          "needs": [
            "continuation-homotopies--parameter-limit-classes",
            "continuation-homotopies--parameter-equation-passage",
            "continuation-homotopies--negative-bubble-remainder",
            "continuation-energy-identity",
            "cylindrical-continuation-energy",
            "continuation-analysis--parameter-data"
          ],
          "evidence": "Open. ContinuationStrip.energy and ContinuationStrip.integral_density_eq_area_add_boundary_sub_curvature in JainFirst/Floer/ContinuationEnergy.lean give the native energy and finite-rectangle identity. They do not establish convergence of the curvature integrals and moving-boundary contributions along an escaping homotopy sequence. That attachment is required for the energy component of the chosen strip-level convergence.",
          "files": [
            "JainFirst/Floer/ContinuationCore.lean",
            "JainFirst/Floer/ContinuationEnergy.lean",
            "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean"
          ],
          "checks": [
            [
              "JainFirst/Floer/ContinuationEnergy.lean",
              "ContinuationStrip.energy",
              "The native energy whose convergence is asserted."
            ],
            [
              "JainFirst/Floer/ContinuationEnergy.lean",
              "ContinuationStrip.integral_density_eq_area_add_boundary_sub_curvature",
              "Finite-rectangle identity; convergence of its terms remains to be proved."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex: continuation-energy discussion and §3.1 compactness up to breaking; standard compactness with no lost neck energy.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-homotopies--parameter-convergence-topology",
          "title": "Realize the homotopy convergence relation topologically",
          "statement": "On the set of unbroken index-zero parametric solutions with τ ≥ 0, together with the composition and interior end-breaking configurations, construct a metrizable topology extending the native topology of the unbroken solutions whose convergence to each listed point is exactly the retained strip-level convergence, with the prescribed parameter limits, canonically recentered component maps, energy convergence and original class attachment.",
          "assumptions": "Use precisely the carrier classified by continuation-homotopies--index-zero-boundary-classification. Quotient only the autonomous component of an end-breaking configuration by its translation, or use its already fixed representative with proved representative independence. Do not quotient continuation components or translate an entire H_tau strip. Prove uniqueness of the represented limit and the agreement with the native interior topology. This action does not assume recovery collars or a manifold-with-boundary structure; those occur downstream.",
          "needs": [
            "continuation-homotopies--index-zero-boundary-classification",
            "continuation-homotopies--parameter-unbroken-convergence",
            "continuation-homotopies--parameter-limit-energy",
            "continuation-homotopies--homotopy-count-finiteness",
            "continuation-maps--finite-counts",
            "end-blocks",
            "continuation-analysis--parameter-sections"
          ],
          "evidence": "Open. ContinuationStrip in JainFirst/Floer/ContinuationCore.lean supplies the native solutions, and RetainedNativeChart in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean exhibits the fixed-family native map topology through local zero homeomorphisms. No cited declaration constructs the homotopy compactification topology. A list of extracted levels and sequential limit types does not alone give that topology or Hausdorffness.",
          "files": [
            "JainFirst/Floer/ContinuationCore.lean",
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean"
          ],
          "checks": [
            [
              "JainFirst/Floer/ContinuationCore.lean",
              "ContinuationStrip",
              "The unbroken native carrier."
            ],
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "Published native zero-homeomorphism template; not a compactification theorem."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:873-878 and 1422-1434, compactified one-dimensional moduli and their finite boundary identities.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "continuation-homotopies--parameter-fixed-index-energy",
        "continuation-homotopies--parameter-confinement",
        "continuation-homotopies--parameter-small-energy",
        "continuation-homotopies--parameter-bubble-extraction",
        "continuation-homotopies--parameter-equation-passage",
        "continuation-maps--central-removable-singularities",
        "continuation-maps--central-level-chord-ends",
        "continuation-homotopies--parameter-ordered-levels",
        "continuation-homotopies--parameter-level-chord-matching",
        "continuation-homotopies--parameter-limit-classes",
        "continuation-homotopies--parameter-chain-index-identity",
        "continuation-homotopies--index-minus-one-single-level",
        "continuation-homotopies--parameter-unbroken-convergence",
        "continuation-homotopies--index-zero-boundary-classification",
        "continuation-homotopies--homotopy-count-finiteness",
        "continuation-homotopies--parameter-limit-energy",
        "continuation-homotopies--parameter-convergence-topology"
      ],
      "needs_remove": [
        "continuation-homotopies--parameter-removable-singularities",
        "continuation-homotopies--parameter-level-chord-ends"
      ],
      "parent_note": "The action assembles the retained extraction, matching, class and energy conservation, low-index classification and convergence topology into the required compactification; the manifold boundary charts are supplied downstream.",
      "reason": "The draft supplied sequential extraction but neither its claimed topology nor the energy convergence subsequently used by the collars. These are required by the unchanged compactification statement."
    },
    {
      "id": "continuation-homotopies--parameter-gluing",
      "add_children": [
        {
          "id": "continuation-homotopies--composition-coordinates",
          "title": "Recover weighted coordinates near composition preglues",
          "statement": "For each retained composition pair b there are a radius r > 0, a bound C and a neck threshold such that every native H_tau strip with the prescribed ends and supremum distance less than r from U_{b,τ} is the literal tube map of a state y in the retained completed source and coordinate region, with ‖value(y)‖∞ at most C times that supremum distance.",
          "assumptions": "Use the same tubes, trace planes, weight and completion as continuation-homotopies--composition-uniform-frames. Prove the inverse tube coordinates, their correct boundary traces and weighted membership from the native strip and its actual ends. Constants precede the neck. No small weighted Sobolev norm or equation-zero property is assumed.",
          "needs": [
            "continuation-homotopies--composition-uniform-frames",
            "continuation-analysis--end-jets",
            "continuation-analysis--parameter-sections"
          ],
          "evidence": "Open. RetainedNativeChart in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean supplies native zero charts at solutions. It does not give reverse coordinate coverage in the retained tube centred at a composition preglue. ContinuationStrip in JainFirst/Floer/ContinuationCore.lean supplies the native map, boundary and endpoint conditions to be used here.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
            "JainFirst/Floer/ContinuationCore.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "A solution-centred native chart is not the requested preglue-centred reverse coverage."
            ],
            [
              "JainFirst/Floer/ContinuationCore.lean",
              "ContinuationStrip",
              "Native boundary and endpoint hypotheses."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:1429-1434; the local surjectivity part of continuation gluing.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-homotopies--composition-converse-equation",
          "title": "Read native composition strips as completed zeros",
          "statement": "For every retained composition preglue and every state y in its coordinate region, if its literal tube map is a native solution of H_tau, then F_{b,τ}(y)=0 in the retained completed target.",
          "assumptions": "Use the identical restored equation, physical residual, frame, weight and tube of continuation-homotopies--composition-uniform-frames. The state already belongs to that completed source. Do not replace the restored equation by a solution-centred chart or use the forward recovery implication as its converse.",
          "needs": [
            "continuation-homotopies--composition-uniform-frames"
          ],
          "evidence": "Open. RetainedNativeChart.physical_residual in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean is a template for an exact residual readback. The corresponding readback and native-to-zero implication for the restored composition equation remain to be established.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "The physical_residual and native-domain fields illustrate the required exact readback."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:1429-1434; uniqueness and coverage of the gluing chart.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "continuation-homotopies--identity-collar",
        "continuation-homotopies--composition-collar",
        "continuation-homotopies--composition-coverage"
      ],
      "needs_remove": [
        "continuation-homotopies--end-breaking-collar",
        "continuation-homotopies--end-breaking-coverage"
      ],
      "parent_note": "The action assembles the identity collar and the composition collar with its coverage, exactly as its unchanged statement requires; the separate interior end-breaking programme supplies the weighted-boundary action directly.",
      "reason": "Do not silently expand this parent's identity/composition contract. Retain the necessary interior-breaking programme under weighted-boundary, rather than deleting it."
    },
    {
      "id": "continuation-homotopies--weighted-boundary",
      "add_children": [
        {
          "id": "continuation-homotopies--end-breaking-preglue-closeness",
          "title": "Compare normalized end limits with their retained tubes",
          "statement": "For every sequence converging to a retained end-breaking configuration e, with the necks R_k supplied by continuation-homotopies--end-breaking-slice-closeness and σ_k=τ_k-τ₀, the supremum distance on the compactified square between its native map w_k and T_{e,R_k,σ_k}(0) tends to zero.",
          "assumptions": "Use the same H, configuration, phase-normalized necks and σ-dependent tube family. Establish control across the splice, the entire separating neck and both outer tails. The central continuation component is not translated. Weighted coordinate membership is a separate conclusion.",
          "needs": [
            "continuation-homotopies--end-breaking-slice-closeness",
            "continuation-homotopies--end-breaking-uniform-frames",
            "continuation-homotopies--parameter-compactification"
          ],
          "evidence": "Open. translatedData and lowerTrack in JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean and JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean determine the actual varying equation and boundary slices. Local convergence to the two levels does not itself give the required supremum estimate on the whole compactified strip.",
          "files": [
            "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean",
            "JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean",
              "translatedData",
              "The original relative family, with its geometric parameter retained."
            ],
            [
              "JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean",
              "lowerTrack",
              "The physical moving boundary used by the tube family."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:873-878 and 1422-1434; the interior breaking ends in the homotopy boundary identity.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-homotopies--end-breaking-coordinates",
          "title": "Recover weighted coordinates near homotopy end preglues",
          "statement": "For each retained e there are r > 0, C and a neck threshold such that, for R above that threshold and sufficiently small |σ|, every native H_{τ₀+σ} strip with the prescribed ends and supremum distance less than r from T_{e,R,σ}(0) is T_{e,R,σ}(y) for a state y in the retained source and coordinate region, with ‖value(y)‖∞ bounded by C times that distance.",
          "assumptions": "Use the fixed-source σ trivialization, tubes, trace planes and original weighted completion of continuation-homotopies--end-breaking-uniform-frames. Establish the converse boundary traces and weighted membership of the inverse coordinates. Retain the actual σ of the native strip. The phase pullback then determines slice membership; it is not a new selection of a solution.",
          "needs": [
            "continuation-homotopies--end-breaking-uniform-frames",
            "continuation-analysis--end-jets",
            "continuation-analysis--parameter-sections"
          ],
          "evidence": "Open. RetainedNativeChart in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean provides solution-centred native charts. Coverage by the actual preglue-centred σ-dependent tube is not supplied by that structure and remains to be proved using the native ContinuationStrip conditions.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
            "JainFirst/Floer/ContinuationCore.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "Published native chart interface; reverse coverage at a preglue is still missing."
            ],
            [
              "JainFirst/Floer/ContinuationCore.lean",
              "ContinuationStrip",
              "The actual native maps whose weighted coordinates are required."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:873-878 and 1429-1434; local surjectivity of the interior-breaking gluing charts.",
          "basis": "consult 025"
        },
        {
          "id": "continuation-homotopies--end-breaking-converse-equation",
          "title": "Read native homotopy end strips as completed zeros",
          "statement": "For every retained e and sufficiently large R, if (y,σ) belongs to the coordinate region of F_{e,R} and T_{e,R,σ}(y) is a native solution of H_{τ₀+σ}, then F_{e,R}(y,σ)=0 in the retained target.",
          "assumptions": "Use the exact restored equation, σ-dependent tube, original weight and target of continuation-homotopies--end-breaking-uniform-frames. This is the converse physical-equation attachment at the retained preglue, without a new chart or parameter selection.",
          "needs": [
            "continuation-homotopies--end-breaking-uniform-frames"
          ],
          "evidence": "Open. The physical_residual field of RetainedNativeChart in JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean illustrates the necessary exact equation readback. Its counterpart for the restored end-breaking equation, including the σ-dependent boundary trivialization, is not yet supplied.",
          "files": [
            "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean"
          ],
          "checks": [
            [
              "JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean",
              "RetainedNativeChart",
              "The required residual-readback interface."
            ]
          ],
          "manuscript": "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:873-878 and 1429-1434; uniqueness and coverage at homotopy end breakings.",
          "basis": "consult 025"
        }
      ],
      "needs_add": [
        "continuation-homotopies--identity-face-count",
        "continuation-homotopies--parameter-weight-constancy",
        "continuation-homotopies--parameter-boundary-topology",
        "continuation-homotopies--parameter-boundary-parity",
        "continuation-maps",
        "continuation-homotopies--homotopy-count-finiteness",
        "cylindrical-comparison--autonomous-continuation-weights",
        "continuation-homotopies--end-breaking-collar",
        "continuation-homotopies--end-breaking-coverage"
      ],
      "needs_remove": [],
      "parent_note": "The action assembles the identity, composition and dh+hd boundary contributions from the same compact one-manifold, using the identity/composition collars, the separate interior end-breaking collars, local constancy and the shared actual-collar class-addition theorem.",
      "reason": "Complete only with all three boundary types and the revised D class attachment. The matrix reading and characteristic-two cancellation are assembly."
    },
    {
      "id": "cylindrical-comparison--identify-triangular-complex",
      "add_children": [],
      "needs_add": [
        "cylindrical-comparison--autonomous-continuation-weights",
        "cylindrical-comparison--comparison-chain-maps",
        "continuation-maps"
      ],
      "needs_remove": [
        "transverse-test-image--independent-weighted-map"
      ],
      "parent_note": "Using the selected-member carrier and triangular identifications of end-blocks, assemble the same two moving continuation counts, their chain-map identities and the retained triangular-based homotopy in the ChainRetract convention, with the explicit native-to-paper matrix adapter.",
      "reason": "The compact comparison with independently selected ordinary-stage data belongs to identify-end-complexes. It is not a prerequisite of identifying these selected cylindrical maps with their own triangular complex."
    },
    {
      "id": "continuation-analysis--endpoint-compactness",
      "add_children": [],
      "needs_add": [
        "continuation-analysis--end-window-passage",
        "continuation-maps--central-removable-singularities",
        "continuation-maps--central-level-chord-ends",
        "strip-compactness",
        "end-blocks"
      ],
      "needs_remove": [
        "continuation-analysis--end-level-removable-singularities",
        "continuation-analysis--end-level-chord-ends",
        "ordinary-low-dimensional-compactification"
      ],
      "parent_note": "The required rigid autonomous endpoint fibres are attached by exact end-window passage and the shared limit-completion theorems, with their selected-fibre finiteness supplied by strip-compactness and end-blocks.",
      "reason": "Deduplicate endpoint completion. The required continuation boundary arguments use rigid autonomous end fibres, not ordinary index-two compactifications."
    }
  ],
  "doubts": [
    {
      "cluster": "A",
      "doubt": "General scope and selected witnesses",
      "decision": "One statement may cover S, proper stages and the base stage when it is genuinely the same face construction with explicit adapters and scope-specific inputs. Do not split merely for symmetry. Conversely, do not identify independently selected disc representatives; retain one representative/chart/prelude system or prove its actual transport."
    },
    {
      "cluster": "A",
      "doubt": "General node uniformity",
      "decision": "Fixing a collar node is legitimate only after the translation normalization is proved for the retained maps and quotient. It does not weaken the held uniform-right-inverse contract or discharge its node-uniform estimate. Do not edit that held action."
    },
    {
      "cluster": "A",
      "doubt": "General norm; nonlinear-estimates 1a-1c",
      "decision": "Neutralize the norm commitment. Use: 'Retain one completed face-section family F_{a,ε}: X_{a,ε} → Y_{a,ε}, with explicitly specified norms, trace maps, value reader, target measure, original residual and end rate δ, as the common operator family for nonlinear-estimates and uniform-right-inverse. The representative and chart must agree with the retained inverse construction, or be related by a proved actual operator transport. All uniform estimates below refer to these identical norms.' Apply this wording to disc-face-sections and every norm-dependent N/C/K child. A raw derivative blow-up rules out a raw uniform-jet premise, not every unscaled analytic route. If a conformal completion is eventually selected, the SubBall and value-uniqueness norm attachments must be proved explicitly. Universal estimates may quantify over certified bounded frame data, but the actual selected family must be proved to satisfy those certificates. The sections-to-inverse dependency is mathematically required; its publication must be coordinated without editing the held action."
    },
    {
      "cluster": "A",
      "doubt": "Disc corrections 2a-2d",
      "decision": "Do not infer a two-dimensional smoothing kernel merely from the affine automorphism group of a marked disc. Keep the two phase constraints only with a proved identification of the actual retained preglue operator and its kernel; the genuine-smoothing index theorem does not supply that premise. Scale-continuous frames and source identifications may remain separate when they have distinct physical and Banach-space consumers. Smooth recovery, the physical equation and finite energy are independent analytic assertions and should remain separate."
    },
    {
      "cluster": "A",
      "doubt": "Disc collar 3a-3b",
      "decision": "Keep class attachment, index attachment and nonstationarity distinct when their consumers differ, even if an application is short. Add exactly one shared physical-jet convergence obligation for the corrected disc family: convergence on the stationary body and, after the retained rescaling, to the same attached disc, in the derivatives required by native FullConverges. It is an input of disc injectivity and B's disc forward convergence. C0 smoothing closeness alone does not provide it."
    },
    {
      "cluster": "A",
      "doubt": "Disc coverage 4",
      "decision": "Retain reverse native convergence, coordinate/slice recovery and value uniqueness as separate obligations. State the latter two in the common completed norm without presupposing a conformal completion. Any use of the StripW1p-specific coverage or absorption theorem needs its actual norm and trace attachment; this is not supplied by the phrase 'parent assembly'."
    },
    {
      "cluster": "A",
      "doubt": "Disc boundary weight 5a-5e",
      "decision": "The cbf0f coordination claim explicitly includes pair-square--disc-boundary-weight; do not publish its proposed arrow edit. Retain the compactness-side class route for review rather than adding a second gluing proof. Do not split the claimed base conservation inputs. The local-S weight theorem must be attached to every actual boundary disc through the same retained witness; its name alone is insufficient. Actual boundary interpretation also needs the compactification/face attachment, even when the sequence-level coefficient equality is proved."
    },
    {
      "cluster": "B",
      "doubt": "Held trine slice action",
      "decision": "Correctly omitted. The newer explicit claim overrides the earlier decomposition reservation. Do not create the five suggested trine children."
    },
    {
      "cluster": "B",
      "doubt": "Stage slice 1a-1e",
      "decision": "Keep the converse trace property separate from coordinate recovery because it is a property of the retained tube; the local inverse estimate can remain inside coordinate recovery. Keep the confinement scope at the stages rather than duplicating the held trine work. Cite the actual nondegeneracy and base end-jet declarations in evidence; broad action names are not substitutes for those hypotheses. Retain the coefficient tube, literalCoefficientState, physical phases and stageSec exactly; do not replace them with a new convenient chart."
    },
    {
      "cluster": "B",
      "doubt": "Collar coherence 2a-2c",
      "decision": "The published consumer asks for topological compatibility, not smooth transition functions, so add no smooth-atlas programme. General uniqueness of native limits and collar separation are not independent geometric routes: separation is its collar specialization, using forward convergence and finite carriers. Once C's general uniqueness and native interior identity are used, absorb the corresponding separation/escape deductions into coherence instead of maintaining duplicate analytic obligations. Do not add a stage escape child just for symmetry."
    },
    {
      "cluster": "B",
      "doubt": "Parameter convergence 3a-3c",
      "decision": "Disc forward FullConverges must consume A's same-family smoothing, physical jets, class and energy attachments directly, together with C's native geometry and the shared disc-building construction. Smoothing closeness is not duplicate full native convergence. The native geometry is C's native-geometry child. Reverse parameter convergence must retain the actual extension/continuity past the collar cutoff; without it a sequence could accumulate at the omitted far endpoint."
    },
    {
      "cluster": "B",
      "doubt": "Sobolev realizations 4a-4c",
      "decision": "A SobolevRealization is one interface assertion, so retain one action per genuinely different tube construction. The all-stage tube may cover the base with its own gap hypothesis. The trine realization does not overlap the slice-closeness claim. For disc collars, explicitly transport the finally retained source frame, norm and trace data; taking the second bundle frame equal to the first does not prove a comparison between conformal and unscaled source norms."
    },
    {
      "cluster": "B",
      "doubt": "Strip gluing 5a-5b",
      "decision": "Retain one actual NativeEndGluingAcceptance attachment per boundary type. Its class-fibre transport and convergence readback are real attachments, not new gluing constructions. Keep face-building injectivity in one place under face-list, shared by multiplicity and compactification consumers."
    },
    {
      "cluster": "B",
      "doubt": "Face list 6a-6d",
      "decision": "Deduplicate stationary-face-buildings against C's disc-face-buildings, retaining one witness-independent building construction for both consumers. Extraction of a subsequence and classification of every FullConverges limit remain different assertions; share their index argument. Retain one base bubble-shape obligation, preferably face-list--base-stage-bubble-control, as an input of C's base extraction. The local-S retained index-class attachment must be explicit, not silently supplied by a source-file name. Conservation remains with the held lane. Remove the parent's dependency on completed compactification if face classification is proved directly for supplied FullConverges sequences."
    },
    {
      "cluster": "C",
      "doubt": "D1 literal compactification versus topology",
      "decision": "Do not equate subsequential extraction with the unchanged statement 'form a compact space'. Supply the topology and its native convergence identity before claiming that parent is assembled, or use the existing collar inputs at that parent as the chosen construction permits. The downstream boundary-topology action then proves the one-manifold assertion. Do not repair a cycle by silently weakening either parent statement."
    },
    {
      "cluster": "C",
      "doubt": "D2 native geometry",
      "decision": "A two-label presentation is acceptable only as an explicit attachment to the geometry read by the actual counts. Prove the pair-data, frozen-structure and Maslov identifications; do not assume that mixedStageDiscMaslov and the selected first-disc Maslov are definitionally equal."
    },
    {
      "cluster": "C",
      "doubt": "D3a-D3c base product route",
      "decision": "Keep the published vertex-product route. Share the base bubble-shape child with B rather than restating it in base-disc-limits. Even on that route, extraction of the first disc and attachment of its body, node and class to the same selected witness must be explicit; the product theorem cannot be cited as if it already transported these properties. Do not create replacements for the held base energy/class conservation work."
    },
    {
      "cluster": "C",
      "doubt": "D4 proper-stage dependence on base conservation",
      "decision": "Use the published proper-stage conservation theorems on their exact retained profiles. A proper-stage child should not be made mathematically dependent on the unfinished base attachment merely because both live under one broad action. Record the precise existing evidence and coordinate any narrower reusable input without duplicating the held base obligations."
    },
    {
      "cluster": "C",
      "doubt": "D5 caps, witnesses and the strict energy bound",
      "decision": "Do not accept an application until the original selected δ satisfies the actual theorem's cap. Keep the original first-disc witness and prove its classification, rather than switching to an independently selected classified disc. An index-two sequence with energy exactly 2π is not covered by a theorem assuming energy strictly below 2π; do not silently exclude that case or assert the bound for all local-S index-two strips."
    },
    {
      "cluster": "C",
      "doubt": "D6 local-S small energy",
      "decision": "Supply the local-S estimate on the retained S, either by a proved literal factor/readback of the base product estimate or by the generic local theorem with its hypotheses discharged. The stage-only small-energy record does not establish this attachment."
    },
    {
      "cluster": "C",
      "doubt": "D7-D8 disc gauges",
      "decision": "Keep analytic map/smooth clauses separate from geometric gauge clauses. Do not prescribe a limiting Möbius automorphism fixing the mark without proving the coordinate-change statement for the same rescaling witness. Use the actual boundaryWindowGauge and prove its readback, or prove TimeCollapses and all required gauge clauses for the actual alternative gauges; those are attachments, not permission to change the extracted disc."
    },
    {
      "cluster": "C",
      "doubt": "D9 overlaps with A and B",
      "decision": "Keep one disc-building construction and one base bubble-shape statement. Limit uniqueness for an arbitrary native sequence, injectivity of abstract face buildings, and existence of a sequence realizing each face are logically distinct; uniqueness implies injectivity only after realization. A's reverse disc readback is not C's forward extraction, and A's C0 smoothing property is not B's full collar convergence."
    },
    {
      "cluster": "C",
      "doubt": "D10-D11 finite faces and reparametrization",
      "decision": "Finiteness may be assembled from the actual complete evaluation-fibre finiteness declarations, not from the title of a potential-cancellation action. Keep reparametrization in the assembly only after the precise one-level/interior and two-level/positive-face equalities are proved on the selected objects; no new alternative building carrier is allowed."
    },
    {
      "cluster": "C",
      "doubt": "D12-D13 native charts and nondegeneracy",
      "decision": "Retain the missing actual interval-chart and index attachments for base and local-S points. Mere existence of a quotient chart does not identify its dimension. Use the selected endpoint spectral hypotheses for nondegeneracy; cite stageNondegenerate only at its actual hypotheses, rather than treating it as the statement of ordered-levels."
    },
    {
      "cluster": "C",
      "doubt": "D14-D15 manuscript brevity and stale evidence",
      "decision": "Uniqueness, finite faces and the interior topology identity are legitimate prerequisites of the stated compactification even though the manuscript invokes standard compactness briefly. They must not be added merely by analogy when already supplied. Correct stale descriptions of the now-Formalized base quotient coverage without changing its status or reopening it."
    },
    {
      "cluster": "D",
      "doubt": "Endpoint E1 and D1 required problems",
      "decision": "translatedData_exact_tails and the lower-track tail identities support exact autonomous attachments for H_tau, but its moving-window equation passage remains E-specific. Count only the selected ordinary-stage comparisons, selected Q(p*) end comparisons and selected A* moving comparisons used by the manuscript. Seed Physical/Final constructors are not automatically additional counted problems. Do not invent seed regularity/finiteness tasks to justify an unnecessarily broad quantifier."
    },
    {
      "cluster": "D",
      "doubt": "Endpoint ordinary compactification arrow",
      "decision": "For the required low-dimensional continuation arguments the autonomous end factors are rigid. Their finiteness comes from strip-compactness and end-blocks after exact attachment; ordinary index-two compactification is unnecessary here and is removed."
    },
    {
      "cluster": "D",
      "doubt": "Z8, Z1/Z2 and Z7",
      "decision": "actual-index-attachment must be instantiated on each original required state operator, including the compact comparisons when used. Fixed-K small-energy and central passage do not establish uniform H_tau extraction. Share the fixed-limit removable-singularity and chord-completion theorems, not the varying-family extraction theorem. Moving-label attachment is a required input of class conservation, and must cover H_tau as revised."
    },
    {
      "cluster": "D",
      "doubt": "D15 compactification boundary; D10 native interface",
      "decision": "Separate the carrier/convergence topology from realization of every boundary configuration and its manifold collar. A statement that the boundary is exactly the allowed breakings needs both directions; do not assume realization in compactness and then use compactness to prove gluing. The manuscript does not require NativeEndGluingAcceptance for continuation moduli. A direct native strip compactification is acceptable, but its topology and uniqueness must actually be constructed."
    },
    {
      "cluster": "D",
      "doubt": "Breaking-carrier finiteness and common family",
      "decision": "Keep finiteness upstream of common constants and coherent selection. Its dependence on finite-counts is legitimate and acyclic. Use the complete carrier of the selected required problems; do not obtain uniform constants by imposing an energy cutoff or omitting self-end fibres."
    },
    {
      "cluster": "D",
      "doubt": "D3 end scopes",
      "decision": "One sliced-inverse theorem may cover the different endpoints when it quantifies over the same continuation operator construction and lists the actual endpoint regularity and chart-transfer hypotheses. Separate children are needed only for distinct mathematical constructions, not because there are several ways to discharge those hypotheses."
    },
    {
      "cluster": "D",
      "doubt": "D4 norms",
      "decision": "Specify the actual weight multiplier, source coordinate, trace spaces and target measure in the retained restored-chart construction. Use the same operator and norms for error, inverse and nonlinear estimates. Do not silently recenter e^{δ|s|}, change δ, or infer uniform bounds from a pointwise equivalence of norms."
    },
    {
      "cluster": "D",
      "doubt": "D5-D7 recovery, energy and index",
      "decision": "Keep smoothness, the physical equation and finite energy separate. Energy convergence may use the proposed class-addition plus actual curvature-integral convergence route; retain that dependency rather than adding a second energy proof. The linear gluing computation of the recovered index is sufficient if it is transferred to the original state operator; no additional Maslov route is needed solely for that conclusion."
    },
    {
      "cluster": "D",
      "doubt": "D11-D12 homotopy classes and ambient labels",
      "decision": "The revised parameter-class-addition covers identity, composition and both interior end-breaking collars and depends on their actual recoveries. Do not duplicate it in E. Prove the actual coefficient-label inclusion between the comparison ambient and the full-dart ambient; neither type equality nor boundary membership may be assumed."
    },
    {
      "cluster": "D",
      "doubt": "D2 independent compact map versus moving chain maps",
      "decision": "The compact independent-weighted-map parent does not assert the moving comparison chain-map equations. E's comparison-chain-maps supplies those equations using D's shared topology and constancy. The chosen common-image endpoint is the selected Q(p*) endpoint used by end-blocks, with the precise direction and index, not an original seed incoming datum."
    },
    {
      "cluster": "D",
      "doubt": "D16 held actions",
      "decision": "Use the retained parameter-data and other held actions only as inputs. Neither the shared label extension nor the compactification review authorizes editing their statements, selections or sources."
    },
    {
      "cluster": "E",
      "doubt": "R1 smoothness at zero neck",
      "decision": "The published clock is defined for every real T, with contDiff_clock; profile_jointSmooth and translatedData_jointSmooth_hamiltonian also give all-real smooth coefficient data. Thus the clock is not the obstruction suggested in the report. The joint completed-section and moving-boundary chart extension still belongs to parameter-sections. Apply residual selection on τ > 0 and use the relative boundary chart at τ=0."
    },
    {
      "cluster": "E",
      "doubt": "R2 weight transfer",
      "decision": "Keep identity-face-regularity as a real same-weight chart attachment. OriginalPacketCylindricalWeight records joint spectral conditions at one δ, and selectedMoving_retainedRegularChart_of_originalPacketWeight uses that δ. Do not independently invoke a new common-weight selector; equality of rates or charts is not automatic."
    },
    {
      "cluster": "E",
      "doubt": "R3 relative parameter",
      "decision": "Keep the two-sided relative parameter c=(c_+,c_-) of translatedData. The manuscript explicitly writes both components, and the two translated direction ranges support the required universal-surjectivity argument. Do not replace it by the central-only selectedData candidate. The claim is conditional on attachment of the retained family by the held parameter-data action, not acceptance of that action."
    },
    {
      "cluster": "E",
      "doubt": "C1 confinement",
      "decision": "Keep parameter-confinement as the actual-family attachment. The candidate confinement theorems are published, but admissibility and the ordinary cylindrical-window statement do not automatically supply this particular H_tau confinement. Once the held family is literally attached, this may become a short application without a new barrier proof."
    },
    {
      "cluster": "E",
      "doubt": "C2-C3 homotopy finiteness and index classifications",
      "decision": "Keep homotopy-count-finiteness and feed it directly to the weighted-boundary assembly. Keep index-minus-one single-level compactness distinct from index-zero boundary classification: they have different conclusions and consumers. Their common index bookkeeping is shared, not reselected."
    },
    {
      "cluster": "E",
      "doubt": "C4 labels",
      "decision": "Extend the single D moving-track-labels action to H_tau and use it in parameter-limit-classes, parameter-weight-constancy and autonomous weight comparison. The extension and arrows are explicit in this review."
    },
    {
      "cluster": "E",
      "doubt": "G1 interior end breakings",
      "decision": "They are required for dh+hd. Preserve their programme, but remove its terminal arrows from the unchanged identity/composition gluing parent and attach them directly to weighted-boundary and its boundary-topology child. No second round trip or new umbrella parent is necessary."
    },
    {
      "cluster": "E",
      "doubt": "G2-G3 class addition and total energy",
      "decision": "Use D's single actual-collar class-addition action for all three boundary kinds. Keep energy convergence, not exact equality of continuation energies. The E gluing energy estimates may use their direct neck estimates without acquiring the reverse dependency on the class-addition parent."
    },
    {
      "cluster": "E",
      "doubt": "G4 topology and native convergence",
      "decision": "Do not import the ordinary polygon FullConverges acceptance interface merely for symmetry. The chosen direct continuation topology needs the new convergence-topology attachment and limit-energy theorem. If a later implementation instead uses FullConverges, it must prove exact readback to these same strip limits; that is not already supplied by the draft."
    },
    {
      "cluster": "E",
      "doubt": "G5 implementation granularity",
      "decision": "Retain physical frame continuity, source identifications and equation continuity when their different consumers require those precise outputs. They are not three independent choices of frames. Absorb composition local fullness and end-breaking compact escape into their collar constructions. Conversely, split nearby-strip recovery into global closeness, completed coordinates and the converse equation, with the additional autonomous phase normalization for end breakings."
    },
    {
      "cluster": "E",
      "doubt": "G6-G7 identity and both ends",
      "decision": "Keep the identity collar at every index-zero identity solution, then identify its count separately. One end-breaking theorem may cover input and output attachments with the prescribed opposite source translations; do not impose a phase on the continuation component or quotient the complete continuation strip."
    },
    {
      "cluster": "E",
      "doubt": "W1-W2 weighted boundary placement",
      "decision": "Keep boundary manifold structure and parity downstream of gluing, under weighted-boundary. Keep identity-face-count as the one weighted identity-term assertion: its fibre identification and unit coefficient concern the same counted object. The compactification parent still requires its own actual topology, not a manifold boundary theorem."
    },
    {
      "cluster": "E",
      "doubt": "T1-T3 triangular comparison",
      "decision": "Use D's shared fixed-K topology and class constancy for the moving chain maps. Remove independent-weighted-map from identify-triangular-complex; its independent ordinary-stage comparison remains with identify-end-complexes. Define the cylindrical continuation evaluation from the common labelled character, then prove its autonomous restriction; stageContinuationWeight is only a compact-model specialization. Retain the explicit transpose/carrier adapter in the final assembly."
    },
    {
      "cluster": "E",
      "doubt": "Required round trip and divergence inventory",
      "decision": "Keep only the triangular-based round trip required by ChainRetract. The manuscript and published translatedData already fix its two selected comparisons, two relative directions, identity at zero and broken comparison limit at infinity. The new choices in composition-preglue, composition-uniform-frames, composition-source-identifications, composition-coherent-corrections and their end-breaking counterparts are auxiliary constructions to be made once, not permissions to reselect A, K, c* or δ. Keep the one-phase end-breaking normalization; it removes the actual autonomous translation mode. Neutralize unspecified norm conventions in the frame records and correct the σ-dependent source. The native-topology commitment in parameter-unbroken-convergence, both collar records and parameter-boundary-topology must be discharged through the explicit convergence-topology action. Drop the duplicated fixed-limit completion records. Keep the common coefficient label and autonomous weight comparison because the manuscript explicitly prescribes them."
    }
  ],
  "prohibitions": [
    "Do not change any parent's id, title, statement or status, or describe the identity/composition gluing parent as if it asserted interior end-breaking collars.",
    "Do not publish edits to held actions, including pair-square--disc-boundary-weight, uniform-right-inverse, collar-coverage--trine-slice-closeness and the retained parameter-data, section and Fredholm lanes.",
    "Do not identify a candidate relative family with the retained family before its exact selected-member, endpoint and track attachment is supplied.",
    "Do not introduce a central-only relative perturbation, seed endpoint comparison, independently selected end datum, second round-trip homotopy or extra translation quotient.",
    "Do not commit the disc programme to a conformal or unscaled completion before the same actual operator family and norm attachments are fixed with the inverse lane.",
    "Do not infer a uniform estimate from pointwise norm equivalence, individual end decay, smooth dependence on an unbounded parameter, or a bound on unit-scale energy.",
    "Do not differentiate a parameter-dependent boundary problem on a product Banach space before constructing its actual source trivialization.",
    "Do not treat small physical values as completed-source membership, a completed zero, or smallness of the independent homotopy parameter.",
    "Do not count a constant-label enlargement as an equivalence of analytic moduli spaces; it is a coefficient-class attachment only.",
    "Do not replace an extracted subsequence, level, bubble witness, cap or correction by an independently selected witness in a downstream action.",
    "Do not use indexZeroContinuation_finite as an isolation-plus-compactness theorem; its actual nonpositive-energy hypothesis must remain visible.",
    "Do not call the proposed extraction list a compactification until the topology, native interior identification and limit uniqueness are supplied.",
    "Do not duplicate actual H_tau collar class addition in E, disc physical-jet convergence across A/B, disc-building construction across B/C, or base bubble shape across B/C.",
    "Do not promote any record from declaration existence, a supporting template, compiler receipts or a narrower supplied-hypothesis theorem.",
    "Preserve pruned source material and original records outside the active graph, and preserve the frozen layout during ordinary record and evidence updates."
  ]
}
```
