# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: uniform-right-inverse--disc-nodal-inverse

Source: `research/agents/weight_actions/discnodal/referee/REPORT.md`

## Referee report: the nodal limit operators of the minimal-disc faces

**Action:** `uniform-right-inverse--disc-nodal-inverse` (new, an input of `uniform-right-inverse`, which stays Open).
**Date:** 7 December 2026. **Referee:** `driref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it, with the section rules turned into headings by the
> coordinator and nothing else changed. Its notes, its compiled check and its instance-search probe are in the lane
> folder `research/agents/disc_right_inverse/referee/` (not tracked); the files are copied next to this report in
> the lane's working folder. The corrections it required are applied in the published record; see the list at the end.

VERDICT: recording uniform-right-inverse--disc-nodal-inverse as Formalized is justified after seven record-text changes (M1–M7; no H finding); leaving uniform-right-inverse Open with the added arrow is the honest record.

RECEIPT (my check): research/agents/disc_right_inverse/referee/Check.lean — leanq check --agent driref, time
2026-12-07T12:47:07+0100, exit code 0, 93.7 s, source_sha256 23e351458d646b73106ecc16955de4516a7f0562eae01ea58aeb551fe4d5931c.

REPORT — independent statement referee `driref`: proposed new action uniform-right-inverse--disc-nodal-inverse
(split from the Open action uniform-right-inverse), 7 Dec 2026.
The Lean proves the proposed statement on the actual operators, with the same chosen chart in one structure, only
the stated hypotheses and three axioms. The record must say plainly that the right inverse itself is formal (it
exists for ANY bounded node evaluation, given published regularity) and that this action's own content is the
physical node evaluation and the packaging of one chosen chart with its inverse.

Paths are relative to /Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1; DRI =
JainFirst/Unconditional/DiscRightInverse. My compiled check: research/agents/disc_right_inverse/referee/Check.lean
(theorem names below without file are from it).

### A. Genuine prerequisite, or bookkeeping?
* Input shape. eventually_exists_uniform_rightInverse_of_nodal_splice (JainFirst/Native/GluingNodalMatchingNorm.lean:
  130-154) takes exactly D, D', ev, ev', Q, Q', K, hQ, hQ', hK (plus T, cut, patch, merge and their estimates).
  NodalInverseData (DRI/NodalData.lean:44-59) is exactly that block plus R (my nonempty_nodalInverseData_iff), and
  NodalFaceInverse.nodal (DRI/Nodal.lean:109-110) is a NodalInverseData of the actual D_disc, D_strip, ev_disc,
  ev_node (my section-6 example: `N.nodal : NodalInverseData N.disc.operator
  (selectedSection G φ P hw hs (chordStationaryStrip (P.data s) z)).linearization N.disc.discEvaluation
  (faceNodeEvaluation … N.disc.evaluation.centre)`). My nodalData_feeds_nodal_splice feeds any such bundle to the
  published theorem (output bound 2·A·N.bound·B); nodalData_bound_feeds_splice feeds the stored R with a bound C on
  ‖R‖ to StripGluing.eventually_exists_uniform_rightInverse_of_splice (output 2·A·C·B), so the carrier constant
  on ‖R‖ is usable as stated.
* Literature. This is the input step of the uniform-inverse construction of McDuff–Salamon §10.5 (Prop. 10.5.1,
  the record's ms-right-inverse): the linearized operator of the nodal configuration on pairs with
  ξ_disc(mark) = η(node) is onto with a bounded right inverse, and the uniform inverses of the glued operators are
  built from it by cut-off and patching. So it is a
  genuine prerequisite of the chosen splice route, not a verification chore.
* Vacuity — said plainly. Given the published regularity, the right inverse is abstract nonsense:
  nodalPair_rightInverse_norm produces R for ANY bounded ev' (the correction ξ ↦ ξ − K(ev ξ − ev' η)); the proof of
  nonempty_nodalFaceInverse (DRI/Nodal.lean:165-187 → NodalData.lean:124-132) passes faceNodeEvaluation in without
  using any property of it; ev_node enters only through ‖ev_node‖. The mathematical inputs are all published:
  surjective Fredholm sliced disc operator and evaluation onto its kernel (round-minimal-disc-charts), invertible
  stationary linearization (mixed-regularity--stationary-index-zero). The "one bound for the finite carrier" is a
  maximum over a finite set. The real content specific to this action is (i) the node evaluation ev_node and the
  proofs that it is the physical evaluation at the node in the same brane chart as ev_disc (so the matching kernel
  is the classical one on which a splice can be built), and (ii) one structure holding one chosen chart with all
  operators and inverses typed by it. Stronger than claimed (my check, section 4): ker D_disc has dimension dim L
  (finrank_disc_ker), ev_disc is injective on it (discEvaluation_injective_ker), the matched operator is injective
  (matchedOperator_injective) and R is its two-sided inverse (inverse_comp_matchedOperator); so for a given chart
  R and K are unique and Q_strip is the inverse (nodal_stripInverse_eq). Only Q_disc and the chart are choices.
* Can a splice lane use it as is? Base point: no lock-in — the chart's centre is THE base point over the chord end
  (centre_eq_lowerBasePoint / _upper), so ev_node depends only on the face and the node
  (nodeEvaluation_canonical_lower / _upper). Exponent: 4, the strip's; the published disc sections exist for every
  q > 2. Spaces/norms: unweighted W^{1,4} on the slice kernel of the disc, W^{1,4}_δ on the strip, L⁴ targets —
  the fixed (limit) norms; scale-dependent norms live in the splice theorem's free Eg, Fg; no lock-in. Node: a
  parameter, the same real number as the node of the published preglue (`ordinaryPreglue a node hε`).
  REPRESENTATIVE: the one real lock-in. The chart's disc is its own representative marked at 1; the published
  preglue (face-pregluing) and residual control (face-pregluing--disc-residual) use fibreRepresentative a =
  Quotient.out a.2.val (JainFirst/Native/NativeDiscFacePreglueFibre.lean:57-59), inserted as w ↦ u(mark·w)
  (NativeDiscFacePreglueMap.lean:61). The only relation is a disc automorphism f with chart.disc =
  fibreRepresentative a ∘ f, f(1) = its mark (my chart_rep_reparametrizes); after the rotation by the mark the two
  differ by an automorphism fixing 1 (a dilation/translation of the half-plane, i.e. a change of insertion scale
  and node). Nothing transports the chart or R along f. A splice lane must either transfer the chart (the
  published chart contract hard-codes the mark at 1: orbit fields and evaluation at 1, RoundDiscEndpointChart.lean)
  or preglue the chart's representative (the generic exists_residualControl accepts any holomorphic attached disc,
  but face-pregluing--disc-corrections corrects "the same actual" preglues of fibreRepresentative). The record says
  this remains with uniform-right-inverse — correct. Practical: at the concrete face types Lean's instance search
  does not synthesize the norm on the matching kernel or on maps out of it (authors' caveat, reproduced by my first
  run: `Norm ((Lp × StripLp) →L ker)`, `Norm (ker →L Eg)` fail); my probe referee/NormProbe.lean shows the
  normed-space instances on the sources, the product and the matching kernel ARE found, but the operator-norm
  instance on maps into/out of the concrete matching kernel (‖N.nodal.inverse‖, ‖patch t‖) is not, even at
  synthInstance 2·10⁶ heartbeats / size 8192 (genuine failure, 24 s). A splice lane must state those norms through
  the abstract bundle (as Nodal.lean does with inverseNorm, and as my section-0 lemmas do) or supply the instance
  by hand. Friction for the consumer, not a defect of the statement (L1).

### B. Disc side
* D_disc = c.marked.linearization ∘ slice.ker.subtypeL (DRI/DiscChart.lean:93-94; pin_bundle, rfl) — literally the
  operator A of DiscEndpointChart and of nodalPair_rightInverse_norm's docstring. Fredholm, index dim L, onto from
  the published sliced regularity (DiscChart.lean:104-120). ev_disc = c.evaluation.derivative = fderiv ℝ
  c.evaluation.evaluation 0 (DiscChart.lean:98-99, 128-129; pin_bundle), the derivative of the literal intrinsic
  evaluation at the mark 1 (GraphDiscNativeEvaluation: `evaluation x = extChartAt y (z) − extChartAt y y` with
  `embed z = map x 1`), onto on ker D_disc (DiscChart.lean:135-137).
* DiscFaceChart (DiscChart.lean:63-80) has exactly the witnesses of the published
  exists_graphVertex/StageNativeFibreEndpointSection_intrinsic (GraphVertexDiscEndpointCoverage.lean:77-93,
  GraphStageDiscEndpointCoverage.lean:80-96): representative, quotient, mark = 1, planes, marked section of full
  index dim L + 2, evaluation, endpoint geometry; Disc.lean:81-83 fills the structure from the published theorem
  field by field. It satisfies the published DiscEndpointChart (Disc.lean:64-67). Face fibres = published fibres
  (pin_faceFibre, rfl); face branes = published vertex/stage branes (pin_faceBrane_false/_true, rfl).
* Q_disc and K are derived, not supplied: Q_disc from StripGluing.exists_rightInverse_of_surjective_fredholm
  (DRI/Abstract.lean:42-45), K from finite-dimensionality and kernel surjectivity (Abstract.lean:64-68), produced
  inside exists_nodalInverseData (NodalData.lean:124-132).
* Representative: the chart's own (marked at 1), one Classical choice (Nodal.lean:185; Carrier.lean:54-56). Its
  relation to fibreRepresentative: see A. Not needed for THIS statement (the limit operator is that of the chosen
  representative); its absence is stated honestly in the proposed assumptions, E8 and the appended sentence.

### C. Strip side
* D_strip = (faceStripSection …).linearization, and faceStripSection = selectedSection G φ P hw hs
  (chordStationaryStrip (P.data s) z) by rfl (pin_faceStripSection; Nodal.lean:83-86), = fderiv of the retained
  chart at 0 (pin_strip_fderiv). Q_strip: stripInverse = (Cz).linearization.inverse, two-sided by
  stationaryRetainedLinearizationInvertible (DRI/NodeEvaluation.lean:619-635); the bundle allows any right inverse,
  but every right inverse IS stripInverse (nodal_stripInverse_eq).
* ev_node (NodeEvaluation.lean:303-306, 455-463; Nodal.lean:91-96) = braneChartReading B y ∘ (frame of the retained
  chart at its centre at (s₀, side))⁻¹ ∘ (bounded continuous value at (s₀, side)) — unfolded in
  pin_lowerNodeEvaluation (rfl). Target: (faceBrane G φ s upper).modelSpace — literally the same type and normed
  space as ev_disc's target (both are arguments of one NodalInverseData, one P); same brane (the realization branes
  of selectedSection are B₀ below and nativeStageBrane s above, SelectedSection/Main.lean:153-157; the published disc
  evaluations use the same); same base point y = disc.evaluation.centre (Nodal.lean:110), which is the unique base
  point over the chord end.
* Defining property — proved and meaningful: for EVERY element x, tangent map of the brane embedding at y sends
  ev_node x to frame⁻¹(value of x at the node) (lower/upperNodeEvaluation_spec, NodeEvaluation.lean:468-486); every
  value at the boundary node lies in the retained plane (value_mem_planes_lower/upper, 150-165, by closure from the
  generating jets); for smooth core variations ξ it is frame⁻¹(ξ(node)) (517-541) and the derivative of the actual
  node value of the states t·x (_variation, 582-614). Disc side: the same reading of frame_disc⁻¹(ξ(1))
  (DRI/DiscReading.lean:54-152). Matching condition = equality of the physical tangent vectors at the node, for
  smooth variations (DRI/Agreement.lean:73-128). Geometrically correct.
* Role of the chosen left inverse: braneLeftInverse (NodeEvaluation.lean:196-201) is a Classical.choose left inverse
  of the injective tangent map — arbitrary off the brane tangent space. On its actual inputs it is canonical: every
  frame⁻¹(value at node) is brane-tangent (plane clause + value_mem_planes) and the tangent map is injective, so
  ev_node is the UNIQUE continuous linear map with the _spec property (my lower/upperNodeEvaluation_unique, every
  element, not only smooth ones). The authors' docstring (NodeEvaluation.lean:38-39) cites a theorem
  `nodeEvaluation_unique` that does not exist; their _eq_mfderiv_extChartAt (548-576) covers smooth jets only.

### D. Matched inverse and bound
* The bundle's inverse is exactly nodalPair_rightInverse_norm on the actual inputs (NodalData.lean:114-120;
  restate_lower / restate_upper with the concrete brane, strip section and node evaluation written out, read with
  nonempty_nodalInverseData_iff for the flat form with ‖R‖ ≤ (1 + ‖K‖(‖ev_disc‖ + ‖ev_node‖))·max ‖Q_disc‖ ‖Q_strip‖).
* One constant per stage for the complete carrier: exists_common_nodalFaceInverse (DRI/Carrier.lean:47-59) over
  OrdinaryFaceCarrier P s = Σ chord, Σ side, fibre (JainFirst/Unconditional/DiscResidual/Faces.lean:162-163; finite,
  178-181) — all chords, both sides, all fibre elements. C = max over the finite carrier of the chosen ‖R‖: no
  quantitative content. It depends on the node assignment: through ‖ev_node‖ ≤ ‖reading‖·‖frame⁻¹(s₀)‖·‖value‖
  (NodeEvaluation.lean:316-322) and because the charts are chosen per (face, node) by Classical.choice
  (Carrier.lean:54-56) — a different node assignment may re-choose the charts. No uniformity in the node is claimed
  (correct; the published residual control also carries exp(δ(|node|+1/4))). My exists_fixed_charts_common_bound
  shows the cheap better shape: one chart per face chosen before the nodes, kept for every node assignment, and C
  bounding N.nodal.bound (the quantity the published splice theorem outputs), hence ‖R‖.

### E. Same witnesses
NodalFaceInverse (Nodal.lean:103-110) carries the chart and the nodal data typed by the chart's own operator,
evaluation and base point; the strip section is a function of (P, hw, hs, z), not a choice; nothing is re-chosen
between clauses (pin_bundle). The carrier family is one structure per face. Across node assignments the chart is
re-chosen (see D) — harmless for the stated per-assignment claim; DiscFaceChart.exists_nodalFaceInverse
(Nodal.lean:165-175) lets a consumer keep a chart fixed.

### F. Scope
Proper stages s ≠ ∅ only (hs in every theorem; selectedSection exists only there). P(∅) and the local trine datum
S are not covered; the authors' survey (STATE-dri-s.txt S3) is accurate in substance: there the stationary charts
are existential, available only at a selected datum / under OriginalLocalPacket, and invertibility and a node value
reader are derivable but not published as statements. The proposed statement says "every stage s ≠ ∅", one chart
per face (its own representative — said in the assumptions), a constant per node assignment. The remainder (∅, S,
representative relation, the geometric splice uniformly in the scale) is said to stay with uniform-right-inverse.

### G. Hypotheses of the closing theorems
nonempty_nodalFaceInverse (Nodal.lean:181-187): graph data {V E} [Fintype V] [Fintype E] [DecidableEq V]
[DecidableEq E] (G) (φ), {axes} {εL} {F} {aL}, the member P, {δ} (hw : StageWeight G φ P δ), {s} (hs : s ≠ ∅), z,
upper, a, s₀. DiscFaceChart.exists_nodalFaceInverse: the same plus the chart c. exists_common_nodalFaceInverse /
_at / exists_common_bound_nodalFaceInverse: P, hw, hs and the node assignment (or s₀). The exponent is fixed at 4
(discExponent). Nothing else — no finding.

### H. The proposed record, sentence by sentence
Marks: H blocks recording as Formalized; M text must change before publication (exact text given); L optional.
No H finding.

§0 What changes. Correct: new action Formalized, uniform-right-inverse Open with statement unchanged, one arrow
new → uniform-right-inverse (the direction is right: the new action is an input of the Open one), claim released.
All inputs of uniform-right-inverse stay Formalized (face-pregluing, mixed-regularity, new), so its adaptive bold
border is unchanged. (L) The new node needs a position in panel compactness-nonlinear without regenerating the
frozen layout.

§1 Title. (M1) "Invert the node-matched minimal-disc face operators" reads as closing the parent's object (the
operators at the preglues). Use: "Invert the nodal limit operators of the minimal-disc faces".

§1 Statement. Correct and complete in scope (s ≠ ∅, chosen chart, formula bound, constant per node assignment,
complete carrier). (M2) The node evaluation is described imprecisely ("reads the value of a strip variation at a
node"): the value is a vector of the retained plane and becomes a tangent vector only through the inverse retained
frame. Replace "and the node evaluation reads the value of a strip variation at a node on the same side in the same
brane chart at the same base point" by: "and the node evaluation sends a strip variation to the vector of the same
brane's model space whose image under the tangent map of the brane embedding at the same base point is the inverse
of the retained frame (at the centre) applied to the variation's value at the boundary point (s₀, 0) of the lower
side or (s₀, 1) of the upper side". (L) After "choose once a native marked disc chart of a" add "(its own
representative, marked at 1)".

§2 needs. The four proposed inputs are right and sufficient: all are Formalized on origin/main, and their
transitive closure (131 actions, all Formalized) contains ordinary-stage-data, mixed-regularity--selected-weight,
face-pregluing and vertex-brane. No other action is required: nodalPair_rightInverse_norm is an abstract
Banach-space lemma, published (JainFirst/Native/GluingNodalMatchingNorm.lean, unchanged on origin/main, with its own
GluingNodalMatchingNormAudit.lean) with exactly three axioms (my guard); listing its file under an Open action is
bookkeeping, not an unmet obligation — list the file in the new action's `files` too (M3). The brane-validity
lemmas used directly (nativeStageBrane_valid, injective_nativeStageParam in Pairwise/StageBraneGeometry.lean;
V4.graphBranes_valid) are infrastructure already used by the inputs' own statements (realization branes of
mixed-regularity--selected-physical-section, endpoint branes of round-minimal-disc-charts); the file
StageBraneGeometry.lean is listed only under small-energy, whose content (selected-stage derivative bounds) is not
an input — no need. (L) Listing ordinary-stage-data and mixed-regularity--selected-weight directly would mirror
mixed-regularity--stationary-index-zero.

(M3) `files` is missing from the proposal. Add: JainFirst/Unconditional/DiscRightInverse/{Abstract, Brane,
DiscChart, DiscReading, Disc, NodeEvaluation, NodalData, Nodal, Agreement, Carrier, Audit}.lean, and the published
files the proof rests on directly: JainFirst/Native/GluingNodalMatchingNorm.lean,
JainFirst/Native/GluingNodalMatching.lean (nodeDifference), JainFirst/StripGluingInverse.lean
(exists_rightInverse_of_surjective_fredholm).

§3 assumptions. Accurate. (L) House style: open with "Finite graph G with incidence enumeration φ;".

§4 evidence.
E1 correct. (L) toDiscEndpointChart is in Disc.lean (Disc.lean:64), not DiscChart.lean.
E2 correct.
E3 (M4) "the reading does not depend on the chosen left inverse of the embedding's tangent map
(_eq_mfderiv_extChartAt)" overstates the cited theorem (smooth jets only), and _variation is also a smooth-variation
statement. Replace from "the reading does not depend" to the end of that sentence by: "for smooth core variations
it is mfderiv (extChartAt B.model y) y w for every brane vector w with that image
(lower/upperNodeEvaluation_eq_mfderiv_extChartAt) and the derivative of the node value of the chart maps along
t·x (_variation); for every element of the source it is the unique continuous linear map with the _spec property
(every value at the node is tangent to the brane and the tangent map is injective), so the left inverse chosen in
its definition plays no role." (L) NodeEvaluation.lean:38-39 cites `nodeEvaluation_unique`, which does not exist
(docstring only).
E4 correct (smooth variations).
E5 correct. (M5) Append: "The existence of R and its bound use only the regularity of the disc chart (surjective
Fredholm operator, evaluation onto its kernel) and the invertibility of the stationary linearization:
nodalPair_rightInverse_norm gives R for every bounded node evaluation, which enters only through its norm. What is
specific to this action is the node evaluation (E3), which makes the matching kernel the physical one on which the
splice of uniform-right-inverse is to be built, and one structure holding the chosen chart with all its operators
and inverses. The matched operator is in fact injective (ker D_disc has dimension dim L and ev_disc is injective on
it; D_strip is invertible), so R is its two-sided inverse, determined by the chart (referee check)."
E6 (M6) Append: "C is the maximum of these norms over the finite carrier; it is no estimate, and it depends on the
assignment of nodes (the charts are chosen per face and node)."
E7 correct. (L) Add: "(at the concrete face types the operator norm on maps
into/out of the matching kernel is not found by instance search; consumers state it through NodalInverseData,
as Nodal.lean does)".
E8 (M7) The parenthetical reason for ∅ and S is incomplete. Replace "(their published charts at stationary strips are
existential and are not chosen here)" by "(there the retained charts of stationary strips are existential and
available only at a selected datum or under the original local packet, and their invertibility and a value reader
at the node are derivable but not published as statements)"; and after "the relation of the chart's disc
representative to the representative of the published preglue" add "(a disc automorphism; nothing is transported
along it)".
E9 correct: 11 modules, receipts current; the 159 guards are exactly the 159 user-level public declarations of the
ten modules (my comparison against the environment; the other 44 public constants are structure auxiliaries:
mk, rec, casesOn, recOn, noConfusion, ctorIdx, injEq, sizeOf_spec), and all 375 constants of the ten modules
(private and auxiliary included) have exactly propext, Classical.choice, Quot.sound (my scan). The evidence path
form evidence/… matches blueprint/evidence.

§5 appended sentence for uniform-right-inverse. Accurate and honest; it keeps uniform-right-inverse's statement and
lists what remains (∅, S, the representative relation, the splice uniformly in the scale and the node). (L) After
"the representative of the published preglue" add "(they differ by a disc automorphism, i.e. after the rotation by
the mark by a change of insertion scale and node)".

§6 reference. ms-right-inverse (MS §10.5, Prop. 10.5.1) fits. (L) oh-gluing (Oh, Thm 15.5.2, gluing broken
trajectories) is a strip–strip reference, not one for the disc–strip limit operator; drop it or say so in the note.

§7 source checks. Accurate (my explicit-binder restatements agree). §8 coordinator checks: agree.

### Findings summary
H: none.
M1 title; M2 statement (node evaluation wording); M3 `files` missing; M4 E3 (left-inverse independence citation);
M5 E5 (vacuity disclosure); M6 E6 (the constant is a finite maximum, node-assignment dependent); M7 E8 (reason for
∅ and S; no transport along the representative automorphism). Exact texts in H.
L1 concrete-type operator norms on the matching kernel are not synthesized (E7 note); L2 docstring
NodeEvaluation.lean:38-39 cites nonexistent `nodeEvaluation_unique`; L3 E1 file attribution (toDiscEndpointChart is
in Disc.lean); L4 statement: "(its own representative, marked at 1)"; L5 assumptions house style "Finite graph G
…"; L6 needs: optionally list ordinary-stage-data and mixed-regularity--selected-weight; L7 reference oh-gluing is
strip–strip; L8 appended sentence: name the automorphism; L9 layout position without relayout; L10 shaping options
in K (fixed-chart carrier form with a bound on N.nodal.bound; R is a two-sided inverse; the representative transfer
as its own Open input).

### I. My compiled check
research/agents/disc_right_inverse/referee/Check.lean (module; public import of DRI.Carrier, DRI.Agreement,
GluingNodalMatchingNorm; import all of the ten lane modules; import Lean). Receipt (leanq, agent driref, strict,
warnings as errors): time 2026-12-07T12:47:07+0100, exit_code 0, elapsed 93.7 s, source_sha256
23e351458d646b73106ecc16955de4516a7f0562eae01ea58aeb551fe4d5931c (research/agents/coordinator/checks/
leanq-receipts.jsonl). Three earlier runs of mine failed on my own statements (a heavy whnf in an ↔ with the
published existential — dropped; norms at the concrete face types — the authors' caveat, reproduced, replaced by
the abstract-bundle forms; a projection out of ∃ — fixed).
Contents:
0. Abstract (stated before any local instance): nonempty_nodalInverseData_iff (the bundle = flat Q, Q', K, R with
   the equations and ‖R‖ ≤ (1 + ‖K‖(‖ev‖ + ‖ev'‖))·max ‖Q‖ ‖Q'‖); matched_injective_of;
   nodalData_feeds_nodal_splice (any bundle → eventually_exists_uniform_rightInverse_of_nodal_splice with abstract
   T, cut, patch, merge; output ‖S‖ ≤ 2·A·N.bound·B); nodalData_bound_feeds_splice (stored R with ‖R‖ ≤ C →
   StripGluing.eventually_exists_uniform_rightInverse_of_splice; ‖S‖ ≤ 2·A·C·B).
1. rfl pins: pin_faceBrane_false/_true, pin_faceStripSection, pin_faceFibre, pin_bundle (D_disc =
   marked.linearization ∘ slice.ker.subtypeL, ev_disc = evaluation.derivative = fderiv of the literal evaluation,
   ev_node = faceNodeEvaluation … at disc.evaluation.centre, matched operator =
   (D_disc.prodMap (selectedSection … (chordStationaryStrip …)).linearization).domRestrict (nodeDifference …).ker),
   pin_lowerNodeEvaluation (chart reading ∘ frame⁻¹ ∘ value at (s₀, 0)); pin_strip_fderiv (= fderiv of the
   retained chart at 0).
2b. chart_rep_reparametrizes (chart.disc = fibreRepresentative a ∘ f on the closed disc, f(mark 1) = its mark).
3. centre_eq_lowerBasePoint/_upper, nodeEvaluation_canonical_lower/_upper, lowerNodeEvaluation_unique/_upper (every
   element).
4. nodal_stripInverse_eq, finrank_disc_ker, discEvaluation_injective_ker, matchedOperator_injective,
   inverse_comp_matchedOperator.
5. restate_lower, restate_upper (concrete operators written out, Nonempty NodalInverseData), restate_carrier.
6. `N.nodal : NodalInverseData` of the written-out actual operators (example).
7. exists_fixed_charts_common_bound.
8. 17 enforced `#guard_msgs` `#print axioms` (nonempty_nodalFaceInverse, exists_common_nodalFaceInverse(_at),
   exists_common_bound_nodalFaceInverse, NodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff,
   DiscFaceChart.discEvaluation_reading, lower/upperNodeEvaluation_spec, lowerNodeEvaluation_variation,
   stripInverse_spec, DiscFaceChart.toDiscEndpointChart, nodalPair_rightInverse_norm,
   eventually_exists_uniform_rightInverse_of_nodal_splice, StripGluing.exists_rightInverse_of_surjective_fredholm,
   stationaryRetainedLinearizationInvertible, exists_graphVertex/StageNativeFibreEndpointSection_intrinsic): all
   [propext, Classical.choice, Quot.sound]. Exhaustive run_cmd scan: "DRIREF_SCAN constants=375 public=203" — every
   constant of the ten lane modules (import all) has only those three axioms; "DRIREF_OWN 32 referee constants" —
   the same for every theorem of my file.

### J. Hygiene
* grep over DRI/*.lean: no sorry, axiom, native_decide, unsafe, admit, implemented_by, extern, opaque.
* No existing file edited by this lane: `git status` shows DRI/ untracked and only .gitignore, README.md (at the
  start) and AGENTS.md (appeared during the review) modified — all three by another session, not by this lane or
  by me. Origin/main is 13 commits ahead of HEAD with additions only (+ coordination.md); none touches the lane's
  import closure, so the local builds stand for origin/main.
* Receipts: `python3 research/agents/weight_actions/check_receipts.py JainFirst/Unconditional/DiscRightInverse` →
  "11 modules, all match; TOTAL 11 modules, 0 stale".
* Audit.lean: 159 `#guard_msgs` + `#print axioms`, every print guarded; the guarded names are exactly the 159
  user-level public declarations of the ten modules (computed from the environment by my run_cmd, compared by
  script; none missing, none extra). Its statement examples are correct but weaker than mine.
* Axioms: all 375 constants of the ten modules (the authors' count) — propext, Classical.choice, Quot.sound only.

### K. Verdict and shaping
Recording uniform-right-inverse--disc-nodal-inverse as Formalized: justified after M1–M7 (no H). The statement is
proved for the actual operators and evaluations, with derived (not supplied) component inverses and lift, the node
evaluation in literally the same space, brane chart and base point as the disc evaluation and geometrically the
physical one, one chosen chart kept with its inverse in one structure, and one (trivial, finite) bound for the
complete carrier of every proper stage. It is a genuine prerequisite of the chosen splice route (MS Prop. 10.5.1
input; exactly the input block of eventually_exists_uniform_rightInverse_of_nodal_splice) — but a thin one: its
analytic content is entirely published, and the record must say so (M5).
Leaving uniform-right-inverse Open, statement unchanged, with the new arrow and the appended sentence: honest.

How I would shape it (optional, none blocks):
1. Carrier theorem in the fixed-chart form (my exists_fixed_charts_common_bound, a few lines): one chart per face
   chosen before the nodes and kept for every node assignment, and the constant bounding N.nodal.bound (the output
   quantity of the published nodal splice theorem) and hence ‖R‖. Then "choose once a native marked disc chart"
   holds across nodes, which a splice that moves the node will want.
2. Say in the statement that the matched operator is an isomorphism and R its inverse (proved in my check from
   published facts in ~40 lines) — it removes the arbitrariness of R.
3. Record the representative transfer as its own Open input of uniform-right-inverse: "For every face, relate the
   chosen chart's representative to fibreRepresentative a (the disc automorphism f with chart.disc =
   fibreRepresentative a ∘ f, f(1) = its mark) and transport the nodal inverse to the representative of the
   published preglue, or show the published preglue of the chart's representative is the same preglue family up to
   the induced change of scale and node." It is one self-contained obligation, now buried in uniform-right-inverse.

Also run: referee/NormProbe.lean (usability probe only), exit 0, 2026-12-07T12:49:44+0100, 31.3 s, source_sha256
b2338137f455f103… (the failing 12:47:43 run, exit 1, is documented in its header).
Files written by me: research/agents/disc_right_inverse/referee/{Check.lean, NormProbe.lean, REPORT.txt}; nothing
else changed; no git command that changes anything; no lake build.

### Corrections applied by the coordinator

- **M1** applied: the title is the referee's, "Invert the nodal limit operators of the minimal-disc faces".
- **M2** applied: the statement describes the node evaluation in the referee's words.
- **M3** applied: the files of the action are the lane's modules, `JainFirst/Native/GluingNodalMatchingNorm.lean`,
  `JainFirst/Native/GluingNodalMatching.lean` and `JainFirst/StripGluingInverse.lean`.
- **M4**–**M7** applied in the evidence (the reading and its uniqueness; the plain statement that the right inverse
  itself is formal and what is specific to this action; the constant is a finite maximum that depends on the node
  assignment; the reason for the base stage and the local trine datum, and no transport along the representative
  automorphism).
- **After the report, a change of fact.** The referee's own stronger theorems (points A, C, D and K, proved in its
  check) were ported by the assembly author into two new tracked modules, built strictly with receipts:
  `Canonical.lean` (the unique base point and the canonical, unique node evaluation; the nodal operator is
  bijective and the right inverse is its two-sided inverse; the fixed-chart form of the carrier bound, with the
  explicit bound of the splice theorem; the reparametrization relating the chart's representative to the preglue's)
  and `AuditCanonical.lean` (24 enforced axiom guards). The statement and the evidence therefore say "isomorphism"
  and "one chart per face chosen before the nodes" (shaping options K.1 and K.2) and cite the tracked theorems,
  not the referee's check. The referee did not review the port; it restates what the referee itself proved.
- **L1**, **L3**, **L4**, **L5**, **L7** and **L8** applied (the instance-search remark; the file of
  `toDiscEndpointChart`; "its own representative, marked at 1"; the opening of the assumptions; the reference list
  is `ms-right-inverse` only; the automorphism is named in the sentence appended to `uniform-right-inverse`).
  **L2** is resolved by the port: `nodeEvaluation_unique` now exists (`Canonical.lean`). **L6** (optional direct
  arrows) is not applied. **L9**: the new node joins the panel of `uniform-right-inverse`; the layout tool re-places the 45 existing nodes of that panel (every node of every other panel keeps its position).
  Shaping option **K.3** (a separate Open action for the representative transfer) is not applied; the obligation is
  named in the evidence of `uniform-right-inverse`.
