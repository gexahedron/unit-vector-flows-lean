# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: uniform-right-inverse--base-disc-nodal-inverse and uniform-right-inverse--trine-disc-nodal-inverse

Source: `research/agents/weight_actions/discnodal2/referee/REPORT.md`

## Referee report: the nodal limit operators of the base-stage and local-S minimal-disc faces

**Actions:** `uniform-right-inverse--base-disc-nodal-inverse` and `uniform-right-inverse--trine-disc-nodal-inverse`
(new, inputs of `uniform-right-inverse`, which stays Open).
**Date:** 7 December 2026. **Referee:** `driref2`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it, with the section rules turned into headings by the
> coordinator and nothing else changed. Its notes, its compiled check and its usability probe are in the lane
> folder `research/agents/disc_right_inverse/referee2/` (not tracked); the two Lean files are copied next to this
> report in the lane's working folder. The corrections it required are applied in the published records; see the
> list at the end.

VERDICT A (uniform-right-inverse--base-disc-nodal-inverse): recording as Formalized is justified after the record-text changes M1, M2, M7 (no H finding).
VERDICT B (uniform-right-inverse--trine-disc-nodal-inverse): recording as Formalized is justified after the record-text changes M1, M2, M3, M4, M5 (no H finding).
PARENT uniform-right-inverse: leaving it Open with the two new arrows is the honest record, after M6 (the appended sentence must also name the strip-chart relation that remains).

RECEIPT (my check): research/agents/disc_right_inverse/referee2/Check.lean — leanq check --agent driref2, time
2026-12-07T16:07:17+0100, exit code 0, 62.6 s, source_sha256 2bb35d41b33d68812515bf07fc050bf568288d193aecdc94cc21287bae563662
(research/agents/coordinator/checks/leanq-receipts.jsonl). Earlier run of the same file: 2026-12-07T16:05:35+0100, exit 1,
149.6 s, sha256 f1f755badaddc88cff8f45b4822b27c2eb6def91440aa5278403b3dee1f68990 — the only error was my own `example`
feeding the concrete trine bundle DIRECTLY to the published splice theorem (isDefEq timeout at 1.6·10⁶ heartbeats,
Check.lean:447 of that version); replaced by the bundle-lemma form (see L1).
Usability probe research/agents/disc_right_inverse/referee2/TrineFeedProbe.lean (the same direct trine feed alone, at
8·10⁶ heartbeats): time 2026-12-07T16:15:39+0100, exit 1, 467.5 s, sha256 1cd5044c2b46ac715ea8bda057eb4a00d4580499a3f8457d8a54516d59cc5838 —
again an isDefEq timeout, at the argument N.nodal.lift_spec (TrineFeedProbe.lean:52:55): the re-synthesized module
instance on ker((fderiv residual 0).comp slice.ker.subtypeL) does not unify with the stored one in practice (L1).

REPORT — independent statement referee `driref2`, 7 Dec 2026. Paths relative to
/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1; DRI = JainFirst/Unconditional/DiscRightInverse.
HEAD = origin/main = 994e8171 at the start; during the review origin/main moved to d7afa9f3 (another session's fetch):
additions only (DiscNonlinear/Scale, PhysicalJets, NativeCylindricalSelectedBrokenWeights*), records changed only for
cross-block-equation--broken-end-weights and nonlinear-estimates; none touches the lane's import closure or the records
below. The ten modules under review are untracked; `git diff --stat` is empty (no tracked file edited).

### A. Prerequisite and shape
* In scope. face-pregluing ("Q is the fixed local trine datum S or an ordinary stage P(s)", the empty stage included),
  face-pregluing--disc-residual (same Q = S or P(s), complete carriers incl. ∅ and S),
  local-index-gluing--disc-face-index (S, P(∅) and P(s)), face-pregluing--disc-corrections (Open; S or P(s)), and the
  recorded remainder of uniform-right-inverse ("Still required here: the same at the base stage and for the local trine
  datum") all put the disc faces of P(∅) and of S in the chosen full proof. Both actions are the input step (McDuff–Salamon
  §10.5 limit operator on the matching kernel) of the splice route already fixed for the proper stages.
* Split. Two actions is right: different hypotheses ((Q, hQ) vs hAcc), different strip charts (retained base product
  chart vs one chosen acceptance chart), different disc-chart sources (graph endpoint sections vs trine/torus endpoint
  acceptance), different branes. Merging would bundle independent conclusions (AGENTS.md). The shared generic part
  (NodeEvaluationGeneral, NodalRegular) need not be its own node (optional, L5).
* Not a bookkeeping artefact, but thin — as in part 1: given published regularity, R exists for ANY bounded node
  evaluation (NodalRegular.lean:58-63 → part-1 exists_nodalInverseData → nodalPair_rightInverse_norm; ev_node enters only
  through its norm), and the carrier constant is a maximum over a finite set (BaseNodal.lean:350-353,
  TrineNodal.lean:300-303). Specific content: (i) the node evaluation of an ARBITRARY realized chart at a centre of its
  core through a canonical value reader (NodeEvaluationGeneral.lean:112-142, 284-486); (ii) at ∅ the invertibility of
  the full derivative of the retained base chart at the stationary strip (BaseStrip.lean:65-89, three published facts
  combined, NodeEvaluationGeneral.lean:531-549); (iii) at S one chosen stationary chart per chord and the packaging of the
  published trine/torus endpoint witnesses (EndpointChart.lean:53-151, TrineDisc.lean:51-124); (iv) one structure per face
  holding the chosen disc chart with all operators and inverses. The record must say this (M2).

### B. Base stage, strip side
* D_strip is literally the full derivative of the retained base chart at its centre: StationaryRegularChart.derivative R
  := fderiv ℝ R.chart.sectionMap R.centre (NodeEvaluationGeneral.lean:526-528), baseStationaryChart has chart :=
  (Q z z c₀).chart, centre := (Q z z c₀).center (BaseStrip.lean:65-77), c₀ = chordStationaryStrip (P.data ∅) z; my
  pin_baseStrip (rfl): derivative = fderiv ℝ (Q z z c₀).chart.sectionMap (Q z z c₀).center, chart, centre, and
  inverse = baseStripInverse. My example (Check.lean, after pin_baseNodeEvaluation) types N.nodal as
  NodalInverseData N.disc.operator (fderiv ℝ (Q z z c₀).chart.sectionMap (Q z z c₀).center) N.disc.discEvaluation
  (baseFaceNodeEvaluation …). Q is the same retained family as the base lanes: RetainedBaseProductChoice
  (Pairwise/NativeBaseStageRetainedProductChoice.lean:38-58; chart/center :63-76), at the selection the one
  retainedBaseProductChoice … hAcc hOff (:83-91) — Selection.lean:91-93 uses exactly it — and the same Q on which
  local-index-gluing--disc-face-index computes the base smoothing index (SmoothingBaseIndex.lean:70ff).
* Invertibility is derived, nothing supplied: realized/centre/map/section/HasFDerivAt/onto from
  RetainedBaseProductChoice.spec (:99-107), Fredholm from hQ.fredholm (NativeBaseStageRelativeRetainedRegistration.lean:51),
  index zero from baseStage_stationary_index_eq_zero (DiscFaceIndex/SmoothingBaseIndex.lean:70); onto + Fredholm + index 0
  ⇒ ker = 0 ⇒ IsInvertible (NodeEvaluationGeneral.lean:531-549); inverse two-sided (:557-567).
* Hypotheses: exactly (Q, hQ) plus graph data, P, the chord, side, fibre element and node — the pair the published
  selection provides (selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices,
  Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean:52-80). No StageWeight, no index, no inverse assumed.
* ASSUMPTIONS A says "the centre of a base product chart is not 0": nothing in the Lean proves Q.center ≠ 0 (grep of the
  NativeBaseStage* files finds no such lemma) — M7.

### C. Trine, strip side
* trineStationaryChart hAcc x := Classical.choice (nonempty_stationaryRegularChart_of_acceptance hAcc _ _)
  (TrineStrip.lean:67-71); the Nonempty is the stationary clause of PairRegularityAcceptance
  (NativeInterface/V2/Strips.lean:182-188), repackaged field by field (NodeEvaluationGeneral.lean:630-637). It is a
  definition, so every face and node at the chord x uses the same chart: TrineNodalFaceInverse types D_strip as
  (trineStationaryChart hAcc x).derivative for every b and s₀ (TrineNodal.lean:76-86); my example: in every carrier
  family (data c).nodal.stripInverse = (trineStationaryChart hAcc c.1).inverse. Stronger (my trineStationaryChart_indep,
  rfl): the chart depends only on (S, δ, x) — two acceptances with DIFFERENT end-gap functions and different proofs give
  the same chart (Classical.choice of one Nonempty type, proof-irrelevant). My pin_trineStrip: derivative is the
  fderiv at the centre, inverse = trineStripInverse, and (chart, centre) is a witness of the stationary clause (realized,
  centre in core over the stationary strip, section zero, Fredholm, onto, index 0).
* No published retained chart that should have been used instead: the stationary regularity of the height datum is
  existential (Pairwise/TrineHeightStationaryRegularity.lean:239-255, "∃ c …, … IsInvertible …"); the certified
  realizations TrineSpatialSectionHasIndex (Pairwise/TrineSpatialSectionHeightFredholm.lean:68-84) are existential and
  carry Fredholm + index only, no surjectivity; TrineSpatialOffCenterRegularity (Pairwise/TrineSpatialOffCenterRegularity.lean:36-60)
  is for nonstationary strips only; Floer/V4/PairExistence/StationaryStripTube.lean is generic tube machinery, not a
  retained chart of S; uniform-right-inverse--prescribed-height / --trine-phase-slice concern splices of isolated
  (nonstationary) pairs and a constant neck model, not the stationary strip of a disc face. The authors' survey
  (TrineStrip.lean:21-26) is accurate.
* Consumer consequence: the local-S smoothing index (local-index-gluing--disc-face-index) is stated on certified
  realizations, this inverse on the acceptance chart; a splice whose operators at the preglues live on another chart of
  the stationary strip must relate that chart to this one. That is a limitation of use, not a defect of the statement
  (the statement is about the limit operator on the named chart, and invertibility at a zero of the section is chart
  invariant mathematically). The record must state it precisely instead of "a consumer must work on this chart" (M4),
  and the parent must list it (M6).

### D. The general node evaluation (NodeEvaluationGeneral.lean)
* Target: lowerChartNodeEvaluation c b₀ B s₀ y : StripW1p δ c.planes 4 →L[ℝ] B.modelSpace (:300-309), and in the bundles
  B = faceBrane G φ ∅ upper / trineArcBrane upper and y = the disc chart's own base point (BaseNodal.lean:97-98,
  TrineNodal.lean:84-86): literally the type of ev_disc, the same brane, the same base point (one NodalInverseData).
  Bounded (norm_chartNodeEvaluation_le :311-320).
* Value reader: stripValueReader δ planes = choose of the published exists_growingStrip_vanishingRepresentative
  (Floer/V4/PairExistence/StationaryStripRepresentatives.lean:308; NodeEvaluationGeneral.lean:112-127): a continuous
  linear map into C₀(closed strip) equal to ξ at every point for every smooth ξ on the closed strip whose weighted jet is
  the element, and lying in the boundary plane at every boundary point for EVERY element. It depends only on (δ, planes)
  — chart-independent. The choose plays no role: my stripValueReader_unique proves that every continuous linear reader
  with the smooth-field property IS stripValueReader (generators are dense, ext_of_jetGenerators :66-98). So
  stripPointValue is the continuous extension of point evaluation from smooth jets — the value at the node.
* _spec for every element (:325-354): uses the plane clause of SectionRealized at b₀ ∈ core and the published plane
  membership of every value; meaningful for every element. _smooth (:359-382) for smooth variations; _variation
  (:457-486) from the variation clause of SectionRealized (derivative of the node map of b₀ + t·x).
* Uniqueness: on generating jets (_unique :387-422) and for every element (StationaryRegularChart.lower/
  upperNodeEvaluation_unique_spec, NodalRegular.lean:115-144). The left inverse chosen in braneTangentLeftInverse
  (:186-194) is invisible on the actual inputs.
* Agreement with part 1 at the proper stages is NOT proved in the lane (grep: no theorem relates
  lowerChartNodeEvaluation to part 1's lowerNodeEvaluation). I proved it: part1_lower_eq_general /
  part1_upper_eq_general (Check.lean:470-497): lowerNodeEvaluation G φ P hw hs z s₀ y = lowerChartNodeEvaluation
  (selectedSection … (chordStationaryStrip (P.data s) z)).chart 0 B₀ s₀ y (same for upper), by the uniqueness theorem
  of part 2 applied to part 1's smooth clause. So the whole-scope theorem's three clauses (part-1 bundles at s ≠ ∅, part-2
  bundles at ∅ and S) use one and the same node evaluation. Worth citing (L10).

### E. Trine disc side (EndpointChart.lean, TrineDisc.lean)
* EndpointChartData (EndpointChart.lean:53-128) has exactly the 40 witnesses/clauses of DiscEndpointChart
  (Floer/RoundDiscEndpointChart.lean:27ff): discEndpointChart_iff (:135-151) destructures the Prop into the structure and
  rebuilds it, both directions — nothing added, nothing dropped.
* D_disc = (fderiv ℝ data.residual 0).comp data.slice.ker.subtypeL — literally the operator of the published sliced
  clauses (sliced_fredholm/_index/_surjective); ev_disc = fderiv ℝ data.evaluation 0, the derivative of the published
  intrinsic evaluation at 0 (TrineNodal.lean:84-86; my restate_trine_T2 and the NodalInverseData example write them out).
  Injective on ker D_disc from the published index (EndpointChart.lean:186-204, 249-253).
* nonempty_trineFaceChart (TrineDisc.lean:110-124) has no hypothesis: lower side NativeHeightTrine.roundEndpointAcceptance
  (Pairwise/NativeHeightTrineEndpoint.lean:50-54: brane trineArcBrane false, J = triangleProductStructure, fibre
  trineNativeBoundaryMaslov false at the chord start) and upper side NativeHeightTorus.roundEndpointAcceptance
  (NativeHeightTorusEndpoint.lean:69-73: trineArcBrane true at the chord end), both at q = 4, unpacked by
  discEndpointAcceptance_iff_charts (RoundDiscEndpointChart.lean:99-107); the fibre is TrineFaceFibre
  (Native/NativeDiscFacePreglueTrineFibre.lean:53-56), which is the actual frozen fibre of S (:71-80).
* Representative: TrineFaceChart.disc is the chart's own representative of b marked at 1 (TrineDisc.lean:54-56), one
  choice of the acceptance's ∃ u. The preglue trineFibrePreglue inserts fibreRepresentative b = Quotient.out b.2.val
  (Native/NativeDiscFacePreglueFibre.lean:57-59) rotated by its mark. My trineFaceChart_published: the chart satisfies the
  published DiscEndpointChart of c.disc and c.disc = fibreRepresentative b ∘ f on the closed disc for a disc automorphism
  f with f(mark) = mark — the only relation. Needed only by the consumer (as in part 1); the record says so (L8).

### F. Base disc side
nonempty_discFaceChart_face (DRI/Disc.lean:100-106) has no s ≠ ∅ hypothesis; faceBrane G φ ∅ false = graphBranes G φ
.vertex and faceBrane G φ ∅ true = nativeStageBrane ∅ (Brane.lean:42-50; my pin_faceBrane_empty, rfl) — the realization
branes of Q (NativeBaseStageRetainedProductChoice.lean:55, :102). Fibre OrdinaryFaceFibre G φ P ∅ z side (part 1's pin_faceFibre holds
for every s). Covered.

### G. Matched inverse and bounds (T1, T2, T4)
* T1: nonempty_baseNodalFaceInverse (BaseNodal.lean:131-139), nonempty_trineNodalFaceInverse (TrineNodal.lean:104-110);
  on a given chart: DiscFaceChart.exists_baseNodalFaceInverse (:117-127), TrineFaceChart.exists_trineNodalFaceInverse
  (:92-100). R is nodalPair_rightInverse_norm on the actual inputs with bound field N.nodal.bound.
* T2: matched_bijective (BaseNodal.lean:158-171, TrineNodal.lean:129-144): bijective, R two-sided inverse, a continuous
  linear equivalence with inverse R; Q_strip of every bundle is the chart inverse (stripInverse_eq). My restate_base_T2 /
  restate_trine_T2 write the operator out ((D_disc.prodMap (fderiv …)).domRestrict (nodeDifference ev_disc ev_node).ker).
* T4: exists_fixed_charts_common_bound_base (BaseNodal.lean:330-353) and exists_fixed_charts_common_bound_trine
  ([Finite chords], TrineNodal.lean:284-303) / _of_scale (0 < εL < π, :307-315): ∃ chart (chosen before the nodes) ∀ node
  ∃ C ∃ data, data c .disc = chart c, nodal.bound ≤ C, inverseNorm ≤ C. Carriers complete: OrdinaryFaceCarrier P ∅ =
  Σ chord, Σ side, fibre and TrineFaceCarrier F aL likewise (DiscResidual/Faces.lean:162-163, 217-219; my rfl examples).
  C depends on the node assignment (ev_node depends on s₀; Q_disc is re-chosen per node by `choose`); no uniformity in the
  node is claimed. Correct.

### H. Matching condition (T3)
discEvaluation_eq_nodeEvaluation_iff (BaseNodal.lean:221-287, TrineNodal.lean:170-236), both sides, smooth variations:
ev_disc v = ev_node x ⇔ (frame_disc 0 1)⁻¹ ξ(1) = (frame_strip centre (s₀, side))⁻¹ η(s₀, side) as model vectors. Both
sides are first identified as images under the SAME injective tangent map of the brane embedding at the SAME base point
(the disc chart's centre). The two tangentSpaceCastModel base points are the same point of the ambient manifold: my
trine_basePoints_agree (data.map 0 1 = strip node = x.val (sideEndpoint upper) = embedding of the centre) and
base_basePoint_over_node (embedding of the centre = strip node of Q's chart at Q.center, both sides).

### I. Whole-scope theorem (Selection.lean:58-115)
Hypothesis GenericHeightAxes only (restated with explicit binders: my restate_selection). The data are obtained once from
the published selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices (:105-109) and returned unchanged;
the trine clause, the base clause (on retainedBaseProductChoice … hAcc hOff with hQ P) and the proper-stage clause (part 1
with hW P) are bound to the same F, aL, δ, gap, hAcc, hOff, hW, hQ. Same selection and same shape as
selectedWeightOrder_discFaceSmoothing_indexTwo (DiscFaceIndex/Smoothing.lean:59). Caveat (L2): the two theorems are
separate existentials; a consumer needing smoothing index two AND the nodal inverses on one datum must take the data of
one of them and apply the hypothesis-level theorems (exists_fixed_charts_common_bound_base/_trine_of_scale, part 1's
exists_fixed_charts_common_bound), which is possible because those take arbitrary (Q, hQ)/hAcc.

### J. Hypotheses of the closing theorems
nonempty_baseNodalFaceInverse: graph data {V E}[Fintype][DecidableEq] G φ, {axes εL F aL}, P, {δ}, Q, hQ, z, upper, a, s₀.
exists_baseNodalFaceInverse: + c. matched_bijective / stripInverse_eq / nodeEvaluation_canonical_*: N.
discEvaluation_eq_nodeEvaluation_iff: N + smooth disc/strip variations (v, ξ, hξ, hv, x, η, hη, hx).
exists_fixed_charts_common_bound_base: P, Q, hQ. nonempty_trineNodalFaceInverse: {εL F aL δ gap} hAcc, x, upper, b, s₀.
exists_fixed_charts_common_bound_trine: hAcc and the instance [Finite chords]; _of_scale: hAcc, 0 < εL, εL < π.
nonempty_trineFaceChart: F, aL, x, upper, b — none. selectedWeightOrder_nodalInverses: axes, GenericHeightAxes.
BaseStrip/TrineStrip node-evaluation lemmas: + hy (the base point lies over the chord end). All allowed; no finding.

### K. The proposed records, sentence by sentence
Marks: H blocks Formalized; M text must change before publication (exact text given); L optional. No H finding.

Header ("Why two", "Sources … 213 enforced three-axiom guards"): correct (the 213 guards are exactly the non-auxiliary public declarations; section M).
(M1, both) `files` is missing for both actions. Add —
  A: JainFirst/Unconditional/DiscRightInverse/NodeEvaluationGeneral.lean, …/BaseStrip.lean, …/NodalRegular.lean,
     …/BaseNodal.lean, …/Selection.lean, …/AuditPart2.lean, JainFirst/Floer/V4/PairExistence/StationaryStripRepresentatives.lean
  B: JainFirst/Unconditional/DiscRightInverse/NodeEvaluationGeneral.lean, …/TrineStrip.lean, …/EndpointChart.lean,
     …/TrineDisc.lean, …/NodalRegular.lean, …/TrineNodal.lean, …/Selection.lean, …/AuditPart2.lean,
     JainFirst/Floer/V4/PairExistence/StationaryStripRepresentatives.lean
  (StationaryStripRepresentatives.lean carries exists_growingStrip_vanishingRepresentative, the value reader of the node
  evaluation; no action of the blueprint lists that file.)

ACTION A.
title: fine (matches part 1's title pattern). panel/group/paper: as part 1. needs: the five inputs are Formalized and
really used — round-minimal-disc-charts (disc charts through part 1's DiscFaceChart), local-index-gluing--base-stage
(RetainedBaseProductChoice, RetainedBaseRelativeEvidence, the selection), local-index-gluing--disc-face-index
(baseStage_stationary_index_eq_zero, SmoothingBaseIndex.lean is in its files), face-pregluing--disc-residual
(OrdinaryFaceCarrier, finite_ordinaryFaceCarrier), uniform-right-inverse--disc-nodal-inverse (DiscFaceChart,
nonempty_discFaceChart_face, faceBrane, NodalInverseData, exists_nodalInverseData, NodalInverseData.isomorphism_of_injective
(Canonical), lowerBasePoint/eq_lowerBasePoint and vertexBrane_valid (NodeEvaluation.lean), discEvaluation_reading_face,
part-1 exists_fixed_charts_common_bound in Selection) — the arrow from part 1 is justified by real use. Transitive closure:
215 actions, all Formalized (mixed-regularity--base-stage, ordinary-stage-data, varying-vertex-data included). Nothing
missing. arrow out → uniform-right-inverse: right direction.
STATEMENT A: correct and complete. Sentence 1 (scope, Q with evidence, face): correct; (L) the parenthetical omits the
vanishing section at the centre and the relative index law of the evidence — harmless. "choose once, before the node":
supported by T4 / exists_baseNodalFaceInverse. Operator/evaluation descriptions: correct (B, D). "The node-matched operator
is an isomorphism and R is its inverse; its norm …; for every assignment of nodes one constant … complete finite face carrier
of P(∅)": correct (G).
ASSUMPTIONS A: sentence 1 correct; (L) attribute "carries it" to selectedWeightOrder_with_originalPacket_and_registered-
BaseRelativeIndices (local-index-gluing--base-stage) rather than to Selection.lean, which only reuses it.
(M7) Replace "(the centre of a base product chart is not 0)" by "(at the retained centre Q.center of that chart, a point of
its core over the stationary strip)" — Q.center ≠ 0 is nowhere proved. "onto by the chart's own clause, Fredholm by the
evidence, of index zero by local-index-gluing--disc-face-index, hence invertible": correct; (L) name the theorem
baseStage_stationary_index_eq_zero. Disc-chart sentence and node/constant sentences: correct. (L) Add: "a splice built on
other charts of the stationary strip must relate them to Q's chart; no such relation is provided here".
EVIDENCE A: every cited name exists (checked against the sources); line numbers to be filled. (M2) Append: "The existence
of R and its bound use only the regularity of the disc chart (surjective Fredholm operator, evaluation onto its kernel) and
the invertibility of the base stationary derivative: nodalPair_rightInverse_norm gives R for every bounded node evaluation,
which enters only through its norm. What is specific to this action is the invertibility of the full derivative of the
retained base chart at the stationary strip (onto by the chart's clause, Fredholm by the evidence, index zero;
baseStationary_isInvertible), the node evaluation of a general realized chart at a centre of its core through the
canonical value reader of the completion (the unique continuous extension of point evaluation from smooth jets), which
makes the matching kernel the physical one, and one structure holding the chosen chart with all its operators and
inverses. The matched operator is injective, so R is its two-sided inverse, determined by the chart. C is the maximum of
the explicit bounds over the finite carrier; it is no estimate, and it depends on the assignment of nodes." (L) cite the
referee's part1_lower/upper_eq_general (the general node evaluation of the retained section at 0 is part 1's).

ACTION B.
title/panel: fine. needs: round-minimal-disc-charts (trine/torus endpoint acceptance files are in its list),
varying-vertex-data (source of the pair acceptance of S; the closing theorems take it as hypothesis hAcc), face-pregluing
(TrineFaceFibre), face-pregluing--disc-residual (TrineFaceCarrier, finite_trineChords), uniform-right-inverse--disc-nodal-
inverse (NodalInverseData, exists_nodalInverseData, isomorphism_of_injective, discExponent): all Formalized and used.
Closure 132 actions, all Formalized — but it does NOT contain local-index-gluing--base-stage or mixed-regularity--base-stage.
(M3) ASSUMPTIONS B ("at the published initial selection it holds — Selection.lean") and EVIDENCE B ("Selection.lean:
selectedWeightOrder_nodalInverses (first clause)") rest on selectedWeightOrder_with_originalPacket_and_registeredBase-
RelativeIndices, a theorem of local-index-gluing--base-stage (its files). Add `local-index-gluing--base-stage` to B's needs
(recommended), or delete both selection references from B.
STATEMENT B: (M5) Replace "with the disc evaluation and the node evaluation defined as for the ordinary stages (the node
evaluation reads, in the model space of the same trine brane at the same base point, the inverse of the chosen chart's
frame at its centre applied to the variation's value at (s₀, 0) or (s₀, 1))" by "where the disc evaluation is the
derivative at 0 of the chart's published endpoint evaluation at the mark 1, in the trine brane of the side read in its
chart at the base point over the chord end, and the node evaluation sends a strip variation to the vector of the same
brane's model space whose image under the tangent map of the brane embedding at the same base point is the inverse of the
chosen chart's frame (at its centre) applied to the variation's value at the boundary point (s₀, 0) of the lower side or
(s₀, 1) of the upper side" — the disc side is not the graph construction of the ordinary stages and the node evaluation is
the general chart construction, not part 1's definition. (L) "a local height 0 < ε < π" → "a local scale 0 < εL < π"
(the assumptions use εL). Rest correct.
ASSUMPTIONS B: sentence 1 correct (with M3). (M4) Replace "the published trine lanes retain no concrete stationary chart
with an onto derivative, so a choice is made here and a consumer must work on this chart." by "the published trine lanes
retain no concrete stationary chart with an onto derivative (the stationary regularity of the height datum and the
certified realizations TrineSpatialSectionHasIndex are existential, the latter without surjectivity), so one choice is
made here, trineStationaryChart hAcc x; it depends only on S, δ and x — not on the end-gap function or on the proof of the
acceptance — so every use at the same S, δ, x is the same chart. A splice built on another chart of the stationary strip
(in particular a chart of the operators at the preglues) must relate that chart to this one; no such relation is provided
here." (L) After "its relation to the representative of the published preglue is not used" add "(a disc automorphism, as
for the ordinary stages; nothing is transported along it)". Last two sentences correct (εL notation, L).
EVIDENCE B: every cited name exists. (M2) Append the analogue of A's text: "The existence of R and its bound use only the
regularity of the disc chart and the invertibility of the derivative of the chosen stationary chart
(StationaryRegularChart.isInvertible from the onto, Fredholm and index-zero clauses of the acceptance): nodalPair_rightInverse_norm
gives R for every bounded node evaluation. What is specific to this action is the choice of one stationary chart per
chord, the packaging of the published trine/torus endpoint witnesses (EndpointChartData is exactly the witnesses of
DiscEndpointChart), the general node evaluation with the canonical value reader, and one structure per face holding the
chosen charts with all operators and inverses. The matched operator is injective, so R is its two-sided inverse. C is the
maximum of the explicit bounds over the finite carrier and depends on the assignment of nodes."

PARENT uniform-right-inverse: stays Open, title and statement unchanged; needs_add [A, B] (all its inputs stay Formalized,
so its bold border is unchanged). (M6) Replace the proposed appended sentence by:
"Update, 7 Dec (nodal inverse, base stage and local trine datum): the same node-matched inverse on the actual components is
now constructed at the base stage P(∅) (uniform-right-inverse--base-disc-nodal-inverse, on the retained base product charts
Q with their registered relative evidence) and for the local trine datum S (uniform-right-inverse--trine-disc-nodal-inverse,
on one stationary chart per chord chosen from the stationary clause of the pair regularity acceptance; the choice depends
only on S, δ and the chord), each with one chosen disc chart per face and, for every assignment of nodes, one bound for the
complete finite face carrier; selectedWeightOrder_nodalInverses gives all three scopes on the data of the published initial
selection. This settles "the same at the base stage and for the local trine datum". Still required here: the relation of
each chart's disc representative to the representative of the published preglue (a disc automorphism), the relation of the
strip charts on which these inverses live (the retained section at s ≠ ∅, Q at ∅, the chosen acceptance chart at S) to the
charts on which the operators at the preglues are taken, bounds uniform in the node, and the geometric splice in
scale-dependent norms that transfers these inverses to the operators at the preglues, uniformly in the scale and the node."
WHOLE-SCOPE paragraph: accurate. NOT CLAIMED paragraph: accurate (coordination, not record text).

### L. My compiled check
research/agents/disc_right_inverse/referee2/Check.lean (module; public import DRI.Selection and GluingNodalMatchingNorm;
import all of the nine modules; import Lean). Receipt at the top. Contents:
0. stripValueReader_unique (the value reader is canonical); pin_lowerChartNodeEvaluation (rfl unfolding: brane reading ∘
   frame⁻¹ at the centre ∘ stripValueReader at (s₀, 0)).
1. Base: pin_faceBrane_empty, pin_baseStrip, pin_baseNodeEvaluation (rfl); NodalInverseData of the written-out operators
   (example); base_basePoint_over_node; restate_base_T1, _T2 (operator written out), _T4; carrier = Σ (rfl);
   the bundle fed DIRECTLY to eventually_exists_uniform_rightInverse_of_nodal_splice with its own Q_disc, Q_strip, K and
   abstract T (compiles at the concrete base types), and through feeds_nodal_splice.
2. Trine: trineStationaryChart_indep (rfl across different gap functions), pin_trineStrip, trineFaceChart_published
   (published DiscEndpointChart + disc automorphism to fibreRepresentative b), trine_basePoints_agree, restate_trine_T1,
   NodalInverseData of the written-out operators (example), restate_trine_T2, restate_trine_T4, carrier = Σ (rfl), one
   chart per chord in every carrier family (example), the bundle fed to the splice through feeds_nodal_splice.
3. part1_lower_eq_general, part1_upper_eq_general.
4. restate_selection (explicit-binder copy of selectedWeightOrder_nodalInverses).
5. 24 enforced #guard_msgs/#print axioms (nonempty_base/trineNodalFaceInverse, both matched_bijective, both
   discEvaluation_eq_nodeEvaluation_iff, exists_fixed_charts_common_bound_base / _trine_of_scale, baseStationary_isInvertible,
   nonempty_trineFaceChart, discEndpointChart_iff, trineStationaryChart, selectedWeightOrder_nodalInverses,
   lowerChartNodeEvaluation_spec/_unique/_variation, StationaryRegularChart.isInvertible / lowerNodeEvaluation_unique_spec,
   exists_growingStrip_vanishingRepresentative, baseStage_stationary_index_eq_zero, NativeHeightTrine/Torus.
   roundEndpointAcceptance, selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices,
   eventually_exists_uniform_rightInverse_of_nodal_splice): all [propext, Classical.choice, Quot.sound]. Exhaustive
   run_cmd scan: "DRIREF2_SCAN constants=460 public=268" — every constant of the nine modules (private included) has only
   those three axioms; "DRIREF2_OWN 24 referee constants" — same for my file.

### M. Hygiene
* grep over the ten modules: no sorry, axiom declaration, native_decide, unsafe, admit, implemented_by, extern, opaque.
* No tracked file edited: `git status` shows the ten modules untracked; `git diff --stat` (whole tree) empty.
* Receipts: check_receipts.py DRI → "23 modules, all match; TOTAL 23 modules, 0 stale". I also checked that each of the
  ten new modules' last strict build receipt has the current source hash, that its published artifact hashes equal the
  current .olean/.olean.private/.olean.server files, and that every recorded dependency artifact hash equals the current
  artifact (no stale dependency): all ten pass. Build times 14:07–15:45 (agents dri-s, dri-d).
* Audit: AuditPart2.lean has 213 #guard_msgs + #print axioms, every print guarded, all expecting exactly the three axioms.
  The 268 public names of my scan = these 213 + 55 structure auxiliaries (mk, rec, casesOn, recOn, noConfusion(Type),
  ctorIdx, injEq, sizeOf_spec): none missing, none extra (script comparison). AuditPart2 has guards only, no statement
  examples (my restatements cover that, L9).
* Raised heartbeats: TrineNodal.lean:278 (6.4·10⁶ on exists_fixed_charts_common_bound_trine) and Selection.lean:58
  (1.2·10⁷ on selectedWeightOrder_nodalInverses) — performance only; both proofs are short term-mode/`choose`
  constructions with no tactic that could hide anything; the statements are re-checked by my restatements.

### N. Verdict and shaping
A: justified as Formalized after M1, M2, M7. The statement is proved on the actual operators (retained base chart Q at its
centre; published disc chart; derived invertibility, inverses and lift; physical node evaluation in the same brane chart at
the same base point), with only (Q, hQ), and the complete carrier bound per node assignment.
B: justified as Formalized after M1, M2, M3, M4, M5. Proved on the published sliced disc operator and endpoint evaluation of
one choice of the published trine/torus witnesses and on one stationary chart per chord chosen from the acceptance, with only
hAcc (and 0 < εL < π for the carrier). The choice is unavoidable from the published statements and is canonical up to
(S, δ, x); its relation to the charts of a future splice is an open obligation of the parent, not a defect here.
Parent: leaving uniform-right-inverse Open with the two arrows and the M6 sentence is the honest record.
Optional shaping (none blocks): record the representative transfer and the strip-chart relation as their own Open inputs
of uniform-right-inverse (one self-contained obligation each); cite the referee's agreement theorem so that all three
scopes visibly share one node evaluation.

### Findings summary
H: none.
M1 files missing (both). M2 thin-content disclosure missing (both). M3 B needs local-index-gluing--base-stage (or drop the
selection references). M4 B assumptions: "a consumer must work on this chart" → precise limitation + independence of gap
and proof. M5 B statement: "defined as for the ordinary stages" → explicit definitions. M6 parent sentence: add the
strip-chart relation and "for every assignment of nodes". M7 A assumptions: unproved "the centre … is not 0".
L1 feeding the concrete trine operators DIRECTLY to eventually_exists_uniform_rightInverse_of_nodal_splice times out in
isDefEq even at 8·10⁶ heartbeats (at N.nodal.lift_spec: kernel of an operator on slice.ker, re-synthesized instances); the
same for the base bundle compiles; through the published bundle lemma NodalInverseData.feeds_nodal_splice both compile.
A consumer of B must go through the bundle (or reuse its stored instances). Friction, not a defect; worth one sentence in
EVIDENCE B ("at the concrete trine types feed the splice theorem through NodalInverseData.feeds_nodal_splice"). L2 whole-scope theorem and smoothing-index theorem are separate existentials.
L3 εL notation. L4 statement A parenthetical. L5 optional node for the generic node evaluation. L6 layout: two new
positions in panel compactness-nonlinear without relayout. L7 cite baseStage_stationary_index_eq_zero by name; attribute
the selection to local-index-gluing--base-stage. L8 B: name the disc automorphism. L9 AuditPart2 has no statement
examples. L10 cite part1_lower/upper_eq_general.

Files written by me: research/agents/disc_right_inverse/referee2/{Check.lean, TrineFeedProbe.lean, REPORT.txt, run1.log,
run2.log, probe1.log}; nothing else changed; no git command that changes anything; no lake build.

### Corrections applied by the coordinator

- **M1** applied: both actions list their lane modules and
  `JainFirst/Floer/V4/PairExistence/StationaryStripRepresentatives.lean` (the value reader) among their files.
- **M2** applied in both evidences, in the referee's words: the right inverse itself is formal once the published
  regularity is known; what is specific to each action is named; the constant is a finite maximum that depends on
  the assignment of nodes.
- **M3** applied: `local-index-gluing--base-stage` is an input of the trine action too (the published initial
  selection, on which the whole-scope theorem is stated).
- **M4** applied: the assumptions of the trine action say why a stationary chart is chosen here, on what it
  depends, and that a splice on another chart must relate the two.
- **M5** applied: the statement of the trine action spells out the disc evaluation and the node evaluation.
- **M6** applied: the sentence appended to `uniform-right-inverse` is the referee's, including the remaining
  relation of the strip charts.
- **M7** applied: the unproved remark that the centre of a base product chart is not 0 is replaced by "at the
  retained centre Q.center of that chart, a point of its core over the stationary strip".
- **After the report, a change of fact.** Five of the referee's own theorems (points C, D, E of its check) were
  ported by the coordinator into two new tracked modules, built strictly with receipts: `Coherence.lean`
  (`stripValueReader_unique`: the value reader is canonical; `trineStationaryChart_indep`: the chosen stationary
  chart depends only on S, δ and the chord; `TrineFaceChart.exists_reparametrization_fibreRepresentative`: the
  trine chart's representative and the preglue's differ by a disc automorphism;
  `lowerNodeEvaluation_eq_lowerChartNodeEvaluation` and `upperNodeEvaluation_eq_upperChartNodeEvaluation`: the
  proper-stage node evaluation of the first part is the general one) and `AuditCoherence.lean` (5 enforced axiom
  guards). The records cite these tracked theorems, not the referee's check. The referee did not review the port;
  it restates what the referee itself proved. The lane therefore has twelve new modules and 218 guards, where the
  report counts ten and 213.
- **L1**, **L2**, **L3**, **L4**, **L7**, **L8** and **L10** applied (the bundle lemma is the way to feed the trine
  bundle to the splice theorem; the whole-scope theorem and the smoothing-index theorem are separate existentials;
  "local scale 0 < εL < π"; the parenthetical of statement A names the zero and the index law;
  `baseStage_stationary_index_eq_zero` and the selection are attributed to their actions; the disc automorphism is
  named in the trine action; the agreement with the first part is cited from `Coherence.lean`). **L5** (a separate
  node for the general node evaluation) and the optional shaping of point N (separate Open inputs for the
  representative transfer and for the strip-chart relation) are not applied; both obligations are named in the
  evidence of `uniform-right-inverse`. **L6**: the two new nodes join the panel of `uniform-right-inverse`; the
  layout tool re-places the existing nodes of that one panel, and every node of every other panel keeps its
  position. **L9** (no statement examples in `AuditPart2.lean`) is left as it is; the referee's check contains the
  restatements.
