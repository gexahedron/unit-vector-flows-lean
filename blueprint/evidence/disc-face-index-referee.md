# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: local-index-gluing--disc-face-index

Source: `research/agents/weight_actions/discfaceindex/referee/REPORT.md`

## Referee report: the minimal-disc smoothing index

**Action:** `local-index-gluing--disc-face-index`.
**Date:** 7 December 2026. **Referee:** `dfiref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it, with the section rules turned into headings by the
> coordinator and nothing else changed. Its notes and its compiled check are in the lane folder
> `research/agents/disc_face_index/smoothing/referee/` (not tracked); the check file is copied next to this report in
> the lane's working folder. The corrections it required are applied in the published record; see the list at the end.

VERDICT: justified after the M changes. Formalized ("proved", no conditionalOn) is honest for the recorded statement over its
whole recorded scope (Q = S and every P(s), the empty stage included), once the three new arrows are added and the
assumptions name the S weight condition, the preglue adapter and the per-node constants exactly (M1-M6 below). No H finding.
No split is needed.

Base of the review: origin/main 315bca00 (records), working tree HEAD da3d7415 (sources). I read every new module in full
(DiscClassSurgery/{Controls,General,Ordinary,Trine,Uniform,Audit}.lean; DiscFaceIndex/{SmoothingTrineIndex,SmoothingBaseIndex,
SmoothingSelectedIndex,SmoothingOrdinary,SmoothingTrine,Smoothing,SmoothingAudit}.lean), the published theorems they apply and
their records, and compiled my own check (H).

### A. The notion
Definition (SmoothingOrdinary.lean:73-76, SmoothingTrine.lean:54-57): g : Strip (Q-datum) z z (a genuine Floer solution with
finite energy, StripCore.lean:64-88, both full ends the chord of the face) with dist (g.map p) (preglue p) < r at every point
p of the compact square, where the preglue is ordinaryPreglue a node hε / trineFibrePreglue b node hε. My pins
(Check.lean, dfiref_ordinary_smoothing_def, dfiref_trine_smoothing_def, Iff.rfl) show this is literally sup-distance to
compactifiedMap hω (fibreDisc a) node hε, the published compactified insertion of the ONE fixed representative
fibreRepresentative a = Quotient.out (NativeDiscFacePreglueFibre.lean:57,82,112). Existence is not asserted anywhere.
- Honest and not too narrow: the theorem is universal, and the class it needs is topological, so proving it for every native
  strip C⁰-close to the preglue is stronger than proving it for the correction family. Any correction of the SAME fibre
  preglue by a section small in the chart norm falls under it: on the fixed flat strip W^{1,4} (p = 4 > 2) controls C⁰ with a
  constant independent of ε (the domain does not depend on ε, only the preglue does). What face-pregluing--disc-corrections must
  prove to use the theorem: (i) its strips are Strip (Q-datum) z z with both full ends the chord (not only the endpoints);
  (ii) they correct the fibre preglue at the same node, scale parametrization and representative; (iii) sup-distance on the
  compact square < r at scales < ε₁ (C⁰-smallness, including uniformly up to the compactified ends). Compiled in
  dfiref_proper_correction_family: a scale-indexed family with C⁰-distance → 0 has index two at all small scales.
- Not vacuous: dfiref_proper_stationary_excluded, dfiref_base_stationary_excluded, dfiref_trine_stationary_excluded prove that
  the stationary main itself is NOT a smoothing of size < r at any scale < ε₁ in all three scopes, so the neighbourhood is not
  the trivial one; nothing makes it empty by construction (the preglue has the right ends, branes and class).
- Node: the index theorems are per fixed node with constants depending on face and node (∀ node, ∃ ε₁ r). Uniform.lean:111-239
  proves node-independent constants for the CLASS identity only (translation covariance compactifiedMap_lengthShift,
  Uniform.lean:51, and Strip.polygonClass_eq_of_translation); no node-uniform index theorem is stated (follows by composing
  with the class→index theorems; Uniform.lean is not in the import cone of the closing theorems). Hence M2.
- Adapter: face-pregluing also publishes trinePreglue C (critical configurations, NativeDiscFacePreglueTrine.lean:105) and
  stationaryBubblePreglue (NativeDiscFacePreglueFaces.lean:172) with already selected discs; the closing theorems cover only the
  fibre adapters. A correction lane built on another adapter would have to go through the general class theorems
  (General.lean:93,143, any attached holomorphic disc) and the class→index theorems. Hence the explicit naming in M2.

### B. The class
The four controls are PROVED, with centre node and scale ε n, from the explicit preglue formulas and the closeness hypothesis
only (Controls.lean): hConv tendstoLocallyUniformlyOn_rescaled :241 (compactifiedMap_stripMap + discCoordinate_rescaled_core +
uniform smallness of the side-anchored flow, exists_chordFlow_side_close :217); hNode chordStationaryStrip_node :304;
hAway eventually_dist_chord_lt_of_away :312 (physicalMap_tendstoUniformlyOn); hNeck exists_neck_control :439
(discCoordinate_norm_sub_one_le ‖w−1‖ ≤ 2ε/(εR₀), uniform continuity of the disc, short flow), on sideExterior :379 which
contains both published exteriors when ε R₀ ≤ 1 (:383, :400), eventually true. General.lean:107-135 / :157-185 feed exactly
these terms to the published eventually_actualStrip_lowerDisc_class_eq_main_add_disc (NativeStripBoundaryDiscMainComponent.lean:119)
and ..._upperDisc_... (NativeStripUpperDiscMainComponent.lean:115) with s n = node constant, v = chordStationaryStrip A x (the
actual stationary strip of the same chord), and their hypothesis types are matched by Lean (no assumption). The disc is
rotatedDisc d = d.disc.reparametrize (unitRotation d.mark) (Controls.lean:174,186, rfl), same relClass by the published
Disc.relClass_reparametrize (Floer/Cards/MinimalDiscCompactnessClass.lean:149, a boundary-preserving homotopy argument),
holomorphic for the same frozen structure (:200), value 1 ↦ chord endpoint (:208). Labels/orientation: lower side uses L₀ and
the Lagrangian embedding of L₀, upper side L₁; the conclusion classes lower/upperNativeDiscLabelClass are literally
PolygonClass.disc (stripLabels …) false/true (my pin dfiref_label_classes, rfl), i.e. exactly the class hypothesis of
lower/upperDiscFaceClassIndexTwo (5 Dec, refereed). Every stage including ∅, both sides (Ordinary.lean:63,99,137,155;
structural inputs from capStageBrane_geometry and exists_stageSquareNeighborhoodRetracts, holomorphy from
ordinaryFibreDisc_physicalHolomorphic) and S, both sides (Trine.lean:62,111; no hypothesis at all, not even 0 < εL < π).
My dfiref_class_every_stage restates both sides at an arbitrary stage with the preglue unfolded.

### C. The index, by scope
(1) s ≠ ∅: ordinaryDiscFaceSmoothingIndexTwo (SmoothingOrdinary.lean:108); index literally
(fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index (def :81-86; my dfiref_proper). Hypotheses: any member P,
any δ with hw : StageWeight G φ P δ (mixed-regularity--selected-weight supplies it at the retained δ for every member), s, hs,
z, side, a, node. Nothing else. Class→index: lower/upperDiscFaceClassIndexTwo (relative formula of
local-index-gluing--proper-stage; stationaryRetainedIndex_eq_zero of mixed-regularity--stationary-index-zero).
(2) ∅: baseDiscFaceSmoothingIndexTwo (SmoothingOrdinary.lean:213); index (fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index
for Q with hQ : RetainedBaseRelativeEvidence (NativeBaseStageRelativeRetainedRegistration.lean:43). This is the object of the
Formalized local-index-gluing--base-stage (its Lean is selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices,
NativeBaseStageRelativeInitialOrdinarySelection.lean:52, Q = retainedBaseProductChoice … hAcc hOff, the realized base product
chart with centre u.map). Stationary index zero is PROVED from the same Q (baseStage_stationary_index_eq_zero,
SmoothingBaseIndex.lean:70, via base_index_add_of_polygonClass_add, NativeOrdinaryCoherentIndexClass.lean:94, itself a
2-component instance of hQ.relative); relative law against the one-component chain [c₀] (:85, hQ.relative with N = 0);
Maslov 2 from the fibre (:111,:126). Hypotheses Q, hQ: supplied for every member at the selected δ by the base-stage selection.
(3) S: trineDiscFaceSmoothingIndexTwo (SmoothingTrine.lean:85); index TrineNativeIndexTwo g δ (SmoothingTrineIndex.lean:73,
pinned in dfiref_trine_index_def): a certified product transport with TrineSpatialSectionHasIndex g T δ 2 exists AND every
certified realization at δ has index 2. TrineSpatialSectionHasIndex is the retained native object of the S lanes
(height-orientation-grading--fredholm assumptions; LocalRelativeChainEnergyIndexAt; the Open
local-index-gluing--trine-coherent-recovered-index-two asks for exactly "a full native section realization of index two").
Hypotheses: 0 < εL < π; hAcc : PairRegularityAcceptance (F.data aL) … 4 δ … gap (a field of OriginalLocalPacket,
originalLocalPacket_nativeFields); hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ — NOT a field of the original local
packet and supplied by no action for an arbitrary selection; it is supplied (i) at the data of the base-stage selection
(local-index-gluing--base-stage), (ii) for EVERY original local packet at every δ < κ(εL), κ chosen before the datum, by
exists_trineHeight_family_uniform_relativeChain_energy_index (TrineHeightRelativeChainIndex.lean:34; in the base-stage evidence
chain, blueprint/evidence/base-relative-energy-maslov.json) — compiled as dfiref_trine_below_relativeCap. Route: [g,g] gives
E(g) = πn (:87), class area = energy for the constant first-height chords (:104), area of stationary + Maslov-two class = 2π (:114),
so n = 2 (:132); existence from trineHeight_actualIndex_of_pairAcceptance (NativeBaseStagePacketLocalFredholm.lean:168). This is
the manuscript's fixed-index energy law, not a new operator.
Translation: all three indices are full indices; the stationary index zero is proved and used for s ≠ ∅ and ∅; for S the route
does not pass through the stationary strip (its index zero is LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero,
used in my dfiref_trine_stationary_excluded). No hypothesis is assumed that no Formalized action supplies at the selected data;
the only scope-restricting hypothesis is hRel for S (see D).

### D. Scope against the record
Union: S (every chord x, side, b ∈ TrineFaceFibre, node — the complete frozen fibres of the same datum, trineFaceFibre_eq_frozen),
every member P, every StageWeight δ, every s ≠ ∅ (unconditional), ∅ (every Q with evidence), both sides, every chord, every fibre
element, every node. Covered at the one selection by selectedWeightOrder_discFaceSmoothing_indexTwo (Smoothing.lean:59), and
independently re-derived in dfiref_whole_scope with each index in its literal form (no retainedIndex readout).
Decision on S: stating S on the data of the published initial ordinary selection IS compatible with Formalized. Reasons:
(a) the record's own scope is "the same Q = S … admissible positive weight", and the project fixes that weight by one invocation
of the local selector under caps chosen before the datum; the relative-chain cap κ(εL) is such a cap (dfiref_trine_below_relativeCap)
and is already part of the one selection of the Formalized local-index-gluing--base-stage (and of
selectedWeightOrder_with_originalCoherentTrineCollars, NativeCoherentBrokenCollarInitialSelection.lean:91, which retains δ < relativeCap
and LocalRelativeChainEnergyIndexAt for the coherent S lanes); (b) the per-face theorems are generic in hAcc, hRel, Q, hQ, so any later
selection carrying them reuses them without reselection; (c) the base part has exactly the precedent of local-index-gluing--base-stage.
Condition: the record must state that for Q = S the weight is one with the original pair acceptance and the local relative-chain law,
the latter holding below the before-datum cap κ(εL) (M3). Without that text the assumptions would hide a hypothesis (blueprint rule
"including any explicitly stated generic hypotheses"). No split into a separate Open action is needed.

### E. Quantifiers
∃ ε₁ > 0, ∃ r > 0, ∀ ε (hε : 0 < ε), ε < ε₁ → ∀ g, smoothing of size r → index two (SmoothingOrdinary.lean:81-86,132-150;
SmoothingTrine.lean:62-65): ε₁ and r are chosen before the scale and the strip, per face and node, independent of δ/hw (they come
from the class neighbourhood, General.lean:49-78 by contradiction from the sequence form). Sequence form (:91,:155,:193;
SmoothingTrine.lean:69): ∀ η > 0, eventually the strip is a smoothing of size η at scale ε n, ε n → 0⁺. Both say what (E2), (E5)
say, except the node-uniformity of (A1) (M2).

### F. Arrows
All three recorded inputs are still used: round-minimal-disc-charts (the face fibres and their Maslov-two condition; also an
ancestor through face-pregluing), mixed-regularity--stationary-index-zero (stationaryRetainedIndex_eq_zero), local-index-gluing--proper-stage
(nativeSelectedStage_chart_index_sub_eq_maslov). Directly applied Formalized actions that are not ancestors (checked on origin/main;
none is a descendant of this action, so no cycle):
- face-pregluing — M (the notion itself: ordinaryPreglue, trineFibrePreglue, compactifiedMap, fibreDisc, the holomorphy adapters,
  the core/neck/away formulas).
- capped-weights--proper-stage-controls — M (the lower/upper excision theorems; exists_stageSquareNeighborhoodRetracts and the cap
  branes of its file chain).
- local-index-gluing--base-stage — M (RetainedBaseRelativeEvidence, retainedBaseProductChoice, the selection theorem,
  trineHeight_actualIndex_of_pairAcceptance, LocalRelativeChainEnergyIndexAt and its producer).
- local-index-gluing--stage-coherent-recovered-index-two — L (retainedIndex, retainedIndex_base/_proper and
  base_index_add_of_polygonClass_add live in its file NativeOrdinaryCoherentIndexClass.lean; mathematically a 2-component corollary
  of the base-stage relative law; either add the arrow or say so in the evidence).
- class-stabilization--selected-class-sum — L (exists_trineSquareNeighborhoodRetracts, TrineHeightSelectedConservation.lean:45, a
  3-line instance of exists_squareNeighborhoodRetracts_of_smoothEmbedding).
- mixed-regularity--actual-shift-lift — L, only for Uniform.lean (Strip.longitudinalShift), which the closing theorems do not import.
Legacy core files (StripCore, HamiltonianStationary*Core, MinimalDiscCompactnessClass, TrineNativeClassArea, SphereStripCertifiedTransport,
TrineHeightCriticalDiscIndex) belong to no active record; no arrow needed.

### G. Manuscript
paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:730-735 (eq:relative-index-area, ind D_u − ind D_v = μ([u]−[v]), RS95 §7)
applied with v the stationary strip (index 0) and [u]−[v] the Maslov-two disc class gives "0 + 2" — the paper's relative index
formula (and its compactness form "A nonconstant disc contributes at least two to the total index", :2870). The pair-square identity
(:787-792, eq:pair-square; "its ends are broken strips and Maslov-two discs on either boundary; gluing multiplies their weights";
:829-830 "The index-two compactifications … their full boundaries give eq:pair-square") needs exactly that the glued strips at a
disc face lie in the index-two moduli space: this action is that step. The S route is eq:fixed-index-energy (:816-821).

### H. Compiled check
research/agents/disc_face_index/smoothing/referee/Check.lean (log check.log there): pins dfiref_ordinary_smoothing_def,
dfiref_trine_smoothing_def, dfiref_trine_index_def (Iff.rfl), dfiref_label_classes (rfl); explicit-binder restatements dfiref_proper,
dfiref_base, dfiref_trine, dfiref_class_every_stage; teeth dfiref_proper/base/trine_stationary_excluded; correction-lane use
dfiref_proper_correction_family; S cap dfiref_trine_below_relativeCap; whole scope dfiref_whole_scope (own derivation from the published
selection). Enforced #guard_msgs/#print axioms for all 14 own theorems and 15 of the authors' closing/class theorems: only propext,
Classical.choice, Quot.sound.

### I. PROPOSED_RECORD.txt, sentence by sentence
§0 status/claim: Open→proved, no conditionalOn: agree after M1-M6.
§1 arrows: the three proposed arrows are required (M1); add the L ones or name them in the evidence.
§2 files: fine; L: add JainFirst/Pairwise/NativeBaseStageRelativeInitialOrdinarySelection.lean and
NativeBaseStageRelativeEnergyMaslov.lean (S law).
(E1) correct; L: say "at a node and a scale ε" and "fibre preglue".
(E2) correct (the theorem re-invokes the published selector and retains the listed fields); L: add that the per-face theorems of (E4)
are generic and apply to any selection carrying their hypotheses.
(E3) correct (retainedIndex reads .linearization.index at s ≠ ∅, equal to the fderiv index; "every certified realization" = every
certified transport and every n).
(E4) correct.
(E5) correct in substance; L: the applied theorems are discCoordinate_rescaled_core (not physicalMap_rescaled_core) and
discCoordinate_norm_sub_one_le (not cutoffCayley_norm_sub_one_le); "Uniform.lean makes ε₁ and r independent of the node" is true for
the class forms only (see M2).
(E6) correct; L: add the holomorphy adapters ordinaryFibreDisc_physicalHolomorphic / trineFibreDisc_physicalHolomorphic and the trine
structural inputs.
(E7) correct except the last sentence (M4); L: note base_index_add_of_polygonClass_add is a corollary of the base relative law.
(E8) correct; L: add requirements (i)-(ii) of A.
(E9) correct (6 + 7 = 13 modules; 48 + 33 guards cover every public declaration).
(A1) M2. (A2) M3. §5 unchanged: fine. §6 source checks: correct except the placeholder (M5).

### J. Hygiene
No sorry/axiom/native_decide/unsafe/admit/implemented_by in the 13 modules (grep). git status: no tracked file modified (JainFirst/,
blueprint/); the 13 modules are untracked additions. Audits: DiscClassSurgery/Audit.lean 48 guards = 48 public declarations of the five
modules; SmoothingAudit.lean 33 = 33; every #print axioms is under #guard_msgs with the three-axiom message (script check).
check_receipts.py: DiscClassSurgery 6 modules all match; DiscFaceIndex 12 modules all match (strict builds, -DwarningAsError=true,
exit 0, current source_sha256).

### K. Status
Formalized is justified after M1-M6. Proved: every native strip of Q with both ends the chord of a face, within sup-distance r of the
fibre preglue of that face at a node and a scale ε < ε₁ (ε₁, r per face and node, chosen first), has retained full index two —
unconditionally (beyond StageWeight) for s ≠ ∅; for ∅ on every retained base choice with registered relative evidence; for S at every
weight with the original pair acceptance and the local relative-chain law (all δ below the before-datum cap κ(εL)); all hypotheses met
at once by the published initial ordinary selection.

### FINDINGS
H: none.
M1 (arrows) needs += face-pregluing, capped-weights--proper-stage-controls, local-index-gluing--base-stage.
M2 (A1) replace by: "(A1) In the Lean a genuine smoothing of a face (a chord z of Q, a side, an element a of the Maslov-two evaluation
fibre) at a node and a scale ε > 0 is a native strip of the same Q with both full ends the chord z whose map on the compactified square
is within sup-distance r of the published fibre preglue of that face at that node and scale (ordinaryPreglue a node hε,
trineFibrePreglue b node hε of face-pregluing: the compactified insertion of the one fixed representative fibreDisc of the fibre
element). ε₁ > 0 and r > 0 are chosen per face and node, before the scale and the strip; for the class identity Uniform.lean shows that
they can be taken independent of the node, while the index theorems are stated per node. A correction family built on another adapter
of face-pregluing reaches the same conclusion only through the general class theorems of DiscClassSurgery/General.lean."
M3 (A2) replace by: "(A2) At the base stage the index is that of the retained base product chart of a choice Q with
RetainedBaseRelativeEvidence (local-index-gluing--base-stage). For Q = S the weight δ carries the original pair regularity acceptance of S
(a field of its original local packet) and the local relative-chain law LocalRelativeChainEnergyIndexAt (F.data aL) δ; the latter holds at
every δ below the cap κ(εL) of exists_trineHeight_family_uniform_relativeChain_energy_index, chosen before the datum, which the published
initial ordinary weight selection of local-index-gluing--base-stage includes. A lane whose selection of S does not include that cap must
prove δ < κ(εL) before using the S part."
M4 (E7, last sentence) replace by: "For P(s), s ≠ ∅, and for ∅ the full index of the stationary strip is proved to be zero
(mixed-regularity--stationary-index-zero; baseStage_stationary_index_eq_zero from the base relative law) and used, not assumed; for S
the route does not pass through the stationary strip (the same relative law gives its index zero,
LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero). No translation is subtracted: all indices are full indices."
M5 (§6, exists_trineSmoothing_class_nhd) replace the placeholder by: "Any trine Klein–Hilbert height family F and parameter a (no bound
on εL), a chord of F.data a, a side, a fibre element, a node. No hypothesis; the structural inputs are exists_trineSquareNeighborhoodRetracts,
trineArcBrane_lagrangian, trineArcBrane_support, isSymplectic_trineProductForm and trineFibreDisc_physicalHolomorphic."
M6 (E9) replace "(evidence/disc-face-index-referee.md)" by the actual referee evidence path once written, and record this check
(research/agents/disc_face_index/smoothing/referee/Check.lean, receipt below).
L: the L items listed under F and I.

### Receipt of the referee's own check

leanq.py check research/agents/disc_face_index/smoothing/referee/Check.lean --agent dfiref --memory-mb 8192;
time 2026-12-07T10:45:20+0100, exit_code 0, 33.7 s, lean -DwarningAsError=true, toolchain leanprover/lean4:v4.36.0,
source_sha256 b2dbe9cf2deef98c13b75d1cd0bfd893744c2777e9c4cc5cb073dffb8bb09c9f.

### Corrections applied by the coordinator

- **M1** applied: three arrows are added to the action, from `face-pregluing`,
  `capped-weights--proper-stage-controls` and `local-index-gluing--base-stage`. No node, title, group or other
  arrow changes, and no node position changes.
- **M2** and **M3** applied: the two added assumption sentences are the referee's texts.
- **M4** applied: the evidence has the referee's sentence on the stationary index in the three scopes.
- **M5** applied: the source check of `exists_trineSmoothing_class_nhd` has the referee's text.
- **M6** applied: the evidence cites this file, `evidence/disc-face-index-referee.md`, and the receipt of the
  referee's check is recorded in the audit receipt.
- **L** wording notes of point I applied (the applied theorems `discCoordinate_rescaled_core` and
  `discCoordinate_norm_sub_one_le`; "fibre preglue" and "at a node"; the holomorphy adapters and the trine
  structural inputs; `base_index_add_of_polygonClass_add` as a corollary of the base relative law; what a
  correction lane must prove). The optional arrows of point F are not added: arrows are kept to the required ones.
