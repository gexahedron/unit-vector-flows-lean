# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: strip-gluing--stage-coherent-corrections

Source: `research/agents/weight_actions/stagecoherent/referee/REPORT.md`

## Referee report: the coherent ordinary-stage correction family

**Action:** `strip-gluing--stage-coherent-corrections`.
**Date:** 6 December 2026. **Referee:** `sccref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. This is the referee's report as it saved it, with the section rules turned into headings by the
> coordinator and nothing else changed. Its notes and its compiled check are in the lane folder
> `research/agents/stage_coherent_corrections/referee/` (not tracked); the check file is copied next to this report
> in the lane's working folder. The corrections it required are applied in the published record; see the list at
> the end.


### Verdict

Formalized is justified after the M changes (record-text corrections only; no Lean change and no H finding).
The whole recorded statement is proved, for every stage with the base stage ∅, for every base neck a ≥ N, under
exactly the hypotheses of the published slice-inverse theorem.

Scope read in full: Interfaces.lean, EquationContinuity.lean, PairNewton.lean, Continuity.lean, Main.lean, Audit.lean
(all under JainFirst/Unconditional/StageCoherentCorrections/), TrineCoherentCorrections/Newton.lean, and for point K
General.lean and GeneralAudit.lean. Published inputs read at the cited lines. Record texts from origin/main (0951022;
it differs from the local HEAD 33d1dd4 only in blueprint/coordination.md). Every transitive local import of the eight
lane modules (3501 modules) is tracked and identical to origin/main; no untracked file is imported.


### A. The family structure versus the recorded statement


Structure: Interfaces.lean:146-154. My compiled flat restatement (Check.lean, referee_closing) writes every clause in
the published objects only (StageCorrectionFamily of Recovery/General.lean:185, C.slice, S.weightedGauge,
literalSourceTwist), not in the author's structure, and is proved from the author's theorem with no extra step.

- κ > 0, M > 0, C₀ ≥ 0, r > 0, N: fields rate/inverseBound/constant/radius/threshold of `family`
  (Recovery/General.lean:185-209); common to the complete carrier AllStageBrokenConfigurations G φ P =
  ProperStageBrokenConfigurations ⊕ BaseBrokenConfigurations (BaseCorrection/InterfacesBase.lean:135), so ∅ included.
- Past the start of every retained framed family: frames_start_le (Recovery/General.lean:198-199) over
  retainedFrames G φ hw b.left.val b.right.val; allStageRetainedFrames is that by definition (Check.lean, rfl).
  Also S.start ≤ N and C.neck ≤ N (Interfaces.lean:148-149).
- Q_{b,R} of uniform-right-inverse--stage-phase-slice: D∘Q = id and ‖Q‖ ≤ M (IsCorrection clauses 2-3,
  Correction/Interfaces.lean:63-74), range EQUAL to C.slice b R (Interfaces.lean:150-151). The derivative is the
  published allStageNativeDerivative (NativeOrdinaryStagePhaseSliceInverseAllStages.lean:49; Check.lean, rfl).
  For ANY A of the published action, past both necks, A's inverse equals the family's inverse (Check.lean,
  sliceInverse_eq_family, proved from A's own InjOn on the slice; the author's inverse_unique, Interfaces.lean:244,
  gives the same).
- x_{b,R}: zero of nativeChart.sectionMap of (retainedFrames …).restored R _ (the restored-offset completed equation;
  IsCorrection is the clause the record designates); ball ⊆ region; x in ball and range; ‖x‖ ≤ C₀e^{−κR}; unique in
  ball ∩ range (IsCorrection clauses 1,4,6,7,8,9).
- Continuity: continuous_carried (Interfaces.lean:152-154): ∀ b, ∀ a : Ici S.start, N ≤ a →
  Continuous on {R ∈ (S.weightedGauge b a).neighborhood // N ≤ R} of (carry S b a R).symm x_{b,R}; carry.symm is
  literally (g♯_{a,R})⁻¹ ∘ Θ_R⁻¹ (Interfaces.lean:92-96, rfl; restated unfolded in Check.lean). The gauge is the
  restriction of the ORIGINAL retainedTwistedSourceGauge (S.weightedGauge = restrictedTwistedSourceGauge,
  NativeOrdinaryTwistedSpliceSourceAssembly.lean:146-149, Check.lean rfl); S stores only a start
  (Assembly.lean:114-116), so twists/gauges are the fixed published constructions. The domain is a genuine
  neighbourhood of every a ≥ N in [N,∞) (Check.lean, continuityDomain_mem_nhdsWithin), and continuity holds on the
  whole of it, not only at a.
- Same selected data: same P, hw, retainedFrames, the same C as the slice inverse A : AllStagePhaseSliceInverse G φ hw S C,
  same S. The zeros used in the continuity proof are literally the family's zeros (Main.lean:104-108, hKeq of
  exists_ofPairs which keeps inverses and zeros literally, Recovery/General.lean:264-334). "Later threshold restricts the
  same family": later (Interfaces.lean:276-289, rfl lemmas). Nothing weakened, nothing re-chosen.


### B. Hypotheses


nonempty_stageCoherentCorrectionFamily (Main.lean:116-123): instances [Fintype V] [DecidableEq V] [Fintype E]
[DecidableEq E]; implicit G φ axes₀ ε F aL P δ hw; {rate cap}; hPacket : OriginalLocalPacket ε P.local_pos
P.local_lt_pi rate δ F aL; hreg : AllStripsRegular G φ P hw; hcap : BaseModelWeightCap G φ ε cap; hcapδ : δ < cap;
S; C. hPacket/hreg/hcap/hcapδ/[DecidableEq V] are exactly the hypotheses of nonempty_allStagePhaseSliceInverse
(NativeOrdinaryStagePhaseSliceInverseAllStages.lean:115-118; its source hash 775c94be… equals the recorded
sourceSha256 of native-ordinary-stage-sliced-inverse.json); hPacket+hreg also give finiteness of the carrier
(finite_allStageBrokenConfigurations, BaseCorrection/Assembly.lean:166-181). The remainder estimate
(retainedFrames_remainderEstimate, Frames/Main.lean:123), the error bounds (correctionRate_spec, Correction/Main.lean:98;
baseCorrectionRate_spec, BaseCorrection/PairCorrection.lean:77), the uniform cylinder ingredients and the value bound
need only hw. No hidden premise. S and C are parameters of the input actions (both exist only as Nonempty:
Assembly.lean:192, PhysicalPhaseSlicesAllStages.lean:166); the theorem holds for every S and C, and
exists_slices_stageCoherentCorrectionFamily (Main.lean:127-134) is the existential packaging (Check.lean,
referee_selected, flat).


### C. The slice inverse


Used literally: memberSliceInverse (Main.lean:66-74) takes Classical.choose of A.inverse b R h; right inverse of the same
derivative, range = C.slice b R (equality), ‖Q‖ ≤ A.bound. Since that inverse is unique (D injective on the slice),
the choice is not a re-choice (Check.lean sliceInverse_eq_family).


### D. Analysis


(1) Newton (PairNewton.lean:146-254): ρ, K from retainedFrames_remainderEstimate (uniform for every R ≥ frames.start,
all stages); κ, Ke from exists_member_error (PairNewton.lean:77-89: correctionRate_spec at inl, baseCorrectionRate_spec
at inr — the error bound of preglue-error--proper-stage for every restored preglue, via Correction/ErrorTransfer.lean:176
and BaseCorrection/ErrorTransfer.lean:131); M = A.bound; r = min(ρ/2, r_U/(2c), 1/(4MK+1)) (:156); N = max(T₁,T₂,A.neck)
(:180) — all before R. Per R: exists_zero_of_remainderEstimateAt (Nonlinear/ConsumerFit.lean:46) with Q the slice
inverse (:205-208). Base stage included through the sum-type split. exists_ofPairs then takes min radius / max bound
over the finite carrier keeping inverses and zeros.
(2) Joint continuity at the zero: NOT from the published exists_uniformC1_pulledRestoredEquation (its radius
ρ = min ρ₀ η, η from a tube around the zero state, NativeOrdinaryTwistedEquationContinuity.lean:127-160, depends on a).
The author re-runs the published ingredients on a cylinder with fibre radius r_U uniform in the base neck:
exists_uniformCylinder (EquationContinuity.lean:91-134) from exists_uniformFrameConstants
(Frames/Sections/Radius.lean:159; U₀ ⊇ frameClass Λ, U₀ ×ˢ ball 0 r_U ⊆ paramDomain, r_U depending only on G, φ,
W.axes, W.frames.bound), the true jet bound W.frames.jet_le, isClosed_frameClass, fixedReferenceBackground_self and
paramAmbient_core/fiberDerivative_paramAmbient_core; the `show` at :127 unfolds fixedReferenceCoefficientDomain
literally. continuousAt_pulledRestoredEquation (:220-254) is the literal pulled equation (pulledRestoredEquation,
NativeOrdinaryTwistedSpliceSourceConsumers.lean:119, offset included), equal near (R₀,x₀) to the jointly smooth Banach
form by ordinaryRestoredEquation_eq_banach (NativeOrdinaryTwistedEquationLiteral.lean:72), with all its hypotheses
discharged (cylinder, region from the uniform ρ, parameter domain from the value bound, open-domain continuity).
Use: base_equation_continuousAt (Continuity.lean:280-308) at the base point a of the gauge at a, for EVERY a with
N_b ≤ a: cylinder Mb.cylinder (ι a) (exists for every neck), hValue (:289-295) from norm_gaugedTwistedValue_base_le
(EquationContinuity.lean:259; the base gauge is the identity) with the uniform value constant c
(SpatialStripUniformValue.lean:31, uniform over all tubes) and c·r_b < r_U; hState (:296-301) from ‖x_a‖ < r_b < ρ.
Valid for every base neck a ≥ N; nothing assumed about the zero beyond its Newton bounds.
(3) continuousAt_symm_sliceZero (TrineCoherentCorrections/Newton.lean:65, an abstract Banach lemma, correct contraction
argument) is applied at base_carried_continuousAt (Continuity.lean:311-327) with every hypothesis discharged: reader =
subtype ∘ gauge (norm_baseG :126, continuous_sourceEquiv_reader), local inverse bound from continuity of
inverseAmbient (:313-320), slice functionals pulled back by the same gauge and twist (baseLambda :200, continuous by
phaseMap_dual_continuous, AllStages.lean:143; surjective at a by phaseMap_surjective :80, C.neck ≤ a), quadratic estimate
conjugated by the isometric target twist (:190-197). Transfer to other points of a gauge neighbourhood: the zeros read in
the fixed raw-jet space (ambientZero :334) are continuous within [N,∞) at every R₀ (each R₀ as its own base,
:362-378); then (carry a R)⁻¹x_R = inverseAmbient_a(R)(ambientZero R) (:382-396). No continuity of slices, inverses,
derivatives or literal coordinates is used.


### E. Manuscript


paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex gives no explicit preglue/right-inverse/Newton/collar text; gluing
is used as a standard step: :785-791 (boundary of one-dimensional strip moduli; ends are broken strips; "gluing
multiplies their weights"), :1237-1260 (cross-block D² = 0: the compactified one-dimensional space has only broken-strip
boundary points, counted with weights), :1375-1377 (breaking and gluing give chain maps). The boundary count needs, at
each broken configuration, a collar R ↦ [glued strip at R] continuous and injective onto a neighbourhood of the end;
the family supplies the glued zeros x_{b,R} for all R ≥ N with continuity in R in the fixed twisted source, which is the
continuity the collar argument uses (native compact-open continuity, injectivity and fullness are the separate consumer
actions of consult 024). The slices are the manuscript's physical phase construction (:2826-2845: compact covector β,
ℓ₀(∂_s u) = 1, phase Φ through tubular coordinates), translated to the two components. The family is the object the
proof needs.


### F. Consumers


strip-gluing--stage-coherent-physical-equation quantifies over the same C, its exact zeros, R ≥ N: given by
General.physicalEquationAt K.family (Recovery/General.lean:479), compiled in Check.lean (physicalEquation_of_family).
gluing-uniqueness: same C, threshold N_b past the threshold of C (restriction: later, or R ≥ N_b), exact zeros, the same
phase slices (correction_mem_slice, Interfaces.lean:213; inverse_range equality). The family is an instance of
StageCorrectionFamily (its field), so every theorem of StageGluing/Recovery/General.lean proved for a general family
applies (smoothRecoveryAt, physicalEquationAt, finiteEnergyAt, physicalJetsAt, and those of GeneralInvariants.lean).


### G. Compiled check


research/agents/stage_coherent_corrections/referee/Check.lean (imports General.lean, hence Main.lean): definitional checks
(frames, gauges = restriction of the original retained gauge, carry.symm unfolded, derivative of the slice inverse);
referee_closing (explicit binders, flat conclusion, every clause); referee_selected (∃ S C, flat); sliceInverse_eq_family;
continuityDomain_mem_nhdsWithin; physicalEquation_of_family (recovery theorem applied); two adapter examples
(toGeneral = family, rfl; continuity through the original retained gauge); 8 enforced #guard_msgs axiom checks
(the five theorems above, nonempty_stageCoherentCorrectionFamily, exists_slices_stageCoherentCorrectionFamily,
continuous_pairSourceCoordinates): all [propext, Classical.choice, Quot.sound].
Receipt: 2026-12-06T23:00:17+0100, mode check, exit 0, 52.1 s, strict (-DwarningAsError=true), agent sccref,
source_sha256 5601290b0ed60cdd22e37af28787e89374f4a885a74714aabf25d7ecddade3a1. (A first attempt at 22:59:09 exited 1
on notation errors in my own file only.)


### H. Record texts (PROPOSED_RECORD.txt)


E1, E2, E3, E4, E6, E8, E9, E11, A1, A2, the reference note, the `files` list and the source checks for
StageCoherentCorrectionFamily, nonempty_…, exists_slices_…, exists_uniformCylinder, continuousAt_symm_sliceZero:
accurate against the Lean. Findings:


[M1] Source check "PairNewton.lean, nonempty_coherentMember" claims "… and continuity of the carried zeros". False:
CoherentMember (PairNewton.lean:116-142) contains no continuity; it is proved in Continuity.lean:382
(CoherentMember.continuous_carried). Replace by:
  - PairNewton.lean, nonempty_coherentMember — "One member b with the slice inverses of
    uniform-right-inverse--stage-phase-slice read at b (common bound, neck past the slices, right inverse with range
    equal to the slice): a pair correction family of the retained frames of b whose inverses are those slice inverses,
    with the Newton constants (quadratic estimate, 4MKr ≤ 1, strict size bound) and the uniform radii (region radius,
    cylinder radius, value bound) used by the continuity argument." (role: proof)
  and add:
  - Continuity.lean, CoherentMember.continuous_carried — "One coherent member; at every base neck the zeros carried
    to the fixed twisted source are continuous on the gauge neighbourhood intersected with the member's ray (base point by
    continuousAt_symm_sliceZero with the joint continuity at the carried zero; other points through the fixed raw-jet
    reading)." (role: proof)


[M2] Source check "EquationContinuity.lean, continuousAt_pulledRestoredEquation" omits a material hypothesis (hBg,
EquationContinuity.lean:226). Replace by: "Neck-continuous retained frames, a cylinder U ×ˢ ball 0 r in the
fixed-reference coefficient domain at the base neck, a region radius valid at every neck, a point R₀ of the gauge
neighbourhood whose fixed-reference background lies in the composition domain of U, and a state whose bounded value has
sup norm below r and whose literal state has norm below the region radius." (role: proof)


[M3] (E10) with the addendum (see K): "(E10) Eight new additive modules (the six of the family and the adapter
General.lean with GeneralAudit.lean), strict local builds with receipts, 80 enforced three-axiom guards (64 in
Audit.lean, 16 in GeneralAudit.lean, covering every theorem of the seven other modules; six further guards inside
EquationContinuity.lean, PairNewton.lean, Continuity.lean and Main.lean); independent statement referee with its own
compiled check (evidence/stage-coherent-corrections-referee.md)."


[L1] (E7) last sentence: "so every zero of the family is such a state" — precise form: "so every zero x_{b,a}, carried
to the fixed source at its own base neck a (where the gauge is the identity), is such a state; continuity at the other
points of a gauge neighbourhood is obtained through the fixed raw-jet reading (E6)."

[L2] (E5) attribution: correctionRate_spec / baseCorrectionRate_spec are the error bound of preglue-error--proper-stage
for every restored preglue, published with strip-gluing--stage-pair-correction / strip-gluing--base-pair-correction
(Correction/ErrorTransfer.lean:176, BaseCorrection/ErrorTransfer.lean:131), ancestors through
strip-gluing--stage-completed-correction; optionally say so.

[L3] Direct arrows (question of §1): not required. gluing-uniqueness--stage-phase-slices,
gluing-smoothness--proper-stage-spliced-source-identifications and strip-gluing--stage-uniform-frames are ancestors;
consult 024 fixed the four arrows. TrineCoherentCorrections/Newton.lean (pure Banach lemmas) is reused from a
non-ancestor Formalized action; listing it in `files` (as proposed) is enough.

[L4] Optional: `files` could also list Frames/Sections/Radius.lean (exists_uniformFrameConstants, cited in E7; it is on
main but in no action's file list). EquationContinuity.lean uses `import all` of two published modules
(MixedStageCompatibleCoreSpatialCoefficientDomain, Lipschitz/ParamCoefficients); harmless.

[L5] Optional design: a named selection (def stageCoherentCorrectionFamily … := Classical.choice …) would make "made
once" explicit for consumers that do not quantify over every K; with consumers stated ∀ K it is not needed.


### I. Hygiene


No sorry/axiom/native_decide/unsafe/admit/extern in the eight lane files (grep). git status: only untracked files; no
tracked file modified; all tracked dependencies identical to origin/main. Audit.lean: 64 #guard_msgs axiom checks, every
theorem of Interfaces, EquationContinuity, PairNewton, Continuity, Main guarded (script comparison), plus 13 clause
examples; GeneralAudit.lean: 16 guards = every theorem of General.lean, plus 6 examples. check_receipts.py
JainFirst/Unconditional/StageCoherentCorrections: "8 modules, all match", 0 stale; receipts are strict builds
(-DwarningAsError=true) with the current source hashes (six earlier modules unchanged since their builds:
Interfaces a1ded919…, EquationContinuity d8e04628…, PairNewton 4ae4e494…, Continuity e9e8a281…, Main b32522fe…,
Audit 166c352a…). TrineCoherentCorrections: 9 modules, all match.


### J. Status


Formalized is justified: all four inputs (and every ancestor) are Formalized on origin/main; the closing theorem has
only the published input hypotheses; every clause of the statement is literally proved for every member (∅ included),
every R ≥ N and every base neck a ≥ N, about the same P, weight, retainedFrames, slices C, twists and gauges. Apply M1-M3
to the record texts before publication.


### K. Addendum: General.lean / GeneralAudit.lean


(1) toGeneral (General.lean:68) is `K.family`; toGeneral_eq/threshold/inverse/correction/toPair_threshold/toPair_inverse/
toPair_correction/sourceThreshold_eq/phaseSlices_eq (:76-96) are rfl; sourceThreshold/phaseSlices (:71,:74) are abbrevs
returning the parameters S and C; start_le/slice_neck_le/range_inverse_toGeneral/range_inverse_le_slice/
correction_mem_slice_toGeneral (:101-119) are field reads. No Classical.choose/choice in General.lean or
GeneralAudit.lean: no new inverses, zeros, frames, slices or gauges.
(2) continuous_correction_originalGauge (:127-151): for every b, every original-ray base neck a : NeckRay with N ≤ a,
the same zeros K.family.correction read through the ORIGINAL retainedTwistedSourceGauge … a followed by Θ_R⁻¹; proof =
continuous_carried at a' = ⟨a, _⟩ composed with an explicit continuous inclusion and closed by rfl, valid because
S.weightedGauge b a' is restrictGaugeAlong of that gauge, whose gauge at r is literally A.gauge ⟨ι r, _⟩
(NativeOrdinaryTwistedSpliceSourcePlanes.lean:198-209). continuous_pairSourceCoordinates (:157-197): the same in the
later-ray form readCorrection W (i a) (A a) (K.toGeneral.toPair b) ⟨i r, _⟩ (readCorrection = (intoLiteral …).symm of
C.correction, published at NativeOrdinaryTwistedSpliceSourceConsumers.lean:244), for every N ≥ the threshold and every
a : Ici N; it is term for term `Continuous (pairSourceCoordinates φ W hW (K.toGeneral.toPair b) hN a)` of the d525 branch
(NativeOrdinaryCoherentContinuityFamily.lean:76-80, read from origin/codex/stage-coherent-continuity-index-20261206-d525,
not compiled against). Hypotheses: only b, a, N ≤ a (resp. hN); no hidden hypothesis.
(3) No application action is claimed or proved: General.lean only re-reads fields and the continuity clause; the
compact-open continuity, index two, injectivity etc. remain the consumers' work.
(4) Hygiene: no sorry etc.; GeneralAudit.lean has 16 enforced guards = all 16 theorems of General.lean; strict build
receipts current (General f61c5ff5…, GeneralAudit 130fa82e…). Check.lean contains two adapter examples and the axiom
guard of continuous_pairSourceCoordinates (compiled, see G).
(5) Proposed additions: `files` += General.lean, GeneralAudit.lean — accept (L). The evidence sentence ("For the
coherent application lanes, toGeneral (General.lean) names the literal general-family projection, with the threshold past
the source start, the containment of the inverse ranges in the slices and the continuity of the same zeros read through
the original retained twisted source gauge; this is an adapter with no new choice and proves none of the applications.")
— accurate, accept (L). (E10) — counts n₁ = 64, n₂ = 16, N = 80 (six further in-module guards), text in M3. Source check
"General.lean, toGeneral — The family; the literal projection, no new choice. (role: adapter for the coherent application
lanes; proves no application action)" — accurate, accept (L).

### Corrections applied by the coordinator

- **M1** applied: the source check of `nonempty_coherentMember` has the referee's text, and a source check of
  `CoherentMember.continuous_carried` (`Continuity.lean`) is added with the referee's text.
- **M2** applied: the source check of `continuousAt_pulledRestoredEquation` has the referee's text (with the
  background hypothesis).
- **M3** applied: the evidence gives eight modules and 80 enforced guards (64 + 16), and names the six further guards
  inside the module files.
- **L1** applied (the sentence on the zero at its own base neck). **L2** applied (the error bounds are attributed to
  the two pair-correction actions that publish them). **L4** applied (`Frames/Sections/Radius.lean` is listed).
- **L3**: no arrow is added. **L5** (a named selection) is not applied: the published inputs give the source threshold
  and the slices only as `Nonempty`, so the family stays a theorem over those parameters, as in the local-S twin.
- **K (5)**: the adapter files, the evidence sentence and the source check of `toGeneral` are in the record.
