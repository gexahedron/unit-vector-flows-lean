module

public import JainFirst.Unconditional.StageCoherentCorrections.Continuity
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseAllStages

/-!
# The coherent ordinary-stage correction family exists

Action `strip-gluing--stage-coherent-corrections`.

* `memberSliceInverse A b`: the slice inverses of `uniform-right-inverse--stage-phase-slice`
  (`AllStagePhaseSliceInverse`, `NativeOrdinaryStagePhaseSliceInverseAllStages.lean`) read at the member `b`, one
  inverse chosen for every neck (the inverse with range the slice is unique: `StageCoherentCorrectionFamily.inverse_unique`).
* `nonempty_stageCoherentCorrectionFamily_of_inverse`: from finiteness of the carrier and `A`, a coherent member for
  every `b` (`nonempty_coherentMember`), assembled by `StageCorrectionFamily.exists_ofPairs` (which keeps the inverses
  and zeros of the pair families literally) and restricted to a threshold past the slices; the continuity clause is
  `CoherentMember.continuous_carried`.
* `nonempty_stageCoherentCorrectionFamily`: with only the hypotheses of the published input theorems (`hPacket`, `hreg`,
  `hcap`, `hcapδ`), for every `S` and `C`.
* `exists_slices_stageCoherentCorrectionFamily`: the same with `S` and `C` produced by their published existence
  theorems.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
  JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Recovery (StageCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations finite_allStageBrokenConfigurations)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

local notation "B" => AllStageBrokenConfigurations G φ P

section Family

variable {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}

/-- The slice inverses of `A` at one member: for every neck past `A.neck`, the right inverse of the actual centre
derivative with range the two-phase slice and norm at most `A.bound` given by `A.inverse`. -/
def memberSliceInverse (A : AllStagePhaseSliceInverse G φ hw S C) (b : B) : MemberSliceInverse S C b where
  bound := A.bound
  bound_pos := A.bound_pos
  neck := A.neck
  phase_neck := A.phase_neck
  inverse := fun R h ↦ Classical.choose (A.inverse b R h)
  right_inverse := fun R h ↦ (Classical.choose_spec (A.inverse b R h)).1
  range_eq := fun R h ↦ (Classical.choose_spec (A.inverse b R h)).2.1
  norm_le := fun R h ↦ (Classical.choose_spec (A.inverse b R h)).2.2.2.2

/-- **The coherent correction family from the slice inverses.** For a finite carrier, the slice inverses `A` of
`uniform-right-inverse--stage-phase-slice` give a coherent correction family over the slices `C` and the source
identifications `S`. -/
theorem nonempty_stageCoherentCorrectionFamily_of_inverse (hFin : Finite B)
    (A : AllStagePhaseSliceInverse G φ hw S C) : Nonempty (StageCoherentCorrectionFamily S C) := by
  have hM : ∀ b : B, Nonempty (CoherentMember S C b) := fun b ↦
    nonempty_coherentMember S C b (memberSliceInverse A b)
  let Mb : ∀ b : B, CoherentMember S C b := fun b ↦ Classical.choice (hM b)
  obtain ⟨K, hKthr, hKeq⟩ := StageCorrectionFamily.exists_ofPairs hFin (fun b ↦ (Mb b).pair)
  have hKN : K.threshold ≤ max K.threshold C.neck := le_max_left _ _
  have hCN : C.neck ≤ max K.threshold C.neck := le_max_right _ _
  have hSN : S.start ≤ max K.threshold C.neck := C.source_neck.trans hCN
  refine ⟨{
    family := laterFamily K hKN
    source_start_le := hSN
    slice_neck_le := hCN
    inverse_range := fun b R hR ↦ ?_
    continuous_carried := fun b a _ ↦ ?_ }⟩
  · obtain ⟨h, hinv, -⟩ := hKeq b R (hKN.trans hR)
    change (K.inverse b R (hKN.trans hR)).range = C.slice b ⟨R, hSN.trans hR⟩
    rw [hinv]
    exact (Mb b).inverse_range R h
  · have hthr : (Mb b).pair.threshold ≤ max K.threshold C.neck := (hKthr b).trans hKN
    have hcont := (Mb b).continuous_carried a
    have hj : Continuous (fun R : {R : (S.weightedGauge b a).neighborhood // max K.threshold C.neck ≤ R.val.val} ↦
        (⟨R.1, hthr.trans R.2⟩ :
          {R : (S.weightedGauge b a).neighborhood // (Mb b).pair.threshold ≤ R.val.val})) :=
      continuous_subtype_val.subtype_mk _
    refine (hcont.comp hj).congr fun R ↦ ?_
    obtain ⟨h, -, hcorr⟩ := hKeq b R.1.val.val (hKN.trans R.2)
    change (carry S b a R.1).symm ((Mb b).pair.correction R.1.val.val (hthr.trans R.2)) =
      (carry S b a R.1).symm (K.correction b R.1.val.val (hKN.trans R.2))
    rw [hcorr]

end Family

/-- **Action `strip-gluing--stage-coherent-corrections`.** For the member `P` with its weight `hw`, under exactly the
hypotheses of the published slice-inverse theorem `nonempty_allStagePhaseSliceInverse` (the original local packet
`hPacket`, regular retained sections `hreg` at `s ≠ ∅`, the base model weight cap `hcap` with `δ < cap`), for the
source identifications `S` and the slices `C` there is a coherent correction family. -/
theorem nonempty_stageCoherentCorrectionFamily {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap)
    (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S) :
    Nonempty (StageCoherentCorrectionFamily S C) :=
  nonempty_stageCoherentCorrectionFamily_of_inverse
    (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)
    (Classical.choice (nonempty_allStagePhaseSliceInverse G φ hw S C hPacket hreg hcap hcapδ))

/-- The same with the source identifications and the slices produced by their published existence theorems
(`nonempty_allStageTwistedSourceThreshold`, `nonempty_allStagePhysicalPhaseSlices`). -/
theorem exists_slices_stageCoherentCorrectionFamily {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap) :
    ∃ (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S),
      Nonempty (StageCoherentCorrectionFamily S C) := by
  obtain ⟨S⟩ := nonempty_allStageTwistedSourceThreshold G φ hw hPacket hreg
  obtain ⟨C⟩ := nonempty_allStagePhysicalPhaseSlices G φ hw S hPacket hreg
  exact ⟨S, C, nonempty_stageCoherentCorrectionFamily hPacket hreg hcap hcapδ S C⟩

end JainFirst.Unconditional.StageCoherentCorrections

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.nonempty_stageCoherentCorrectionFamily
