module

public import JainFirst.Unconditional.StageCoherentCorrections.General
public import JainFirst.Pairwise.NativeOrdinaryCoherentRecovery

/-!
# Physical applications of the same coherent ordinary-stage family

The producer's `StageCoherentCorrectionFamily.toGeneral` is the literal field
`family`. Every result here applies the existing original physical recovery
and invariant theorems to that projection of the supplied coherent family
`K`. Its member, weight, retained frames, offsets, inverses, zeros, full
chords and complete broken-pair carrier are unchanged, including the empty
stage. No correction family or phase family is selected by these consumers.

The original packet proves complete-carrier finiteness. One later common neck
then gives nonstationarity, signed integral class addition and exact original
energy addition for the same named native recoveries. The physical-jet result
concerns all spatial derivatives on the original shifted compact windows;
it makes no assertion about derivatives with respect to the neck parameter.

The final existence theorem uses the published coherent producer once, over
the supplied original source identifications and slices, and returns all
seven applications for that one family.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentApplications

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Unconditional.StageGluing.Recovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentApplicationsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw}
  {C : AllStagePhysicalPhaseSlices G φ hw S}

/-- The published native recovery of the literal general-family projection
of this coherent family, at the same member and neck. -/
def nativeStrip (K : StageCoherentCorrectionFamily S C)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    Strip (P.data b.stage) b.input b.output :=
  K.toGeneral.nativeStrip b R hR

/-- Identifying the named recovery introduces no new strip choice. -/
theorem nativeStrip_eq (K : StageCoherentCorrectionFamily S C)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    nativeStrip K b R hR = K.toGeneral.nativeStrip b R hR := rfl

/-- The entire compactified physical map is the original chart applied to
this coherent family's exact zero, with its original restored offset. -/
theorem nativeStrip_map (K : StageCoherentCorrectionFamily S C)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    (nativeStrip K b R hR).map =
      (K.family.preglue b R hR).nativeChart.map (K.family.correction b R hR) := rfl

/-- Smooth native recovery on the original closed strip for the same
coherent correction, at every member and neck of its complete carrier. -/
theorem smoothRecovery (K : StageCoherentCorrectionFamily S C) :
    General.SmoothRecoveryAt K.toGeneral :=
  General.smoothRecoveryAt K.toGeneral

/-- The original Hamiltonian Floer residual vanishes for the same physical
maps of the coherent family. -/
theorem physicalEquation (K : StageCoherentCorrectionFamily S C) :
    General.PhysicalEquationAt K.toGeneral :=
  General.physicalEquationAt K.toGeneral

/-- The original physical energy density of every same-family recovery is
integrable on the full infinite strip. -/
theorem finiteEnergy (K : StageCoherentCorrectionFamily S C) :
    General.FiniteEnergyAt K.toGeneral :=
  General.finiteEnergyAt K.toGeneral

/-- All spatial jets converge on the original left and right compact
windows after their original opposite longitudinal shifts. This is not a
neck-parameter differentiability statement. -/
theorem physicalJets (K : StageCoherentCorrectionFamily S C) :
    General.PhysicalJetsAt K.toGeneral :=
  General.physicalJetsAt K.toGeneral

/-- One later neck works simultaneously for the nonstationarity, full
signed integral class and exact energy of this same coherent family.
Finiteness is derived from the same original packet, including the base. -/
theorem exists_invariantNeck {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (nativeStrip K b R (hN.trans hR)).Nonstationary ∧
          (nativeStrip K b R (hN.trans hR)).polygonClass =
            b.left.val.polygonClass + b.right.val.polygonClass ∧
          (nativeStrip K b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy :=
  NativeOrdinaryCoherentRecovery.exists_invariantNeck_of_originalLocalPacket hPacket hreg K.toGeneral

/-- Nonstationarity at a common later neck on the complete original carrier. -/
theorem nonstationarity {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (nativeStrip K b R (hN.trans hR)).Nonstationary := by
  obtain ⟨N, hN, h⟩ := exists_invariantNeck hPacket hreg K
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).1⟩

/-- Signed integral class addition for the literal coherent-family maps. -/
theorem classAddition {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    General.ClassAdditionAt K.toGeneral := by
  obtain ⟨N, hN, h⟩ := exists_invariantNeck hPacket hreg K
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).2.1⟩

/-- The original total energy is exactly additive past a common later
neck and converges to that sum along every cofinal filter of neck lengths. -/
theorem totalEnergy {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    General.TotalEnergyAt K.toGeneral := by
  obtain ⟨N, hN, h⟩ := exists_invariantNeck hPacket hreg K
  exact ⟨⟨N, hN, fun b R hR ↦ (h b R hR).2.2⟩,
    fun b _ _ length hLength hNeck ↦ K.toGeneral.tendsto_energy b length hLength hNeck⟩

/-- The six established physical recovery predicates attached to the
literal coherent family, with no external finiteness premise. The seventh
application, nonstationarity, is recorded with the common invariant neck. -/
theorem recoveryProperties {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    General.RecoveryProperties K.toGeneral :=
  NativeOrdinaryCoherentRecovery.recoveryProperties_of_originalLocalPacket hPacket hreg K.toGeneral

/-- Construct one coherent family from the published producer over the
supplied original source identifications and phase slices. All seven
applications and their common invariant neck refer to that one family. -/
theorem exists_applications [DecidableEq V] {rate cap : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ εL cap)
    (hcapδ : δ < cap) (S : AllStageTwistedSourceThreshold G φ hw)
    (C : AllStagePhysicalPhaseSlices G φ hw S) :
    ∃ K : StageCoherentCorrectionFamily S C,
      General.RecoveryProperties K.toGeneral ∧
      ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
        ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
          (nativeStrip K b R (hN.trans hR)).Nonstationary ∧
            (nativeStrip K b R (hN.trans hR)).polygonClass =
              b.left.val.polygonClass + b.right.val.polygonClass ∧
            (nativeStrip K b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨K⟩ := nonempty_stageCoherentCorrectionFamily hPacket hreg hcap hcapδ S C
  exact ⟨K, recoveryProperties hPacket hreg K, exists_invariantNeck hPacket hreg K⟩

end JainFirst.Pairwise.NativeOrdinaryCoherentApplications
