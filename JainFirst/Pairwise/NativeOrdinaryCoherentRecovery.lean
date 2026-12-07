module

public import JainFirst.Unconditional.StageGluing.Recovery.GeneralInvariants
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Assembly

/-!
# Identifying and applying one ordinary-stage native recovery

The arbitrary-family recovery theorems already prove smoothness, the physical
equation, finite energy and convergence for `StageCorrectionFamily`. This file
does not construct a coherent family or select another family of zeros.

It supplies the two remaining bookkeeping steps needed by applications of one
such family: a native recovery with the same full compactified map is exactly
the published recovery, and the original packet proves finiteness of the
complete carrier, including the empty stage. Consequently one later common
neck gives nonstationarity, signed class addition and exact energy addition for
any already supplied recovery of those same maps.

The coherent recovery application actions still require attachment of the
actual producer's literal general-family projection to these theorems.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentRecovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations finite_allStageBrokenConfigurations)
open JainFirst.Unconditional.StageGluing.Recovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentRecoveryFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}

/-- Full-map equality identifies any supplied native recovery with the original
one; no quotient, translation, fresh choice or end-path comparison is used. -/
theorem nativeStrip_eq_of_map_eq (S : StageCorrectionFamily P hw)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R)
    (g : Strip (P.data b.stage) b.input b.output)
    (hg : g.map = (S.preglue b R hR).nativeChart.map (S.correction b R hR)) :
    S.nativeStrip b R hR = g := by
  cases g
  cases hg
  rfl

/-- The literal full physical map has exactly one native recovery, at every
stage and every neck of the original family. -/
theorem existsUnique_nativeStrip (S : StageCorrectionFamily P hw)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R) :
    ∃! g : Strip (P.data b.stage) b.input b.output,
      g.map = (S.preglue b R hR).nativeChart.map (S.correction b R hR) := by
  refine ⟨S.nativeStrip b R hR, S.nativeStrip_map b R hR, ?_⟩
  intro g hg
  exact (nativeStrip_eq_of_map_eq S b R hR g hg).symm

/-- The same original packet and regularity prove all six existing recovery
properties for the supplied family. Complete-carrier finiteness is derived,
including the base stage, and no new correction family is selected. -/
theorem recoveryProperties_of_originalLocalPacket
    {hε : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (S : StageCorrectionFamily P hw) :
    General.RecoveryProperties S :=
  General.recoveryProperties S (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

/-- One common neck works for nonstationarity, the original signed class and
the exact original energy on the complete carrier of the same packet. -/
theorem exists_invariantNeck_of_originalLocalPacket
    {hε : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (S : StageCorrectionFamily P hw) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (S.nativeStrip b R (hN.trans hR)).Nonstationary ∧
          (S.nativeStrip b R (hN.trans hR)).polygonClass =
            b.left.val.polygonClass + b.right.val.polygonClass ∧
          (S.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy :=
  S.exists_invariantNeck (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

/-- The same common neck and invariants hold for an already supplied native
family with exactly the original full physical maps. This identifies recovery
choices across consumers rather than choosing a replacement recovery. -/
theorem exists_suppliedRecovery_invariantNeck_of_originalLocalPacket
    {hε : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (S : StageCorrectionFamily P hw)
    (g : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), S.threshold ≤ R →
      Strip (P.data b.stage) b.input b.output)
    (hg : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R),
      (g b R hR).map = (S.preglue b R hR).nativeChart.map (S.correction b R hR)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (g b R (hN.trans hR)).Nonstationary ∧
          (g b R (hN.trans hR)).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass ∧
          (g b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨N, hN, h⟩ := exists_invariantNeck_of_originalLocalPacket hPacket hreg S
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  rw [← nativeStrip_eq_of_map_eq S b R (hN.trans hR) (g b R (hN.trans hR))
    (hg b R (hN.trans hR))]
  exact h b R hR

end JainFirst.Pairwise.NativeOrdinaryCoherentRecovery
