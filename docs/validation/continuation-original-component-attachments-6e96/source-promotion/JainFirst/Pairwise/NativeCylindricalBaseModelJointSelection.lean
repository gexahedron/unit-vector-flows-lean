module

public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight

/-!
# One initial packet with cylindrical and base-model weights

UNCOMPILED RESEARCH CANDIDATE.

The two independent positive caps are intersected before the original
bounded packet selector is invoked once. The full original local packet,
the complete cylindrical weight certificate, and the normalized base-model
cap are retained at that same F, aL and delta.

This is a stronger initial existence theorem. It does not enrich an
already selected weaker packet or identify any two Classical.choose
witnesses. The original cylindrical family, height, collar and test window
are inputs and remain unchanged. Later ordinary/continuation charts,
recovery maps, preglue frames and physical phases are not chosen here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeBaseStageRetained
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalJointCapAssembly
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

/-- Invoke the original packet selector once below the complete
cylindrical cap and the independent normalized base-model cap. All
returned certificates belong to the identical initial packet and weight. -/
theorem select_originalPacket_at_completeCylindricalWeight_and_baseModels
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F aL ∧
        OriginalPacketCylindricalWeight hQ W axes F aL δ ∧
        ∃ baseCap : ℝ, BaseModelWeightCap G φ ε baseCap ∧ δ < baseCap := by
  obtain ⟨β, hβ, hCyl⟩ := exists_completeCylindricalWeightCap hQ W hU axes ha hε hπ
  obtain ⟨baseCap, hBase⟩ := exists_baseModelWeightCap G φ hε hπ
  have hJoint : 0 < min β baseCap := lt_min hβ hBase.1
  obtain ⟨rate, hRate, δ, hδ, hSmall, F, aL, hPacket⟩ :=
    originalLocalPacket_selector ε hε hπ (min β baseCap) hJoint
  have hδCyl : δ < β := hSmall.trans_le (min_le_left _ _)
  have hδBase : δ < baseCap := hSmall.trans_le (min_le_right _ _)
  exact ⟨min β baseCap, hJoint, rate, hRate, δ, hδ, hSmall, F, aL,
    hPacket, hCyl δ hδ hδCyl F aL, baseCap, hBase, hδBase⟩

end JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
