module

public import JainFirst.Unconditional.FixedContinuationEnergy.CorrectedDifference
public import JainFirst.Unconditional.CrossBlock.Energy.FactorMaslovArea
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
import all JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-! Use the actual compact Lagrangian presentation to integrate each
label, allowing distinct domain models for different labels. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Extraction.EnergyArea CrossBlock

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
  (B : BraneData I M) {L : Set M} (hL : B.support = L) (hB : B.Valid hω)


theorem label_manifold :
    letI := supportCharts B hL hB.2.1.isSmoothEmbedding.isEmbedding
    IsManifold B.model ∞ L := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  exact support_isManifold B hL hB.2.1.isSmoothEmbedding.isEmbedding

theorem label_embedding :
    letI := supportCharts B hL hB.2.1.isSmoothEmbedding.isEmbedding
    IsSmoothEmbedding B.model I ∞ (Subtype.val : L → M) := by
  let := supportCharts B hL hB.2.1.isSmoothEmbedding.isEmbedding
  let : IsManifold B.model ∞ B.carrier := hB.1
  let := label_manifold B hL hB
  have h := isSmoothEmbedding_comp_diffeomorph
    (supportDiffeomorph B hL hB.2.1.isSmoothEmbedding.isEmbedding) hB.2.1.isSmoothEmbedding
  rwa [supportDiffeomorph_val] at h

theorem label_zero [FiniteDimensional ℝ E] [SecondCountableTopology M] [SigmaCompactSpace M] :
    letI := supportCharts B hL hB.2.1.isSmoothEmbedding.isEmbedding
    mpullback B.model I (Subtype.val : L → M) form.val = 0 := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  exact mpullback_support_val_eq_zero B hL hB.2.1.isSmoothEmbedding.isEmbedding hB.2.1.isSmoothEmbedding.contMDiff form
    (mpullback_eq_zero_of_isLagrangianMap hω hB.2.1.isLagrangianMap)

include B hB hL in
theorem label_compact : SigmaCompactSpace L :=
  support_sigmaCompact (hL ▸ hB.2.2)

variable [FiniteDimensional ℝ E] [SecondCountableTopology M] [SigmaCompactSpace M]

def labelArea (B : BraneData I M) {L : Set M} (hL : B.support = L) (hB : B.Valid hω)
    (hc : mextDeriv form.val = 0) (z : DiscClass (M := M) L) : ℝ := by
  let := supportCharts B hL hB.2.1.isSmoothEmbedding.isEmbedding
  let := label_manifold B hL hB
  let := label_compact B hL hB
  exact relativeArea (label_embedding B hL hB).contMDiff Topology.IsEmbedding.subtypeVal form hc
    (label_zero B hL hB) z

end JainFirst.Unconditional.FixedContinuationEnergy
