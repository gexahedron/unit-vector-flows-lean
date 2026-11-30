module

public import JainFirst.Native.StripAnalysis.FrameAtlas
public import JainFirst.Native.BlockF2CoreEndsFredholm
import all JainFirst.Native.BlockF2CornerStripInverse
import all JainFirst.Native.BlockF2FrameAtlasFredholm
import all JainFirst.Native.BlockFEnds

/-!
# Specialization to the actual block corners

The generic transverse model takes exactly the block corner chart form,
principal structure, and two checked transverse planes. Its completed
operator and local frame conversion use the same original raw carriers.
-/

public noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- The compatible transverse data at the actual block corner. -/
@[expose] def blockCornerTransverseModel {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (c : Corner t) : StripTransverseModel V :=
  let h := cornerSymplecticForm_compatible_lagrangian c ht0 ht
  ⟨cornerSymplecticForm c, cornerStructure c, lowerCornerPlane c, upperCornerPlane c,
    h.1, h.2.1, h.2.2, (corner_planes_isCompl ht0 ht c).disjoint⟩

/-- The actual completed block operator is the corresponding generic operator. -/
theorem stripJetOperator_eq_blockStripJetOperator
    (δ : ℝ) (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Lp Symbol ∞ μStrip) :
    stripJetOperator δ P p M = blockStripJetOperator δ P p M := by
  ext1 x
  apply Lp.ext
  exact (stripJetOperator_ae δ P p M x).trans (blockStripJetOperator_ae δ P p M x).symm

/-- Every verified block local frame is a local frame with the same model,
region, and fibre maps in the generic transverse assembly. -/
def BlockStripLocalCornerFrame.toTransverseLocalFrame {t κ : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) {P : PlaneField} {J : Point → Endomorphism}
    (F : BlockStripLocalCornerFrame (t := t) P J κ) : StripTransverseLocalFrame P J κ where
  model := blockCornerTransverseModel ht0 ht F.corner
  region := F.region
  regionOpen := F.regionOpen
  intoModel := F.intoModel
  outOfModel := F.outOfModel
  intoSmooth := F.intoSmooth
  outSmooth := F.outSmooth
  inverse := F.inverse
  principal := F.principal
  intoPlanes := F.intoPlanes
  outPlanes := F.outPlanes
  bounded := F.bounded
  jetDecay := F.jetDecay

end JainFirst.Native.Slice.Block
