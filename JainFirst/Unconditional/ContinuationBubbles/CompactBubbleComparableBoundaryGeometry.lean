module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryData
import all JainFirst.StripBubble2Separation

/-! Fixed-brane compact signed comparable data. At every step the target and side come from the selected original compact continuation member. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The actual upper rotation changes the sign of the affine dilation
and not its absolute radius. The horizontal shift is still separate. -/
theorem compact_boundary_comparable_signed_affine
    (top : Bool) (p : R2) (c : ℂ) (r : ℝ) (z : ℂ) :
    boundarySourceAffine top p (aff c r z) =
      L (aff (LInv (boundarySourceAffine top p c)) (if top then -r else r) z) := by
  cases top <;> ext <;> simp [boundarySourceAffine,boundarySourceLinear_apply,
    StableExtraction.planeRescale,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

/-- Both native footprints use the original Euclidean measure in the
strip. The signed frame and the one real shift are applied just once. -/
theorem compact_boundary_comparable_signed_footprint
    (top : Bool) (p : R2) (c : ℂ) (r a : ℝ) (Q : Set ℂ) :
    originalNeckProbeFootprint (boundarySourceAffine top p) a (aff c r '' Q) =
      physicalBubbleFootprint ((a : ℂ) + LInv (boundarySourceAffine top p c))
        (if top then -r else r) Q := by
  rw [originalNeckProbeFootprint,physicalBubbleFootprint, affineFootprint,image_image,image_image]
  change (fun z ↦ boundarySourceAffine top p (aff c r z) + (a,0)) '' Q =
    (fun z ↦ L (((a : ℂ) + LInv (boundarySourceAffine top p c)) +
      ((if top then -r else r : ℝ) : ℂ) * z)) '' Q
  congr 1
  funext z
  rw [compact_boundary_comparable_signed_affine]
  have heq : ((a : ℂ) + LInv (boundarySourceAffine top p c)) +
      ((if top then -r else r : ℝ) : ℂ) * z =
      aff (LInv (boundarySourceAffine top p c)) (if top then -r else r) z + (a : ℂ) := by
    simp only [StableExtraction.planeRescale,Complex.real_smul]
    abel
  rw [heq,map_add]
  rfl

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_affine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_comparable_signed_footprint
