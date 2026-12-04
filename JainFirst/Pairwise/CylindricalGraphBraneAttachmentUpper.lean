module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The full trace product on the original remaining graph stage

The selected completed trace keeps its previously constructed atlas.  Its
product with the actual untouched graph stage gives the full noncompact
upper embedding.  Properness and the Lagrangian condition are consequences
of the constructed factors, and the range is the literal upper label used
by `actualSharedData` and its native chord and strip carriers.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.CylindricalGraphBraneAttachment

open Floer GraphTrace NativeCylindricalGraph NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "A" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "hA" =>
  (SmoothTwoForm.IsSymplectic.isNondegenerate
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The entire original noncompact upper brane, with all untouched factors. -/
def upperEmbedding (s : Finset E) :
    SmoothEmbedding ((IT).prod (nativeStageModel (remainingActive edge s))) IA ∞
      (cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)) A :=
  cobordismFixedBoundaryUpperEmbedding hR (remainingEmbedding edge s)

@[simp] theorem upperEmbedding_apply (s : Finset E)
    (p : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)) :
    upperEmbedding edge hR s p = (p.1.val, remainingParam edge s p.2) :=
  cobordismFixedBoundaryUpperEmbedding_apply hR (remainingEmbedding edge s) p

/-- Every original trace point and every original remaining-stage point occurs. -/
theorem upperEmbedding_range (s : Finset E) :
    range (upperEmbedding edge hR s) =
      cobordismFixedBoundaryUpper hR (remainingStage edge s) := by
  rw [upperEmbedding, cobordismFixedBoundaryUpperEmbedding_range]
  change cobordismFixedBoundaryUpper hR (range (remainingParam edge s)) = _
  rw [remainingParam_range]

/-- Lagrangian for the same native area form as the constructed cylindrical datum. -/
theorem upperEmbedding_isLagrangian (s : Finset E) :
    (hA).IsLagrangianEmbedding ((IT).prod (nativeStageModel (remainingActive edge s)))
      (upperEmbedding edge hR s) :=
  mixedStageCobordismRelativeUpperEmbedding_isLagrangian RD hR
    (remainingEmbedding edge s) (remainingParam_isLagrangian edge s).isLagrangianMap

/-- Properness is derived from the closed full trace and compact untouched factors. -/
theorem upperEmbedding_isProperMap (s : Finset E) :
    IsProperMap (upperEmbedding edge hR s) := by
  have he : (upperEmbedding edge hR s :
      cylindricalTrace hR × NativeStageCarrier (remainingActive edge s) → A) =
      Prod.map (Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere))
        (remainingEmbedding edge s) := by
    funext p
    exact upperEmbedding_apply edge hR s p
  rw [he]
  exact ((isClosed_cylindricalTrace hR (by
    have hsmall := Fact.out (p := R < 1 / 8)
    linarith)).isProperMap_subtypeVal).prodMap
    (remainingEmbedding edge s).contMDiff.continuous.isProperMap

end JainFirst.Pairwise.CylindricalGraphBraneAttachment
