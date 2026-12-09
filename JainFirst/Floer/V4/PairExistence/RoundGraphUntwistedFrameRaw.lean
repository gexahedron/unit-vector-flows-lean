module

public import JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-! The fixed physical rotation frame has a continuous readout in ambient tangent coordinates at every compactified parameter. -/

public noncomputable section

open Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u

/-- The raw ambient derivative of the actual untwisted centre frame. -/
@[expose] def roundGraphUntwistedFrameRaw (q : Square) : Fibre →L[ℝ] Ambient :=
  (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (v q)).comp
    (T.tangentFromModel q).toContinuousLinearMap

/-- Radial normalization is a left inverse of the actual inclusion derivative. -/
theorem injective_sphereProductInclusion_mfderiv (p : D → UnitSphere) :
    Injective (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) p) := by
  intro x y h
  have h' := congrArg (mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (sphereProductInclusion D p)) h
  rw [sphereProductNormalize_mfderiv_inclusion, sphereProductNormalize_mfderiv_inclusion] at h'
  exact h'

theorem injective_roundGraphUntwistedFrameRaw (q : Square) :
    Injective (roundGraphUntwistedFrameRaw G φ u T q) :=
  (injective_sphereProductInclusion_mfderiv (v q)).comp (T.tangentFromModel q).injective

/-- The ambient frame is continuous through both compactified ends because
its exact coordinate formula is a finite matrix action on a fixed direction. -/
theorem continuous_roundGraphUntwistedFrameRaw :
    Continuous (roundGraphUntwistedFrameRaw G φ u T) := by
  apply continuous_clm_apply.2
  intro x
  apply continuous_pi
  intro d
  let U₃ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hs : Continuous (fun q : Square ↦ roundGraphSpatialDirection G φ u (T.matrixMap q) x) :=
    ((contDiff_roundGraphSpatialDirection G φ u (n := ∞)).continuous).comp
      (T.matrixMap.continuous.prodMk continuous_const)
  refine (U₃.continuous.comp ((continuous_apply d).comp hs)).congr fun q ↦ ?_
  apply ofLp_injective (p := 2)
  change roundGraphSpatialDirection G φ u (T.matrixMap q) x d =
    ofLp (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (v q) (T.tangentFromModel q x) d)
  rw [roundGraphSpatialDirection_eq_native G φ u T, sphereProductInclusion_mfderiv_apply]
  rfl

end JainFirst.Floer.V4

