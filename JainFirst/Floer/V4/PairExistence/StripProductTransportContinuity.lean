module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.SphereRawTransport

/-!
# Continuity of the actual sphere-product tangent frame

The compactified rotation frame is continuous as a map into the tangent bundle.
This follows from its finite ambient matrix formula and radial normalization.
The result includes both compactified strip ends.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4.StripProductTransport

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D]

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D

variable {u : C(ChordInterval × ChordInterval, D → UnitSphere)}
  (T : StripProductTransport u)

/-- The literal ambient differential of the compactified rotation frame. -/
def ambientTangentFrame (q : Square) : Fibre →L[ℝ] Ambient :=
  (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (u q)).comp
    (T.tangentFromModel q).toContinuousLinearMap

/-- The actual tangent frame is the finite matrix action on the fixed tangent
at the central point, read in ambient coordinates. -/
theorem ambientTangentFrame_apply (q : Square) (x : Fibre) (d : D) :
    ofLp (T.ambientTangentFrame q x d) = T.matrixMap q d *ᵥ
      sphereRawTangent (u (stripTransportMidpoint, stripTransportMidpoint) d) (x d) := by
  change ofLp (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (u q)
    (T.tangentFromModel q x) d) = _
  rw [sphereProductInclusion_mfderiv_apply]
  change sphereRawTangent (u q d) (T.tangentFromModel q x d) = _
  have hp := congrFun (T.rotation_base_eq q) d
  have hd := TiltedTorus.mfderiv_productRotation (T.rotations q)
    (u (stripTransportMidpoint, stripTransportMidpoint))
    ((tangentSpaceCastModel Iₛ (u (stripTransportMidpoint, stripTransportMidpoint))).symm x) d
  have hframe : (T.tangentFromModel q x d : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv (𝓡 2) (𝓡 2) (TiltedTorus.sphereRotation (T.rotations q d))
        (u (stripTransportMidpoint, stripTransportMidpoint) d) (x d) :
        EuclideanSpace ℝ (Fin 2)) := by
    rw [tangentFromModel_apply]
    exact hd
  rw [hframe, ← hp]
  exact sphereRawTangent_sphereRotation _ _ _

/-- The ambient frame is jointly continuous in the compactified parameter and
the vector. No differentiability of the compactification is required. -/
theorem continuous_ambientTangentFrame_apply :
    Continuous (fun z : Square × Fibre ↦ T.ambientTangentFrame z.1 z.2) := by
  apply continuous_pi
  intro d
  let R : Fibre →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      ((mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3)
        (u (stripTransportMidpoint, stripTransportMidpoint) d)).comp
          (ContinuousLinearMap.proj d))
  have hM : Continuous (fun z : Square × Fibre ↦ T.matrixMap z.1 d) :=
    (continuous_apply d).comp (T.matrixMap.continuous.comp continuous_fst)
  have hR : Continuous (fun z : Square × Fibre ↦ R z.2) :=
    R.continuous.comp continuous_snd
  have h : Continuous (fun z : Square × Fibre ↦ T.matrixMap z.1 d *ᵥ R z.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : Square × Fibre ↦ ∑ j : Fin 3,
      T.matrixMap z.1 d i j * R z.2 j)
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hM)).mul
        ((continuous_apply j).comp hR))
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp h).congr
    fun z ↦ ?_
  apply ofLp_injective (p := 2)
  rw [ofLp_toLp, ambientTangentFrame_apply]
  rfl

/-- The actual rotation frame is continuous into the round tangent bundle on
the entire compactified square. -/
theorem continuous_tangentFromModel_totalSpace :
    Continuous (fun z : Square × Fibre ↦
      (⟨u z.1, T.tangentFromModel z.1 z.2⟩ : TangentBundle Iₛ (D → UnitSphere))) := by
  let H (z : Square × Fibre) : TangentBundle 𝓘(ℝ, Ambient) Ambient :=
    ⟨sphereProductInclusion D (u z.1), T.ambientTangentFrame z.1 z.2⟩
  have hH : Continuous H := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Ambient)).symm.continuous.comp
      (((sphereProductInclusion_contMDiff D).continuous.comp
        (u.continuous.comp continuous_fst)).prodMk T.continuous_ambientTangentFrame_apply)
  have hF : Continuous (fun z : Square × Fibre ↦
      tangentMap 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (H z)) := by
    apply continuous_iff_continuousAt.2
    intro z
    have hp := sphereProductInclusion_mem_ambientOpen D (u z.1)
    have hs := ((contMDiffOn_sphereProductNormalize D) _ hp).contMDiffAt
      ((sphereProductAmbientOpen D).isOpen.mem_nhds hp)
    exact (hs.continuousAt_tangentMap (by simp)).comp hH.continuousAt
  refine hF.congr fun z ↦ ?_
  apply TotalSpace.ext
  · exact sphereProductNormalize_inclusion D (u z.1)
  · apply heq_of_eq
    exact sphereProductNormalize_mfderiv_inclusion D (u z.1) (T.tangentFromModel z.1 z.2)

end JainFirst.Floer.V4.StripProductTransport
