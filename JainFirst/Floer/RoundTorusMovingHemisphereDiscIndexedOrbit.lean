module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbitRaw
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarPhysicalOrbit
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The two actual source automorphism directions of the selected moving
hemisphere, in the same original indexed raw jet carrier. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "T" => (F × F × F)
local notation "K" => closedDisc
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "L" => roundDiscEquatorModelLinear
local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear
local notation "g" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "gt" => roundTorusMovingHemisphereDiscIndexedTupleEquiv (q := q)
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "S" => roundTorusMovingHemisphereDiscSpherePoint
local notation "A" => roundTorusMovingHemisphereDiscAffineDerivative
local notation "V" => roundTorusMovingHemisphereDiscNativeValue
local notation "orb" => roundTorusMovingHemisphereDiscIndexedOrbit
local notation "o" => roundTorusMovingHemisphereDiscScalarOrbitField
local notation "s" => roundTorusMovingHemisphereDiscSourceField

/-- The selected original indexed orbit is the raw jet of the actual
physical infinitesimal conformal action. -/
theorem roundTorusMovingHemisphereDiscIndexedOrbit_raw_physical (hq : 2 < q)
    (a : Fin 3 → Circle) (j : Fin 2) :
    ((orb hq j).val : ℂ → E × E × E) =ᵐ[μ]
      jet (fun z ↦ roundTorusMovingHemisphereDiscIndexedFrame hq a 0 z
        (mfderivWithin Iℝ Iπ (u hq a 0) K z ((tangentSpaceCastModel Iℝ z).symm (s j z)))) := by
  let ξ : ℂ → E := fun z ↦ ![(L).symm (o j z), (0 : F), (0 : F)]
  let ζ : ℂ → E := fun z ↦ roundTorusMovingHemisphereDiscIndexedFrame hq a 0 z
    (mfderivWithin Iℝ Iπ (u hq a 0) K z ((tangentSpaceCastModel Iℝ z).symm (s j z)))
  have he : EqOn ξ ζ K := by
    intro w hw
    let z : K := ⟨w, hw⟩
    let h₀ : ℂ → UnitSphere := m hq (a 0) 0
    let b₁ := (roundDiscSphereEquatorPoint (a 1)).val
    let b₂ := (roundDiscSphereEquatorPoint (a 2)).val
    have hu : u hq a 0 = fun w ↦ ![h₀ w, b₁, b₂] := by
      funext w
      rw [roundTorusMovingHemisphereDiscIndexedMap_apply, (G).map_zero]
      change ![m hq (a 0) 0 w, roundDiscEquatorNativeMap hq (a 1) 0 w,
        roundDiscEquatorNativeMap hq (a 2) 0 w] = _
      rw [roundDiscEquatorNativeMap_zero, roundDiscEquatorNativeMap_zero]
    have hsD : MDifferentiableAt Iℝ (𝓡 2) h₀ w := by
      unfold h₀
      rw [roundTorusMovingHemisphereDiscNativeMap_zero]
      exact ((contMDiff_roundTorusMovingHemisphereDiscSpherePoint).mdifferentiable (by simp) _).comp w
        (((hasFDerivAt_id w (𝕜 := ℝ)).const_mul (a 0 : ℂ)).hasMFDerivAt.mdifferentiableAt)
    have hD (c : TangentSpace Iℝ w) :
        mfderivWithin Iℝ Iπ (u hq a 0) K w c =
          ![mfderivWithin Iℝ (𝓡 2) h₀ K w c, (0 : F), (0 : F)] := by
      rw [hu]
      have hP (i : Fin 3) : MDifferentiableAt Iℝ (𝓡 2) (fun w : ℂ ↦ ![h₀ w, b₁, b₂] i) w := by
        fin_cases i
        · exact hsD
        · exact mdifferentiableAt_const
        · exact mdifferentiableAt_const
      have h := (TauCeti.hasMFDerivAt_pi (fun i ↦ (hP i).hasMFDerivAt)).hasMFDerivWithinAt («s» := K)
      have hUn := uniqueMDiffOn_closedDisc w hw
      rw [h.mfderivWithin hUn, hsD.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin hUn]
      funext i
      fin_cases i
      · rfl
      · change mfderiv Iℝ (𝓡 2) (fun _ : ℂ ↦ b₁) w c = (0 : F)
        simp only [mfderiv_const, zero_apply]
      · change mfderiv Iℝ (𝓡 2) (fun _ : ℂ ↦ b₂) w c = (0 : F)
        simp only [mfderiv_const, zero_apply]
    let v := (tangentSpaceCastModel Iℝ w).symm (s j w)
    let d : E := mfderivWithin Iℝ Iπ (u hq a 0) K w v
    have hb := roundTorusMovingHemisphereDiscIndexedFrame_apply hq a (0 : U) w d
    have hg : G (0 : U) = (0, 0, 0) := (G).map_zero
    rw [hg] at hb
    have hd : d = ![mfderivWithin Iℝ (𝓡 2) h₀ K w v, (0 : F), (0 : F)] := hD v
    change ξ w = roundTorusMovingHemisphereDiscIndexedFrame hq a 0 w d
    rw [hb, hd]
    unfold ξ
    funext i
    fin_cases i
    · exact (roundTorusMovingHemisphereDiscMovingOrbit_read hq (a 0) j z).symm
    · exact ((roundDiscEquatorNativeFrame hq (a 1) 0 w).map_zero).symm
    · exact ((roundDiscEquatorNativeFrame hq (a 2) 0 w).map_zero).symm
  have hz : ∀ᵐ z ∂μ, z ∈ K := by
    unfold surfaceMeasure
    exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
  filter_upwards [roundTorusMovingHemisphereDiscIndexedOrbit_raw_model hq j, hz] with z h hz
  rw [h]
  change jet ξ z = jet ζ z
  unfold surfaceJet
  rw [he hz, fderivWithin_congr' he hz]

end JainFirst.NativeInterface.V2
