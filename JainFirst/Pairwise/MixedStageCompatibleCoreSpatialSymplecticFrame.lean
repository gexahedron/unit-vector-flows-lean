module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

/-!
# The exact round symplectic frame of a mixed-stage strip

The original fibre derivative is the true forward height rotation of the
straightened strip transport. It intertwines the round structure and
makes the moving trace planes Lagrangian for one fixed form.
-/

public noncomputable section

open Function Manifold Matrix Metric Module NormedSpace Set TauCeti WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Square" => (ChordInterval × ChordInterval)

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D

local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D

variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "U" => u.straightened axes
local notation "A" => mixedStageRoundData axes
local notation "Ω" => StripProductTransport.modelSymplecticForm U
local notation "R⁺" q => fun d : D ↦ sphereHeightRotation (axes d) ((q : Square).2 : ℝ)

/-- The actual native inverse frame at the centre of the compact fibre. -/
def mixedStageCompatibleCoreSpatialCentreFrame (q : Square) : Fibre ≃L[ℝ] TangentSpace Iₛ (u.map q) :=
  (T.tangentFromModel q).trans
    (((TiltedTorus.productRotation (R⁺ q)).mfderivToContinuousLinearEquiv (by simp) (U q)).trans
      (tangentSpaceCast Iₛ _ (u.map q)))

theorem mixedStageCompatibleCoreSpatialCentreFrame_apply (q : Square) (v : Fibre) :
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) =
      (show Fibre from mfderiv Iₛ Iₛ (TiltedTorus.productRotation (R⁺ q)) (U q) (T.tangentFromModel q v)) := by
  rw [mixedStageCompatibleCoreSpatialCentreFrame, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

theorem mixedStageCompatibleCoreSpatialCentrePoint_eq (q : Square) :
    TiltedTorus.productRotation (R⁺ q) (U q) = u.map q := by
  rw [← sub_zero (q.2 : ℝ), ← chordFlow_eq_productRotation_of_height A axes (by rfl)]
  change chordFlow A 0 (q.2 : ℝ) (chordFlow A (q.2 : ℝ) 0 (u.map q)) = u.map q
  rw [chordFlow_trans A hω, chordFlow_self]

/-- True centre frames preserve the actual product symplectic form on
the whole compactification. -/
theorem mixedStageCompatibleCoreSpatialCentreFrame_eval₂ (q : Square) (v w : Fibre) :
    (σ).eval₂ (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v)
        (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q w) = Ω v w := by
  let H := TiltedTorus.productRotation (R⁺ q)
  let a : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)
  let b : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q w)
  have h₁ := mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q v
  have h₂ := mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q w
  let g (y : P) (v w : Fibre) := (σ).eval₂ y v w
  change g (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v)
    (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q w) = Ω v w
  calc
    _ = g (u.map q) a b := congrArg₂ (g (u.map q)) h₁ h₂
    _ = g (H (U q)) a b := congrArg (fun y ↦ g y a b) (mixedStageCompatibleCoreSpatialCentrePoint_eq G axes u q).symm
    _ = (σ).eval₂ (U q) (T.tangentFromModel q v) (T.tangentFromModel q w) :=
      productRotation_eval₂ (R⁺ q) (U q) _ _
    _ = Ω v w := StripProductTransport.tangentFromModel_eval₂ U T q v w

/-- The actual vertical derivative at zero is the same exact simultaneous
rotation frame, read by the ambient differential. -/
theorem mixedStageCompatibleCoreSpatialVertical_eq_centreFrame (q : Square) (v : Fibre) :
    fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes u) (mixedStageCompatibleCoreSpatialFeatures G axes u T q, 0) v =
      mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (u.map q)
        (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) := by
  funext d
  apply ofLp_injective (p := 2)
  rw [sphereProductInclusion_mfderiv_apply, mixedStageCompatibleCoreSpatialFiberDerivative_zero]
  let H := TiltedTorus.productRotation (R⁺ q)
  let w : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)
  have hw := mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q v
  change _ = dartRawTangent (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) d
  let g (y : P) (w : Fibre) := dartRawTangent y w d
  calc
    _ = g (H (U q)) w := by
      rw [show g (H (U q)) w = _ from dartRawTangent_productRotation (R⁺ q) (U q)
        (T.tangentFromModel q v) d]
      congr 1
      change _ = exp ((q.2 : ℝ) • (soThreeEquiv ℝ (ofLp (axes d)) : Matrix (Fin 3) (Fin 3) ℝ))
      rw [coe_soThreeEquiv]
    _ = g (u.map q) w := congrArg (fun y ↦ g y w) (mixedStageCompatibleCoreSpatialCentrePoint_eq G axes u q)
    _ = _ := congrArg (g (u.map q)) hw.symm

private theorem mixedStageCompatibleCoreSpatialEdgeFrame_eval₂ (side : Bool) (s : ℝ) (v w : Fibre) :
    (σ).eval₂ (mixedStageCompatibleCoreSpatialEdgePoint G axes u side s) (mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s v)
      (mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s w) = Ω v w := by
  cases side
  · exact StripProductTransport.tangentFromModel_eval₂ U T (stripParameter s, chordStart) v w
  · let q : Square := (stripParameter s, chordFinish)
    let R := fun d : D ↦ sphereHeightRotation (axes d) 1
    let Q := TiltedTorus.productRotation R
    let e := Q.mfderivToContinuousLinearEquiv (by simp) (U q)
    change (σ).eval₂ (Q (U q)) (e (T.tangentFromModel q v)) (e (T.tangentFromModel q w)) = Ω v w
    have he (a : TangentSpace Iₛ (U q)) :
        e a = mfderiv Iₛ Iₛ Q (U q) a := DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) a
    rw [he, he]
    calc
      _ = (σ).eval₂ (U q) (T.tangentFromModel q v) (T.tangentFromModel q w) :=
        productRotation_eval₂ R (U q) _ _
      _ = _ := StripProductTransport.tangentFromModel_eval₂ U T q v w

section

variable [Fintype V] [DecidableEq E]

/-- Both actual moving mixed-stage trace planes are Lagrangian for the one
fixed symplectic form in the simultaneous rotation frame. -/
theorem mixedStageCompatibleCoreSpatialPlanes_isLagrangian (side : Bool) (s : ℝ) :
    (Ω).IsLagrangian (mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s) := by
  let L := mixedStageBoundaryBrane G φ stage side
  let y := mixedStageCompatibleCoreSpatialEdgePoint G axes u side s
  let e := mixedStageCompatibleCoreSpatialEdgeFrame G axes u T side s
  let Q := mixedStageCompatibleCoreSpatialPlanes G φ axes u T side s
  have hL := (mixedStageBoundaryBrane_valid G φ stage side).2.1
  let : IsManifold L.model ∞ L.carrier := (mixedStageBoundaryBrane_valid G φ stage side).1
  obtain ⟨p, hp⟩ := mixedStageCompatibleCoreSpatialEdgePoint_support G φ axes u side s
  have hP (v : Fibre) (hv : v ∈ Q) : e v ∈ L.tangent p :=
    (tangentAt_iff_mem_tangent L hL.isEmbedding.injective p hp (e v)).1
      ((mixedStageCompatibleCoreSpatialPlanes_mem G φ axes u T side s v).1 hv)
  have hIso : (Ω).IsIsotropic Q := by
    apply SymplecticForm.isIsotropic_iff.2
    intro v hv w hw
    rw [← mixedStageCompatibleCoreSpatialEdgeFrame_eval₂ G axes u T side s v w]
    have h0 := SymplecticForm.isIsotropic_iff.1
      (hL.isLagrangianMap p).isIsotropic (e v) (hP v hv) (e w) (hP w hw)
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h0
    change (σ).eval₂ y (e v) (e w) = 0
    exact (congrArg (fun x : P ↦ (σ).eval₂ x (show Fibre from e v) (show Fibre from e w)) hp).symm.trans h0
  apply hIso.isLagrangian_of_finrank
  rw [mixedStageCompatibleCoreSpatialPlanes_finrank]
  cases side
  · exact graphBranes_half_dimension G φ Floer.V2.Label.vertex
  · exact nativeStage_half_dimension stage

end

local notation "Jmodel" => StripProductTransport.modelStructure (u := U)

/-- The original centre frame intertwines the fixed round model at
every point of the compactified strip. -/
theorem mixedStageCompatibleCoreSpatialCentreFrame_intertwines_round (q : Square) (v : Fibre) :
    mixedStageCompatibleCoreSpatialCentreFrame G axes u T q (Jmodel v) =
      (J₀).toEndomorphism (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) := by
  let R := fun d : D ↦ sphereHeightRotation (axes d) (q.2 : ℝ)
  let H := TiltedTorus.productRotation R
  have hp : H (U q) = u.map q := mixedStageCompatibleCoreSpatialCentrePoint_eq G axes u q
  have hc := ((SmoothAlmostComplexStructure.eq_pullback_iff H J₀).1
    (TiltedTorus.pullback_productRotation_J₀ R).symm) (U q) (T.tangentFromModel q v)
  calc
    (show Fibre from mixedStageCompatibleCoreSpatialCentreFrame G axes u T q (Jmodel v)) =
        (mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q (Jmodel v)) : Fibre) :=
      mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q (Jmodel v)
    _ = mfderiv Iₛ Iₛ H (U q) ((J₀).toEndomorphism (U q) (T.tangentFromModel q v)) :=
      congrArg (mfderiv Iₛ Iₛ H (U q)) (T.tangentFromModel_intertwines q v)
    _ = (J₀).toEndomorphism (H (U q)) (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) := hc
    _ = (J₀).toEndomorphism (u.map q) (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) :=
      congrArg (fun y : P ↦
        ((J₀).toEndomorphism y (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) : Fibre)) hp
    _ = (J₀).toEndomorphism (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v) :=
      congrArg (fun a : Fibre ↦ (J₀).toEndomorphism (u.map q) a)
        (mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q v).symm

end JainFirst.Pairwise
