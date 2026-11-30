module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all TauCeti.Geometry.Symplectic.Lagrangian.Manifold
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

/-!
# The fixed form of the true graph strip frame

The moving fibre derivative at zero consists of genuine product rotations.
It transports the one symplectic form at the midpoint to the actual form
at every strip point. In particular the true native edge planes are
Lagrangian for that fixed form.
-/

public noncomputable section

open Function Manifold Matrix Metric Module NormedSpace Set TauCeti WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)

section Product

variable {D : Type} [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D

theorem productRotation_eval₂ (R : D → SO₃) (x : P) (v w : TangentSpace Iₛ x) :
    (σ).eval₂ (TiltedTorus.productRotation R x)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x v)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) x w) = (σ).eval₂ x v w := by
  rw [← SmoothForm.eval₂_mpullback, TiltedTorus.mpullback_productRotation_form]
  exact (TiltedTorus.productRotation R).contMDiff

namespace StripProductTransport

/-- The one symplectic form in the fixed model of the global rotation
frame. Its entire dependence on the strip is through its fixed midpoint. -/
def modelSymplecticForm (strip : C(Square, P)) : SymplecticForm Fibre :=
  let p := strip (stripTransportMidpoint, stripTransportMidpoint)
  let form₀ := (sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt p
  form₀.transport (tangentSpaceCastModel Iₛ p).toLinearEquiv

/-- The literal product transport preserves the actual form. -/
theorem tangentFromModel_eval₂ (u : C(Square, P)) (T : StripProductTransport u)
    (q : Square) (v w : Fibre) :
    (σ).eval₂ (u q) (T.tangentFromModel q v) (T.tangentFromModel q w) =
      modelSymplecticForm u v w := by
  let base := u (stripTransportMidpoint, stripTransportMidpoint)
  let R := TiltedTorus.productRotation (T.rotations q)
  let e := (tangentSpaceCastModel Iₛ base).symm
  let a : Fibre := mfderiv Iₛ Iₛ R base (e v)
  let b : Fibre := mfderiv Iₛ Iₛ R base (e w)
  rw [modelSymplecticForm, SymplecticForm.transport_apply, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    T.tangentFromModel_apply, T.tangentFromModel_apply]
  change (σ).eval₂ (u q) a b = (σ).eval₂ base (e v) (e w)
  exact (congrArg (fun x : P ↦ (σ).eval₂ x a b) (T.rotation_base_eq q)).symm.trans
    (productRotation_eval₂ (T.rotations q) base (e v) (e w))

end StripProductTransport

end Product

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D

variable (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "A" => roundGraphHeightPairData G φ X Y
local notation "Ω" => StripProductTransport.modelSymplecticForm U
local notation "B" k => NativeInterface.V2.graphBranes G φ (V2.decoration k)
local notation "R⁺" q => fun d : D ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) ((q : Square).2 : ℝ)

/-- The actual native inverse frame at the centre of the compact fibre. -/
def roundGraphSpatialCentreFrame (q : Square) : Fibre ≃L[ℝ] TangentSpace Iₛ (u.map q) :=
  (T.tangentFromModel q).trans
    (((TiltedTorus.productRotation (R⁺ q)).mfderivToContinuousLinearEquiv (by simp) (U q)).trans
      (tangentSpaceCast Iₛ _ (u.map q)))

theorem roundGraphSpatialCentreFrame_apply (q : Square) (v : Fibre) :
    (show Fibre from roundGraphSpatialCentreFrame G φ u T q v) =
      (show Fibre from mfderiv Iₛ Iₛ (TiltedTorus.productRotation (R⁺ q)) (U q) (T.tangentFromModel q v)) := by
  rw [roundGraphSpatialCentreFrame, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

private theorem roundGraphSpatialCentrePoint_eq (q : Square) :
    TiltedTorus.productRotation (R⁺ q) (U q) = u.map q := by
  have h := heightGraphStripStraightenedMap_forward G X Y φ u q
  rw [chordFlow_eq_productRotation_of_height A _ (roundGraphHeightPairData_vectorField G φ X Y),
    sub_zero] at h
  exact h

/-- True centre frames preserve the actual product symplectic form on
the whole compactification. -/
theorem roundGraphSpatialCentreFrame_eval₂ (q : Square) (v w : Fibre) :
    (σ).eval₂ (u.map q) (roundGraphSpatialCentreFrame G φ u T q v)
        (roundGraphSpatialCentreFrame G φ u T q w) = Ω v w := by
  let H := TiltedTorus.productRotation (R⁺ q)
  let a : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)
  let b : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q w)
  have h₁ := roundGraphSpatialCentreFrame_apply G φ u T q v
  have h₂ := roundGraphSpatialCentreFrame_apply G φ u T q w
  let g (y : P) (v w : Fibre) := (σ).eval₂ y v w
  change g (u.map q) (roundGraphSpatialCentreFrame G φ u T q v)
    (roundGraphSpatialCentreFrame G φ u T q w) = Ω v w
  calc
    _ = g (u.map q) a b := congrArg₂ (g (u.map q)) h₁ h₂
    _ = g (H (U q)) a b := congrArg (fun y ↦ g y a b) (roundGraphSpatialCentrePoint_eq G φ u q).symm
    _ = (σ).eval₂ (U q) (T.tangentFromModel q v) (T.tangentFromModel q w) :=
      productRotation_eval₂ (R⁺ q) (U q) _ _
    _ = Ω v w := StripProductTransport.tangentFromModel_eval₂ U T q v w

/-- The actual vertical derivative at zero is the same exact simultaneous
rotation frame, read by the ambient differential. -/
theorem roundGraphSpatialVertical_eq_centreFrame (q : Square) (v : Fibre) :
    fiberDerivative (roundGraphSpatialAmbient G φ u) (roundGraphSpatialFeatures G φ u T q, 0) v =
      mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (u.map q)
        (roundGraphSpatialCentreFrame G φ u T q v) := by
  funext d
  apply ofLp_injective (p := 2)
  rw [sphereProductInclusion_mfderiv_apply, roundGraphSpatialFiberDerivative_zero]
  let H := TiltedTorus.productRotation (R⁺ q)
  let w : Fibre := mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)
  have hw := roundGraphSpatialCentreFrame_apply G φ u T q v
  change _ = dartRawTangent (u.map q) (roundGraphSpatialCentreFrame G φ u T q v) d
  let g (y : P) (w : Fibre) := dartRawTangent y w d
  calc
    _ = g (H (U q)) w := by
      rw [show g (H (U q)) w = _ from dartRawTangent_productRotation (R⁺ q) (U q)
        (T.tangentFromModel q v) d]
      congr 1
      change _ = exp ((q.2 : ℝ) • (soThreeEquiv ℝ (ofLp (roundGraphHeightAxes G φ X Y d)) : Matrix (Fin 3) (Fin 3) ℝ))
      rw [coe_soThreeEquiv]
    _ = g (u.map q) w := congrArg (fun y ↦ g y w) (roundGraphSpatialCentrePoint_eq G φ u q)
    _ = _ := congrArg (g (u.map q)) hw.symm

private theorem roundGraphSpatialEdgeFrame_eval₂ (side : Bool) (s : ℝ) (v w : Fibre) :
    (σ).eval₂ (roundGraphSpatialEdgePoint G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s v)
      (roundGraphSpatialEdgeFrame G φ u T side s w) = Ω v w := by
  cases side
  · exact StripProductTransport.tangentFromModel_eval₂ U T (stripParameter s, chordStart) v w
  · let q : Square := (stripParameter s, chordFinish)
    let R := graphHeightUpperRotation G φ X Y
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

/-- Both actual moving graph trace planes are Lagrangian for the one
fixed symplectic form in the simultaneous rotation frame. -/
theorem roundGraphSpatialPlanes_isLagrangian (side : Bool) (s : ℝ) :
    (Ω).IsLagrangian (roundGraphSpatialPlanes G φ u T side s) := by
  let k := if side then Y else X
  let L := B k
  let y := roundGraphSpatialEdgePoint G φ u side s
  let e := roundGraphSpatialEdgeFrame G φ u T side s
  let Q := roundGraphSpatialPlanes G φ u T side s
  have hL := (graphBranes_valid G φ (V2.decoration k)).2.1
  obtain ⟨p, hp⟩ := roundGraphSpatialEdgePoint_support G φ u side s
  have hP (v : Fibre) (hv : v ∈ Q) : e v ∈ L.tangent p :=
    (tangentAt_iff_mem_tangent L hL.isEmbedding.injective p hp (e v)).1
      ((roundGraphSpatialPlanes_mem G φ u T side s v).1 hv)
  have hIso : (Ω).IsIsotropic Q := by
    apply SymplecticForm.isIsotropic_iff.2
    intro v hv w hw
    rw [← roundGraphSpatialEdgeFrame_eval₂ G φ u T side s v w]
    have h0 := SymplecticForm.isIsotropic_iff.1
      (hL.isLagrangianMap p).isIsotropic (e v) (hP v hv) (e w) (hP w hw)
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at h0
    change (σ).eval₂ y (e v) (e w) = 0
    exact (congrArg (fun x : P ↦ (σ).eval₂ x (show Fibre from e v) (show Fibre from e w)) hp).symm.trans h0
  apply hIso.isLagrangian_of_finrank
  rw [roundGraphSpatialPlanes_finrank]
  exact graphBranes_half_dimension G φ (V2.decoration k)

end JainFirst.Floer.V4
