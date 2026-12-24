module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.Strip

/-! Untwisting the original mixed-stage tube gives the actual straightened
rotation frame. Its coordinate-tube derivative is exactly the finite end-frame
transition, not a separately specified matrix. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
variable {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))}
  (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
local notation "Straight" => u.straightened axes
local notation "Q" z:max => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "J₀" => potentialProductStructure D

variable {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hK : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)

include hK in
/-- The literal inverse native tube frame at zero is the exact physical
centre frame used for Hamiltonian untwisting and end transport. -/
theorem mixedStageCompatibleCoreSpatialTube_frame_symm_zero (w : Point) :
    (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm =
      (mixedStageCompatibleCoreSpatialCentreFrame G axes u T (stripParameter w.1, chordParameter w.2)).trans
        (tangentSpaceCast Iₛ (u.map (stripParameter w.1, chordParameter w.2)) (S.tube (w, 0))) := by
  let q := (stripParameter w.1, chordParameter w.2)
  let e := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  have hpt : S.tube (w, 0) = u.map q := by
    rw [← S.compactTube_pullback, hK, mixedStageCompatibleCoreSpatialCompactTube_zero]
  let L (p : P) : Fibre →L[ℝ] (D → Vec3) :=
    mfderiv Iₛ 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) p
  have hn (v : Fibre) : ‖L (u.map q) v‖ = ‖v‖ :=
    norm_mvfderiv_sphereProductInclusion D (u.map q) v
  have hinj := (AddMonoidHomClass.isometry_of_norm (L (u.map q)) hn).injective
  apply ContinuousLinearEquiv.ext
  funext v
  apply hinj
  have hv := mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes u T S hK w 0 (mem_ball_self S.radius_pos) v
  have hc := mixedStageCompatibleCoreSpatialVertical_eq_centreFrame G φ axes u T q v
  change L (u.map q) (e.symm v) =
    L (u.map q) (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q v)
  calc
    _ = L (S.tube (w, 0)) (e.symm v) := congrArg (fun p : P ↦ L p (e.symm v)) hpt.symm
    _ = _ := hv.symm.trans hc

include hH hK in
/-- The actual centre and its inverse tube frame after untwisting are,
respectively, the true spatial strip point and the checked rotation frame. -/
theorem mixedStageCompatibleCore_undoHamiltonian_centre_frame
    {z : Point} (hz : z ∈ closedStrip) :
    let q : Square := (stripParameter z.1, chordParameter z.2)
    let U := S.undoHamiltonian A hω
    U.tube (z, 0) = Straight q ∧
      ∀ a : Fibre, @Eq Fibre ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a)
        (T.tangentFromModel q a) := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  let U := S.undoHamiltonian A hω
  have ht : (q.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hP : S.tube (z, 0) = u.map q := by
    have h := (S.compactTube_pullback z (0 : Fibre)).symm
    change S.tube (z, 0) = S.compactTube (q, 0) at h
    rw [h, hK, mixedStageCompatibleCoreSpatialCompactTube_zero G φ axes u T]
  have hU : U.tube (z, 0) = Straight q := by
    calc
      _ = chordFlow A z.2 0 (S.tube (z, 0)) := S.undoHamiltonian_tube A hω hz 0
      _ = chordFlow (mixedStageRoundData axes) (q.2 : ℝ) 0 (u.map q) := by
        rw [hP, ← ht, mixedStageCompatibleCore_chordFlow_eq axes hH]
      _ = _ := (u.straightened_apply axes q).symm
  refine ⟨hU, fun a ↦ ?_⟩
  let e : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport A hω
    (U.tube (z, 0)) (q.2 : ℝ)
  have hF : @Eq Fibre ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm a)
      (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q a) := by
    have h := DFunLike.congr_fun (mixedStageCompatibleCoreSpatialTube_frame_symm_zero G φ axes u T S hK z) a
    rw [ContinuousLinearEquiv.trans_apply] at h
    exact h.trans (eq_of_heq (heq_tangentSpaceCast hP.symm (mixedStageCompatibleCoreSpatialCentreFrame G axes u T q a)))
  have hFe : e ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a) =
      mixedStageCompatibleCoreSpatialCentreFrame G axes u T q a := by
    change e (e.symm ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm a)) = _
    exact (e.apply_symm_apply _).trans hF
  have hFlow' : chordFlow A 0 (q.2 : ℝ) = TiltedTorus.productRotation
      (fun d : D ↦ sphereHeightRotation (axes d) (q.2 : ℝ)) := by
    rw [chordFlow_eq_productRotation_of_height A axes
      (mixedStageCompatibleCore_chordVectorField axes hH), sub_zero]
  have hF' : e (T.tangentFromModel q a) = mixedStageCompatibleCoreSpatialCentreFrame G axes u T q a := by
    have h := chordFlowTangentTransport_apply A hω (U.tube (z, 0)) (q.2 : ℝ)
      (@id Fibre (T.tangentFromModel q a))
    change e (T.tangentFromModel q a) =
      (mfderiv Iₛ Iₛ (chordFlow A 0 (q.2 : ℝ)) (U.tube (z, 0)) (@id Fibre (T.tangentFromModel q a)) : Fibre) at h
    erw [hU, hFlow'] at h
    exact h.trans (mixedStageCompatibleCoreSpatialCentreFrame_apply G axes u T q a).symm
  exact e.injective (hFe.trans hF'.symm)

include hH hK in
/-- The normalized chart Jacobian is the same coefficient as the actual
finite physical frame on every open-strip point in the chart. -/
theorem mixedStageCompatibleCore_chartFibreFDeriv_undoHamiltonian_eq
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
    {z : Point} (hz : z ∈ openStrip)
    (hψ : Straight (stripParameter z.1, chordParameter z.2) ∈ ψ.source) :
    let U := S.undoHamiltonian A hω
    chartFibreFDeriv (U.coordinateTube ψ) z 0 =
      mixedStageCompatibleCoreRotationChartTransition G axes u ψ
        (mixedStageCompatibleCoreRotationChartParameter G axes u T (stripParameter z.1, chordParameter z.2)) := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  let U := S.undoHamiltonian A hω
  obtain ⟨hU, hF⟩ := mixedStageCompatibleCore_undoHamiltonian_centre_frame G φ axes u T hH S hK (Ioo_subset_Icc_self hz)
  have hψ₀ : U.tube (z, 0) ∈ ψ.source := hU.symm ▸ hψ
  have hD := U.chartFibreFDeriv_coordinateTube_eq ψ hz (mem_ball_self U.radius_pos) hψ₀
  apply ContinuousLinearMap.ext
  intro a
  have h := DFunLike.congr_fun hD a
  -- Compare both frames on the common model fibre, then evaluate at the same vector.
  let L : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ (U.tube (z, 0)) hψ₀
  let R : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ (Straight q) hψ
  have hLR : L = R := partialChartFrame_eq_of_eq ψ hψ₀ hψ hU
  change chartFibreFDeriv (U.coordinateTube ψ) z 0 a =
    L ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm a) at h
  rw [hF a, hLR] at h
  exact h.trans (mixedStageCompatibleCoreRotationChartTransition_eq G axes u T ψ q hψ a).symm

end JainFirst.Pairwise
