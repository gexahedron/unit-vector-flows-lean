module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Actual tangent frames of the retained moving readout

The physical readout is obtained by the original planar gauge motion. Its
centre and vertical differential remain the centre and a genuine native
tangent frame after that motion. This uses the actual gauge diffeomorphism;
no identity of nonlinear tubes is inferred from agreement of first jets.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ((ℝ × ℝ) × (ℝ × Base))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW)

/-- Differentiating the exact ambient inclusion identity transports the
original native tangent map through the same gauge diffeomorphism. -/
theorem planarGaugeAmbientMotion_native_tangent (r : ℝ) (x : Target) :
    (fderiv ℝ (planarGaugeAmbientMotion W r) (incl x)).comp
        (mfderiv IM 𝓘(ℝ, Amb) incl x) =
      (mfderiv IM 𝓘(ℝ, Amb) incl (planarGaugeMotion W r x)).comp
        (mfderiv IM IM (planarGaugeDiffeomorph W r) x) := by
  let d := planarGaugeDiffeomorph (D := D) W r
  let m : Amb → Amb := planarGaugeAmbientMotion W r
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have heq : m ∘ incl = incl ∘ d := by
    funext y
    exact planarGaugeAmbientMotion_inclusion W r y
  have hd := mfderiv_congr (I := IM) (I' := 𝓘(ℝ, Amb)) (x := x) heq
  rw [mfderiv_comp x (hm.contMDiff.mdifferentiableAt (by simp))
      ((incl).contMDiff.mdifferentiableAt (by simp)),
    mfderiv_comp x ((incl).contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hd
  exact hd

/-- A genuine base centre and tangent frame give a genuine physical centre
and tangent frame for the complete retained moving readout. -/
theorem continuationPhysicalReadout_actual_frame
    (readout : Base × Fibre → Amb) (hreadout : ContDiff ℝ ∞ readout)
    (f : Feature) (x : Target)
    (hc : readout (f.2.2, 0) = incl x)
    (e : Fibre ≃L[ℝ] TangentSpace IM x)
    (he : fiberDerivative readout (f.2.2, 0) =
      (mfderiv IM 𝓘(ℝ, Amb) incl x).comp e.toContinuousLinearMap) :
    ∃ y : Target, continuationPhysicalReadout W readout (f, 0) = incl y ∧
      ∃ e' : Fibre ≃L[ℝ] TangentSpace IM y,
        fiberDerivative (continuationPhysicalReadout W readout) (f, 0) =
          (mfderiv IM 𝓘(ℝ, Amb) incl y).comp e'.toContinuousLinearMap := by
  let d := planarGaugeDiffeomorph (D := D) W f.2.1
  let de := d.mfderivToContinuousLinearEquiv (by simp) x
  refine ⟨d x, ?_, e.trans de, ?_⟩
  · change planarGaugeAmbientMotion W f.2.1 (readout (f.2.2, 0)) = incl (d x)
    rw [hc]
    exact planarGaugeAmbientMotion_inclusion W f.2.1 x
  · have hv := vertical_continuationPhysicalReadout W readout hreadout f
    change fiberDerivative (continuationPhysicalReadout W readout) (f, 0) = _ at hv
    rw [hv, hc, he, ← ContinuousLinearMap.comp_assoc,
      planarGaugeAmbientMotion_native_tangent W f.2.1 x, ContinuousLinearMap.comp_assoc]
    have hde := Diffeomorph.mfderivToContinuousLinearEquiv_coe d (by simp) (x := x)
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv IM 𝓘(ℝ, Amb) incl (d x)
      (mfderiv IM IM d x (e v)) =
      mfderiv IM 𝓘(ℝ, Amb) incl (d x) (de (e v))
    apply congrArg (mfderiv IM 𝓘(ℝ, Amb) incl (d x))
    exact (DFunLike.congr_fun hde (e v)).symm

/-- The retained moving coefficients carry the required actual physical
centre and tangent data, through their original base readout and gauge. -/
theorem moving_actualReadout_of_fixedCoefficients
    (A : FixedCoefficients incl Feature)
    (readout : Base × Fibre → Amb) (hreadout : ContDiff ℝ ∞ readout)
    (hread : A.readout = continuationPhysicalReadout W readout)
    (hframe : ∀ f, A.frameFeature f = f.2.2)
    (hcentre : ∀ f ∈ A.featureSet, readout (f.2.2, 0) = f.2.2.2.1 ∧
      (fderiv ℝ readout (f.2.2, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) =
        f.2.2.2.2) :
    ∀ f ∈ A.featureSet, ∃ y : Target, A.readout (f, 0) = incl y ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace IM y,
        fiberDerivative A.readout (f, 0) =
          (mfderiv IM 𝓘(ℝ, Amb) incl y).comp e.toContinuousLinearMap := by
  intro f hf
  obtain ⟨x, hx, e, he⟩ := A.featureSet_actual f hf
  rw [hframe f] at hx he
  have hc : readout (f.2.2, 0) = incl x := (hcentre f hf).1.trans hx.symm
  have hd : fiberDerivative readout (f.2.2, 0) =
      (mfderiv IM 𝓘(ℝ, Amb) incl x).comp e.toContinuousLinearMap := by
    change (fderiv ℝ readout (f.2.2, 0)).comp
      (ContinuousLinearMap.inr ℝ Base Fibre) = _
    rw [(hcentre f hf).2]
    exact ContinuousLinearMap.ext he
  rw [hread]
  exact continuationPhysicalReadout_actual_frame W readout hreadout f x hc e hd

end JainFirst.Unconditional.ContinuationNearbyCoordinates
