module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingCompositionInverse.Differential
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The continuation gauge carries the physical base frame to a vertical isomorphism at every fixed feature. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance fixedVerticalLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (Point × (ℝ × Base))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck

theorem fixed_actual_vertical (A : FixedCoefficients incl Feature)
    (fr : ∀ f, A.frameFeature f = f.2.2)
    (b₀ : Base × Fibre → Ambient) (hB : ContDiff ℝ ∞ b₀)
    (hread : A.readout = continuationPhysicalReadout W b₀)
    (hzero : ∀ f ∈ A.featureSet, b₀ (f.2.2,0) = f.2.2.2.1 ∧
      (fderiv ℝ b₀ (f.2.2,0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) = f.2.2.2.2) :
    vertical A := by
  intro f hf
  obtain ⟨x,hx,e,he⟩ := A.featureSet_actual f hf
  rw [fr f] at hx he
  let τ := f.2.1
  let m := planarGaugeDiffeomorph (D := D) W τ
  let mA : Ambient → Ambient := planarGaugeAmbientMotion W τ
  let b₁ := f.2.2
  have hb : b₀ (b₁,0) = incl x := (hzero f hf).1.trans hx.symm
  let U := m.mfderivToContinuousLinearEquiv (by simp) x
  refine ⟨m x,?_,e.trans U,?_⟩
  · rw [hread]
    change planarGaugeAmbientMotion W τ (b₀ (b₁,0)) = _
    rw [hb,planarGaugeAmbientMotion_inclusion]
    rfl
  have hA : ContDiff ℝ ∞ mA :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hc : chartFibreFDeriv A.readout f 0 =
      (fderiv ℝ mA (incl x)).comp b₁.2.2 := by
    have hh := hasFDerivAt_fiberDerivative b₀ (hB.differentiable (by simp) (b₁,0))
    have hg := (hA.differentiable (by simp) (b₀ (b₁,0))).hasFDerivAt.comp (0 : Fibre) hh
    rw [hread]
    have hr : chartFibreFDeriv (continuationPhysicalReadout W b₀) f 0 =
        (fderiv ℝ mA (b₀ (b₁,0))).comp (fiberDerivative b₀ (b₁,0)) := hg.fderiv
    rw [hb] at hr
    exact hr.trans (congrArg ((fderiv ℝ mA (incl x)).comp) (hzero f hf).2)
  have hma : MDifferentiableAt 𝓘(ℝ, Ambient) 𝓘(ℝ, Ambient) mA (incl x) :=
    (hA.differentiable (by simp) _).mdifferentiableAt
  have hm : MDifferentiableAt I I (m : Target → Target) x :=
    m.contMDiff.mdifferentiableAt (by simp)
  have hi := (incl).contMDiff.mdifferentiableAt (by simp) (x := x)
  have hi' := (incl).contMDiff.mdifferentiableAt (by simp) (x := m x)
  have hComp : mA ∘ (incl : Target → Ambient) = (incl : Target → Ambient) ∘ m :=
    funext fun p ↦ planarGaugeAmbientMotion_inclusion W τ p
  intro v
  have hLeft := mfderiv_comp_apply x hma hi (e v)
  have hRight := mfderiv_comp_apply x hi' hm (e v)
  rw [hComp, mfderiv_eq_fderiv] at hLeft
  rw [hc,ContinuousLinearMap.comp_apply, show b₁.2.2 v = _ from he v]
  refine (hLeft.symm.trans hRight).trans ?_
  exact congrArg (mfderiv I 𝓘(ℝ,Ambient) incl (m x))
    (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe m (by simp) (x := x)) (e v)).symm

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
