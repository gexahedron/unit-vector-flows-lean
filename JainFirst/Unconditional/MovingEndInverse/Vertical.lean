module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingCompositionInverse.Differential
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The actual vertical derivative of the moving tube is an isomorphism to a physical tangent space. -/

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

local instance breakingVerticalLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance breakingVerticalFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingVerticalProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance breakingVerticalJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)


open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue

theorem EndCoefficients.actual_vertical (f : Feature) (hf : f ∈ C.fixed.featureSet) :
    ∃ x : Target, C.fixed.readout (f,0) = incl x ∧
      ∃ e : Fibre ≃L[ℝ] TangentSpace I x, ∀ v, chartFibreFDeriv C.fixed.readout f 0 v =
        mfderiv I 𝓘(ℝ,Ambient) incl x (e v) := by
  rw [C.set_eq] at hf
  obtain ⟨x,hx,e,he⟩ := B.actual f.2 hf.2
  let τ := relativeFiniteClock forward 0 (T₀,endClock f)
  let m := planarGaugeDiffeomorph (D := D) W τ
  let mA : Ambient → Ambient := planarGaugeAmbientMotion W τ
  let b₀ := B.readout
  let b₁ := f.2
  have hb : b₀ (b₁,0) = incl x := (B.at_zero _ hf.2).2.trans hx.symm
  let U := m.mfderivToContinuousLinearEquiv (by simp) x
  refine ⟨m x,?_,e.trans U,?_⟩
  · rw [C.read]
    change planarGaugeAmbientMotion W τ (b₀ (b₁,0)) = _
    rw [hb,planarGaugeAmbientMotion_inclusion]
    rfl
  have hA : ContDiff ℝ ∞ mA :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hc : chartFibreFDeriv C.fixed.readout f 0 =
      (fderiv ℝ mA (incl x)).comp b₁.2.2 := by
    have hh := hasFDerivAt_fiberDerivative b₀ (B.smooth.differentiable (by simp) (b₁,0))
    have hg := (hA.differentiable (by simp) (b₀ (b₁,0))).hasFDerivAt.comp (0 : Fibre) hh
    rw [C.read]
    have hr : chartFibreFDeriv (endReadout W forward T₀ b₀) f 0 =
        (fderiv ℝ mA (b₀ (b₁,0))).comp (fiberDerivative b₀ (b₁,0)) := hg.fderiv
    rw [hb] at hr
    exact hr.trans (congrArg ((fderiv ℝ mA (incl x)).comp) (B.at_zero _ hf.2).1)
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
