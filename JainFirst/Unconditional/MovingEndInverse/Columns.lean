module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.ObservationSupport
public import JainFirst.Unconditional.MovingEndInverse.State
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Transport the same parameter column to the original weighted target gauge. -/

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

local instance breakingColumnsLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingColumnsFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingColumnsProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingColumnsJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (M := CobordismFixedBoundaryAmbient (D → UnitSphere)) δ planes)

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)


open JainFirst.Native.Slice.Block

theorem EndEquation.observation :
    ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c E.tube 0 (fun σ ↦ E.sectionMap (0,σ)) := by
  refine ⟨E.tube.zero_mem_region,?_,?_⟩
  · have hs : DifferentiableAt ℝ E.sectionMap (0,0) :=
      (E.smooth.contDiffAt ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds
        ⟨E.tube.zero_mem_region,mem_univ _⟩)).differentiableAt (by simp)
    exact hs.comp (0 : ℝ) (differentiableAt_const _ |>.prodMk differentiableAt_id)
  · filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 from
      ⟨by norm_num,by norm_num⟩)] with σ hσ
    exact E.residual 0 E.tube.zero_mem_core σ hσ

theorem EndEquation.column_support {r : ℝ} (hr : |T₀|+2 ≤ r/2) (k : ℝ) :
    let T := stripWeightTargetGauge (V := Fibre) δ 4
    let l := fderiv ℝ (fun σ : ℝ ↦ E.sectionMap (0,σ)) 0
    ∀ᵐ z ∂ν, r/2 < |z.1| → (T.toContinuousLinearMap.comp l) k z = 0 := by
  let l := fderiv ℝ (fun σ : ℝ ↦ E.sectionMap (0,σ)) 0
  have H := EndEquation.observation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
  have hh := ParameterObservation.support W forward T₀ δ Kplus Kminus bplus bminus c E.tube 0 _ H k
  filter_upwards [stripWeightTargetGauge_ae δ 4 (l k),hh] with z hz ht he
  change stripWeightTargetGauge δ 4 (l k) z = _
  rw [hz,show l k z = 0 from ht (hr.trans_lt he),smul_zero]

theorem EndEquation.column_match
    (b : StripW1p δ planes 4) (f : ℝ → Y)
    (F : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c S b f)
    (m : Point → Fibre →L[ℝ] Fibre)
    (he : ∀ z ∈ openStrip, |z.1| ≤ |T₀|+2 →
      stripMap (S.map b) =ᶠ[𝓝 z] stripMap P)
    (hm : ∀ z ∈ openStrip, |z.1| ≤ |T₀|+2 → ∀ v : Fibre, (S.frame b z : Fibre ≃L[ℝ] Fibre) v =
      m z ((E.tube.frame 0 z : Fibre ≃L[ℝ] Fibre) v)) (k : ℝ) :
    let T := stripWeightTargetGauge (V := Fibre) δ 4
    let l := fderiv ℝ (fun σ : ℝ ↦ E.sectionMap (0,σ)) 0
    ∀ᵐ z ∂ν, m z ((T.toContinuousLinearMap.comp l) k z) =
      (T.toContinuousLinearMap.comp (fderiv ℝ f 0)) k z := by
  let l := fderiv ℝ (fun σ : ℝ ↦ E.sectionMap (0,σ)) 0
  have H := EndEquation.observation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
  have hh := ParameterObservation.transfer W forward T₀ δ Kplus Kminus bplus bminus c S E.tube b f F 0 _ H m
    (by rw [E.centre]; exact he) hm k
  filter_upwards [stripWeightTargetGauge_ae δ 4 (l k),
    stripWeightTargetGauge_ae δ 4 (fderiv ℝ f 0 k),hh] with z hl hf ht
  change m z (stripWeightTargetGauge δ 4 (l k) z) = stripWeightTargetGauge δ 4 (fderiv ℝ f 0 k) z
  rw [hl,hf,map_smul,ht]

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
