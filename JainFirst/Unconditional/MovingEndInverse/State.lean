module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingEndInverse.Separate
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHJointSection
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Identify the state part of the joint derivative without changing the state completion. -/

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

local instance breakingStateLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingStateFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingStateProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingStateJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (C : EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B)
  (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)


open JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.MovingEndInverse

theorem EndEquation.reference_residual (x : StripW1p δ E.planes 4) (hx : x ∈ E.tube.core) :
    (E.sectionMap (x,0) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      E.tube.frame x z (continuationNativeResidual (Datum T₀) (E.tube.map x) z) := by
  have h := E.residual x hx 0 (by constructor <;> norm_num)
  rw [add_zero] at h
  filter_upwards [h,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z he hz
  have hF := finiteH_relativeMovingTube_frame_reference W forward E.tube T₀
    (E.tube.core_subset_region hx) (Ioo_subset_Icc_self hz)
  rw [relativeMovingTube_map_reference,hF] at he
  exact he

theorem EndEquation.original_joint {r : ℝ} (hr : 0 < r) (hrle : r ≤ E.tube.radius)
    (Ψ : StripW1p δ E.planes 4 → Y)
    (hs : ContDiffOn ℝ ∞ Ψ (E.tube.shrink r hr hrle).region)
    (hres : ∀ x ∈ (E.tube.shrink r hr hrle).core, (Ψ x : Point → Fibre) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • (E.tube.shrink r hr hrle).frame x z
        (continuationNativeResidual (Datum T₀) ((E.tube.shrink r hr hrle).map x) z)) :
    fderiv ℝ E.sectionMap 0 =
      (fderiv ℝ Ψ 0).coprod (fderiv ℝ (fun t : ℝ ↦ E.sectionMap (0,t)) 0) := by
  let S := E.tube.shrink r hr hrle
  let g := fun x ↦ E.sectionMap (x,0)
  have he : EqOn g Ψ S.core := by
    intro x hx
    have hu := S.core_subset_region hx
    have hx' := (E.tube.shrink_core_iff r hr hrle hu).mp hx
    apply Lp.ext
    filter_upwards [EndEquation.reference_residual W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E x hx',hres x hx,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hq hf hz
    rw [E.tube.shrink_map r hr hrle hu,
      E.tube.shrink_frame r hr hrle hu (Ioo_subset_Icc_self hz)] at hf
    exact hq.trans hf.symm
  have hCont : ContinuousOn g S.region :=
    E.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨E.tube.shrink_region_subset r hr hrle hx, mem_univ _⟩)
  have hEq : EqOn g Ψ S.region := he.of_subset_closure hCont hs.continuousOn
    S.core_subset_region S.region_subset_closure_core
  have hNear : g =ᶠ[𝓝 0] Ψ := by
    filter_upwards [S.region_isOpen.mem_nhds S.zero_mem_region] with x hx
    exact hEq hx
  have hD : DifferentiableAt ℝ E.sectionMap 0 :=
    (E.smooth.contDiffAt ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds
      ⟨E.tube.zero_mem_region,mem_univ _⟩)).differentiableAt (by simp)
  exact (joint_derivative E.sectionMap hD).trans
    (congrArg (fun L : StripW1p δ E.planes 4 →L[ℝ] Y ↦ L.coprod _) hNear.fderiv_eq)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
