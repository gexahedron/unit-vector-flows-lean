module

public import JainFirst.Unconditional.MovingEndCoverage.Extend
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue

public import JainFirst.Unconditional.MovingEndCoverage.Symbol
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndFrames.Selected
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! A radius and constants for the joint equation are fixed before the trace spaces or the gluing length are chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance coverageBoundsLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageBoundsFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageBoundsProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageBoundsJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



set_option quotPrecheck false
local notation "Coeffs" B:max => EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B
local notation "readParam" B:max => (fun p : Param × (Feature × Fibre) ↦
  endPhysical W forward T₀ B (p.1.1,p.2))
local notation "pt" x:max => (((T₀+(x).2.2,c),(x).1,(x).2.1) : Param × (Jet × Fibre))
local notation "GP" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointPrincipal (readParam B) endClock Pjet (pt x))
local notation "GF" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointZeroth (readParam B) endClock Pjet Fjet (pt x))
local notation "backs" B:max => ((range (EndBounds.clock B) ×ˢ (EndBounds.frameSet B)) ×ˢ
  closedBall (0 : Point →L[ℝ] Feature) (EndBounds.jetBound B))
variable (B : EndBounds (D := D))

local notation "cut" => (|T₀|+2)
theorem joint_control (hform : form.IsNondegenerate) (hδ : 0 ≤ δ) :
    ∃ r > (0 : ℝ), r < B.radius ∧ r ≤ 1 ∧ ∃ C > (0 : ℝ), ∃ k ≥ (0 : ℝ),
      ∀ {P : C(Square,Target)} (E : Equation B P),
        Control E.sectionMap (localizedJet δ cut E.planes)
          (EndEquation.atPoint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
          (EndEquation.symbolAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E) r C k := by
  obtain ⟨U,t,hU,hKU,ht,ht',hDom,hG,hF⟩ :=
    increment_coefficients W forward T₀ Kplus Kminus bplus bminus c B hform
  have hc : IsCompact (backs B) :=
    ((isCompact_range B.clock.continuous).prod B.compact).prod (isCompact_closedBall _ _)
  obtain ⟨k,hk,hLip⟩ := jointFactor_lipschitz (GP B) (GF B) hc hU hKU ht hG hF
  obtain ⟨a,ha,ha'⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Fibre) («I» := I) (M := Target) δ hδ
  let r := min (t/2) 1
  let C := max ‖jointJet (E := Fibre) δ cut‖ (max a 1)
  have hr : 0 < r := lt_min (half_pos ht) zero_lt_one
  have hr' : r ≤ t/2 := min_le_left _ _
  have hr₁ : r ≤ 1 := min_le_right _ _
  have hrt := hr'.trans_lt (half_lt_self ht)
  have hCa : a ≤ C := (le_max_left a 1).trans (le_max_right _ _)
  have hC₁ : 1 ≤ C := (le_max_right a 1).trans (le_max_right _ _)
  have hC := ha.trans_le hCa
  refine ⟨r,hr,hrt.trans_le ht',hr₁,C,hC,k,hk,?_⟩
  intro P E
  let G := EndEquation.symbolAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
  have hl : ∀ᵐ z ∂ν, ∀ u ∈ ball (0 : Fibre × ℝ) r, ∀ v ∈ ball 0 r,
      ‖G z u - G z v‖ ≤ k * ‖u - v‖ := by
    filter_upwards [full_measure_strip] with z hz u hu v hv
    have hm (w : Fibre × ℝ) (hw : w ∈ ball 0 r) : mask cut z w ∈ ball 0 (t/2) :=
      mem_ball_zero_iff.mpr (((mask_norm cut z w).trans_lt (mem_ball_zero_iff.mp hw)).trans_le hr')
    exact (hLip _ (EndEquation.increment_background W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E z
      (Ioo_subset_Icc_self hz)) _ (hm u hu) _ (hm v hv)).trans
        (mul_le_mul_of_nonneg_left (mask_sub cut z u v) hk)
  refine ⟨?_,(localizedJet_norm δ cut E.planes).trans (le_max_left _ _),?_,hl,
    EndEquation.extend W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hKU hr hr₁ hrt ht' hDom hF hl⟩
  · have h₀ : (0 : StripW1p δ E.planes 4 × ℝ) ∈ E.tube.region ×ˢ (univ : Set ℝ) :=
      ⟨E.tube.zero_mem_region,mem_univ _⟩
    exact ((E.smooth _ h₀).contDiffAt ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds h₀)
      ).differentiableAt (by simp)
  · intro z
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ ?_
    change ‖(E.tube.fullBoundedValue x.1 z,x.2)‖ ≤ C * ‖x‖
    rw [Prod.norm_def]
    refine max_le ?_ ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hC₁))
    exact ((E.tube.fullBoundedValue x.1).norm_coe_le_norm z).trans
      ((E.tube.fullBoundedValue.le_of_opNorm_le ((ha' _ E.tube).trans hCa) x.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hC.le))

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
