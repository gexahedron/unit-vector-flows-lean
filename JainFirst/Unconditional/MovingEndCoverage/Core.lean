module

public import JainFirst.Unconditional.MovingEndCoverage.Physical
public import JainFirst.Unconditional.MovingEndCoverage.Factor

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

/-! The actual smooth core factors through the joint localized weighted jet. -/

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

local instance coverageCoreLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageCoreFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageCoreProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageCoreJet : ProperSpace Jet := by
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
variable {B : EndBounds (D := D)}
    {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)

local notation "member" σ:max => (relativeMovingTube W forward E.tube T₀ (T₀+σ))
local notation "background" z:max =>
  ((stripMap E.features z,fderivWithin ℝ (stripMap E.features) S₀ z) : Jet)


local notation "State" => StripW1p δ E.planes 4
local notation "cut" => (|T₀|+2)


theorem full_measure_strip : ∀ᵐ z ∂ν, z ∈ openStrip :=
  ae_restrict_mem ((isOpen_Ioo.preimage (continuous_snd : Continuous (@Prod.snd ℝ ℝ))).measurableSet)

def EndEquation.atPoint (z : Point) : State × ℝ →L[ℝ] Fibre × ℝ :=
  ((BoundedContinuousFunction.evalCLM ℝ z).comp E.tube.fullBoundedValue).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

def EndEquation.symbolAt (z : Point) (v : Fibre × ℝ) :
    ((Fibre × ℝ) × Fibre × Fibre) →L[ℝ] Fibre :=
  jointFactor (GP B) (GF B) (background z) (mask cut z v)

local notation "atVal" => (EndEquation.atPoint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
local notation "jetMap" => (localizedJet δ cut E.planes)
local notation "symbolAt" => (EndEquation.symbolAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
local notation "phys" => (physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c E.tube)

theorem EndEquation.factor_core {U : Set Jet} {r : ℝ} (hKU : backs B ⊆ U) (hr : 0 < r)
    (hDom : U ×ˢ ball (0 : Fibre) r ⊆ domain (Read B) (ambientSphereOpen (D := D)))
    (hF : ContDiffOn ℝ ∞ (GF B) (U ×ˢ ball (0 : Fibre × ℝ) r))
    {x : State} (hx : x ∈ E.tube.core)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) (hs : ∀ z, ‖atVal z (x,σ)‖ < r) :
    Factors E.sectionMap jetMap atVal symbolAt (x,σ) := by
  obtain ⟨ξ,hξ,hj⟩ := E.tube.core_realized hx
  have h₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  filter_upwards [full_measure_strip,E.residual x hx σ hσ,
    E.residual 0 E.tube.zero_mem_core 0 h₀,localizedJet_smooth (R := cut) hj σ]
      with z hz h₁ h₂ h₃
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  have hv : atVal z (x,σ) = (ξ z,σ) := Prod.ext (E.tube.fullBoundedValue_smooth ξ x hξ hj hc) rfl
  have ht := hs z
  rw [hv] at ht
  have hU := hKU (EndEquation.increment_background W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E z hc)
  have hxi : ξ z ∈ ball (0:Fibre) r := mem_ball_zero_iff.mpr ((norm_fst_le (ξ z,σ)).trans_lt ht)
  have hm : mask cut z (ξ z,σ) ∈ ball (0:Fibre × ℝ) r :=
    mem_ball_zero_iff.mpr ((mask_norm _ _ _).trans_lt ht)
  have he := EndEquation.window_chain W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hx hξ hj hσ hz (hDom ⟨hU,hxi⟩)
  have hz₀ := EndEquation.zero_chain W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hz (hDom ⟨hU,mem_ball_self hr⟩)
  change E.sectionMap (x,σ) z - E.sectionMap (0,0) z = _
  rw [h₁,h₂,hv,h₃]
  change Real.exp (δ * |z.1|) • phys x σ z - Real.exp (δ * |z.1|) • phys 0 0 z = _
  rw [he,hz₀]
  exact (jointFactor_apply (GP B) (GF B) hr hF hU hm _ _ _).symm

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
