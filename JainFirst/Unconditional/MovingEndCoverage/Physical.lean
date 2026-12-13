module
import all JainFirst.NativeInterface.V2.StripSpaces

public import JainFirst.Unconditional.MovingEndCoverage.Match
public import JainFirst.Unconditional.MovingEndCoverage.Mask
public import JainFirst.Unconditional.MovingEndInverse.Tail
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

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

/-! Physical chain rule for the moving member. Outside the fixed slab both the equation and the shear agree exactly with their reference values. -/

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

local instance coveragePhysicalLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coveragePhysicalFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coveragePhysicalProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coveragePhysicalJet : ProperSpace Jet := by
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


local notation "phys" => (physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c E.tube)

theorem EndEquation.window {x : State} (hx : x ∈ E.tube.core)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) {z : Point} (hz : z ∈ openStrip) :
    phys x σ z = phys x (restrictIncrement cut z σ) z ∧
    T₀+restrictIncrement cut z σ ∈ Ioo (T₀-1) (T₀+1) := by
  have h : T₀+σ ∈ Ioo (T₀-1) (T₀+1) := by
    obtain ⟨hl,hr⟩ := hσ
    constructor <;> linarith
  by_cases hm : z ∈ slab cut
  · rw [restrictIncrement,ite_eq_left hm]
    exact ⟨rfl,h⟩
  have h₀ : T₀+(0:ℝ) ∈ Ioo (T₀-1) (T₀+1) := by constructor <;> linarith
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  have ht : cut < |z.1| := lt_of_not_ge fun hu ↦ hm ⟨abs_le.mp hu,hc⟩
  rw [restrictIncrement,ite_eq_right hm]
  exact ⟨(physicalMemberValue_tail W forward T₀ δ Kplus Kminus bplus bminus c E.tube x
      (E.tube.core_subset_region hx) h hc ht).trans
    (physicalMemberValue_tail W forward T₀ δ Kplus Kminus bplus bminus c E.tube x
      (E.tube.core_subset_region hx) h₀ hc ht).symm,h₀⟩

theorem EndEquation.window_chain {x : State} (hx : x ∈ E.tube.core)
    {ξ : Point → Fibre} (hξ : ContDiffOn ℝ ∞ ξ S₀)
    (hj : (x.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν] stripJet δ ξ)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1) {z : Point} (hz : z ∈ openStrip)
    (hi : (background z,ξ z) ∈ domain (Read B) (ambientSphereOpen (D := D))) :
    phys x σ z = fderivWithin ℝ ξ S₀ z (1,0) +
      (GP B) (background z,mask cut z (ξ z,σ)) (fderivWithin ℝ ξ S₀ z (0,1)) +
      (GF B) (background z,mask cut z (ξ z,σ)) := by
  obtain ⟨he,hT⟩ := EndEquation.window W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hx hσ hz
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz
  have hb : ξ z ∈ ball (0:Fibre) B.radius := by
    rw [← E.radius,← E.tube.value_smooth ξ x hξ hj ⟨z,hc⟩]
    exact E.tube.value_ball (E.tube.core_subset_region hx) _
  let u := restrictIncrement cut z σ
  obtain ⟨hG,hF⟩ := EndEquation.increment_match W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hz hT hb hi
  rw [he,mask,hG,hF]
  exact (member u).frame_continuationResidual_eq_coefficients (Datum (T₀+u))
    (b := x) hx ξ hξ hj hz

theorem EndEquation.zero_chain {z : Point} (hz : z ∈ openStrip)
    (hi : (background z,(0:Fibre)) ∈ domain (Read B) (ambientSphereOpen (D := D))) :
    phys 0 0 z = (GF B) (background z,0) := by
  have hj : (((0 : State).val) : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun _ ↦ 0) := by
    filter_upwards [Lp.coeFn_zero (E := Fibre × Fibre × Fibre) (p := 4) (μ := ν)] with z hz'
    change (0 : Lp (Fibre × Fibre × Fibre) 4 ν) z = _
    rw [hz']
    simp [stripJet]
    rfl
  have h := EndEquation.window_chain W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E E.tube.zero_mem_core
    (ξ := fun _ ↦ 0) contDiffOn_const hj (σ := 0) (by constructor <;> norm_num) hz hi
  have hm : mask cut z ((0:Fibre),0) = 0 := by
    simp [mask,restrictIncrement]
  rw [hm, fderivWithin_const_apply] at h
  simpa using h

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
